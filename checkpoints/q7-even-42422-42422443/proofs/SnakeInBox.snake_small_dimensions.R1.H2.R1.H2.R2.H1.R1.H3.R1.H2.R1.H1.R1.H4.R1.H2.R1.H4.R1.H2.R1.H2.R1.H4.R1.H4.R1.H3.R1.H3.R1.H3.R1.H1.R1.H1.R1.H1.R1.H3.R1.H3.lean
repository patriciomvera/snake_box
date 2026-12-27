import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s22892 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643981319) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 125358150811726) (lf 3825606697) (lf 3825606697)) (node (lf 52232104501263) (lf 720657310548230164) (lf 52232104501263) (lf 52232104501263)) (lf 2072805)) (node (node (lf 2885787659) (lf 1135030259721961500) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688749) (lf 1144026463994773580) (lf 62125695688749) (lf 62125695688749)) (node (lf 136904298930377) (lf 8560081968405024210970) (lf 136904298930377) (lf 136904298930377)) (lf 3293449)) (node (node (lf 10256777027746147745798) (lf 9371927869829187059758) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559963) (lf 1144039658134306916) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338137) (lf 8560172046994641551398) (lf 6510338137) (lf 6510338137)) (lf 3547567)) (node (node (lf 85837127663781805736230924) (lf 12214730806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151171) (lf 792710506539778060) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 107758448410692) (lf 892971) (lf 892971)) (lf 3359091))) (node (node (node (lf 1335431) (lf 1144050653854679160) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 123159664394326) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192781) (lf 828743700665794580) (lf 62128917192781) (lf 62128917192781)) (lf 8121032793)) (node (node (lf 774698310208405636) (lf 117659287601196) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286613) (lf 9298167932724164952142) (lf 33538930286613) (lf 33538930286613)) (node (lf 14765744282) (lf 8560280126788628873242) (lf 14765744282) (lf 14765744282)) (lf 3162391)) (node (node (lf 3825410069) (lf 9371783757939645825076) (lf 3825410069) (lf 3825410069)) (node (lf 103916399665325) (lf 96763667791920) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 855780692532379696) (lf 827491) (lf 827491)) (lf 3457359)) (node (node (lf 1297054836503805968) (lf 1144014369366868022) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047094345) (lf 76972122832908) (lf 7047094345) (lf 7047094345)) (lf 7584194637) (lf 3408255))) (node (node (node (lf 122887) (lf 15033171996) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 136354475212896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544200349672429731860) (lf 81370169344020) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16980353213)) (node (node (lf 5435957263) (lf 9150395804158429397038) (lf 5435957263) (lf 5435957263)) (node (lf 65424767508503) (lf 1144034160575987796) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057749) (lf 8117414157129253093408) (lf 68725987057749) (lf 68725987057749)) (lf 3260709)) (node (node (lf 1269787) (lf 927840486801653812) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 6789068428839538032652) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 8117414170323392626744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145)) (node (node (lf 88255274414891845003001860) (lf 9298086856935755857978) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 7305658328797149446158) (lf 13758980291) (lf 13758980291)) (lf 8523751535) (lf 11678031918))) (node (node (node (lf 1253511) (lf 981897974504865820) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 139654620758136) (lf 34637904994343) (lf 34637904994343)) (node (lf 1777753) (lf 846759199626461206) (lf 1777753) (lf 1777753)) (lf 8523817057)) (node (node (lf 1812127763) (lf 126455514972206) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297269) (lf 1117010363386036310) (lf 136901614297269) (lf 136901614297269)) (node (lf 138553499295948) (lf 6936768495413189017636) (lf 138553499295948) (lf 138553499295948)) (lf 3424565)) (node (node (lf 51129237069845) (lf 9371972909123995729972) (lf 51129237069845) (lf 51129237069845)) (node (lf 97926681115941660810297348) (lf 693631314737446924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 882808886426894396) (lf 66528037642313) (lf 66528037642313)) (lf 3506533)) (node (node (lf 100617059360931) (lf 9372080998813587701818) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939107644646129676) (lf 6936651393026784149524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129722695761) (lf 13690830853)))) (node (node (node (node (lf 155659) (lf 17046741118) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 138552290541646) (lf 11879653543) (lf 11879653543)) (node (lf 131405532684431) (lf 8117306064141126238228) (lf 131405532684431) (lf 131405532684431)) (lf 8523817079)) (node (node (lf 10403029131) (lf 1117019159478976540) (lf 10403029131) (lf 10403029131)) (node (lf 97318457409680) (lf 1035941170838667342) (lf 97318457409680) (lf 97318457409680)) (node (lf 1117015867454570648) (lf 7010609509406131847194) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260685)) (node (node (lf 14429659287) (lf 1035923579323858990) (lf 14429659287) (lf 14429659287)) (node (lf 104466155389082) (lf 1144052852273938544) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510338081) (lf 828759093828583472) (lf 6510338081) (lf 6510338081)) (lf 3260741)) (node (node (lf 10805764239) (lf 918834387058524214) (lf 10805764239) (lf 10805764239)) (node (lf 8486430125394151096454) (lf 7231952416195958210572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 118753564754000) (lf 811051) (lf 811051)) (lf 3506547))) (node (node (node (lf 1335443) (lf 98963563118620) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 138552827412566) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461298487312) (lf 7010609506107596963860) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712016089)) (node (node (lf 9961448974183116652550) (lf 11543642156) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11363464596172608782356) (lf 9298276019115222040654) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1810525) (lf 6936768493214165762080) (lf 1810525) (lf 1810525)) (lf 3293463)) (node (node (lf 5973155865) (lf 117659824472116) (lf 5973155865) (lf 5973155865)) (node (lf 1135011022429913260) (lf 972880880249536572) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731139018789) (lf 8560172052492199690288) (lf 57731139018789) (lf 57731139018789)) (lf 3293521)) (node (node (lf 15100813465) (lf 12482936890) (lf 15100813465) (lf 15100813465)) (node (lf 15638012103) (lf 6936642382528994508814) (lf 15638012103) (lf 15638012103)) (lf 7315693613) (lf 3539327))) (node (node (node (lf 1171591) (lf 16643981340) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 15301738596) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232775720983) (lf 1044916484390502420) (lf 52232775720983) (lf 52232775720983)) (lf 8523800671)) (node (node (lf 3288604689) (lf 9297978763947629002798) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1144039658134208596) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 882793493264105504) (lf 68725987057693) (lf 68725987057693)) (lf 3260711)) (node (node (lf 14698111123) (lf 981883680853753908) (lf 14698111123) (lf 14698111123)) (node (lf 17114325175) (lf 8117234002149041668108) (lf 17114325175) (lf 17114325175)) (node (lf 130857454854310) (lf 855785090578890808) (lf 130857454854310) (lf 130857454854310)) (lf 3440987)) (node (node (lf 6641602578041397330052) (lf 1116994970223018042) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698537163) (lf 7010609502809062080526) (lf 14698537163) (lf 14698537163)) (lf 7449927759) (lf 981880385204600878))) (node (node (node (lf 1253509) (lf 117653516222492) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 981896874993287244) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106603545) (lf 6789122479731647971354) (lf 48934106603545) (lf 48934106603545)) (lf 8389533793)) (node (node (lf 84672462880915) (lf 139649654702126) (lf 84672462880915) (lf 84672462880915)) (node (lf 1116994424628740264) (lf 9372062999808240975958) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 53332690001999) (lf 828752496758816804) (lf 53332690001999) (lf 53332690001999)) (lf 3473719)) (node (node (lf 18143888187405) (lf 9372062981116543303732) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 6936696424625011425292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659625) (lf 8560181066288524214332) (lf 128108608659625) (lf 128108608659625)) (lf 3506535)) (node (node (lf 6715398561535624495238) (lf 119860458373196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970472097464516) (lf 6936669407425293664276) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7584161841) (lf 688133)))) (node (node (node (node (lf 548899) (lf 136348368306260) (lf 548899) (lf 548899)) (node (lf 12416524453) (lf 15033172052) (lf 12416524453) (lf 12416524453)) (node (lf 130855776862350) (lf 6936768486617095995412) (lf 130855776862350) (lf 130855776862350)) (lf 8523800679)) (node (node (lf 7453250302387237781643) (lf 1144050653250650140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 8043744299713359953998) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 846761398649716762) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 14429905047) (lf 9372062977818008420398) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 76972458491916) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287299617) (lf 7231970450385677025328) (lf 53332287299617) (lf 53332287299617)) (lf 3260743)) (node (node (lf 12819062935) (lf 8486466144289054965814) (lf 12819062935) (lf 12819062935)) (node (lf 1646665) (lf 7010609501709550452748) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 1044956066809102428) (lf 1941707) (lf 1941707)) (lf 3219847))) (node (node (node (lf 106501) (lf 12482723868) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 126458467762266) (lf 11745452171) (lf 11745452171)) (node (lf 6107603027) (lf 846758100114833428) (lf 6107603027) (lf 6107603027)) (lf 136904768684216)) (node (node (lf 13892722831) (lf 9298077842039919706156) (lf 13892722831) (lf 13892722831)) (node (lf 12416622757) (lf 1117010363385823316) (lf 12416622757) (lf 12416622757)) (node (lf 53332555816989) (lf 8560081971703559094304) (lf 53332555816989) (lf 53332555816989)) (lf 3473693)) (node (node (lf 14563877015) (lf 126455917625396) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 120952923603036) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 96763332132912) (lf 15638241477) (lf 15638241477)) (lf 3473749)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874296258756) (lf 7305586271203111387150) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16980484325) (lf 229383))) (node (node (node (lf 204817) (lf 112155823800348) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 15435956326) (lf 130304812884109) (lf 130304812884109)) (node (lf 65426780905495) (lf 6789122477532624715798) (lf 65426780905495) (lf 65426780905495)) (lf 17114710206)) (node (node (lf 10805715087) (lf 9297996778346138517550) (lf 10805715087) (lf 10805715087)) (node (lf 104465886920854) (lf 8412697199984778100822) (lf 104465886920854) (lf 104465886920854)) (node (lf 68725718491165) (lf 990879885126402080) (lf 68725718491165) (lf 68725718491165)) (lf 3440941)) (node (node (lf 120409073868939) (lf 9150548929844295155764) (lf 120409073868939) (lf 120409073868939)) (node (lf 13356277955) (lf 6936651388628737638412) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 990893079400251448) (lf 62129454243941) (lf 62129454243941)) (lf 3277151)) (node (node (lf 1368103) (lf 9371909862027747311674) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7305793436785970806798) (lf 1679437) (lf 1679437)) (lf 7449731119) (lf 1144009971790233646))) (node (node (node (lf 1384593) (lf 7516880924) (lf 1384593) (lf 1384593)) (node (lf 131404458762415) (lf 1135019264605585484) (lf 131404458762415) (lf 131404458762415)) (node (lf 103972048106303450790821912) (lf 8117288053041151606810) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3449251)) (node (node (lf 83418980732527781374738436) (lf 9298086850338686091310) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1116994424494424216) (lf 1135026961187209306) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825364451407) (lf 6789194543922755797030) (lf 69825364451407) (lf 69825364451407)) (lf 3359035)) (node (node (lf 51129505521677) (lf 9297996782744185028662) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834058006599) (lf 720652912501719052) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425576) (lf 972880879913992252) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359083)) (node (node (lf 8486322024707295297670) (lf 13691125836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 693635712783958036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974899) (lf 15033475168)))) (node (node (node (node (lf 1335429) (lf 126452763590758) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 16643981396) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 792714904586289172) (lf 62127843434573) (lf 62127843434573)) (lf 7986798647)) (node (node (lf 81000833945388945089052676) (lf 102266124582956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405347) (lf 9150566958536455831630) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357895706) (lf 855768597904474138) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227925)) (node (node (lf 2214797335) (lf 8486322028001467220020) (lf 2214797335) (lf 2214797335)) (node (lf 33538661785629) (lf 846773493613166640) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101296856) (lf 8117414165925346115632) (lf 15101296856) (lf 15101296856)) (lf 3440973)) (node (node (lf 104464343318678) (lf 1008906379606097974) (lf 104464343318678) (lf 104464343318678)) (node (lf 5436416069) (lf 846753702068322316) (lf 5436416069) (lf 5436416069)) (lf 1663147) (lf 3441021))) (node (node (node (lf 1155205) (lf 13825064988) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 139652607492186) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 882786897133862932) (lf 51133264076821) (lf 51133264076821)) (lf 1007675)) (node (node (lf 1187857) (lf 7600869301964008489006) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1026940568519524436) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 828750298675085344) (lf 68725718605901) (lf 68725718605901)) (lf 3211553)) (node (node (lf 12416458905) (lf 139650057355316) (lf 12416458905) (lf 12416458905)) (node (lf 69823216672815) (lf 8117206980551277395980) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062977070777794724) (lf 1044931877553291312) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490135)) (node (node (lf 55528894308389) (lf 138550948364346) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214667) (lf 6493974567954688507918) (lf 5302214667) (lf 5302214667)) (lf 16980484269) (lf 783720902088310828))) (node (node (node (lf 598041) (lf 1117004865827602460) (lf 598041) (lf 598041)) (node (lf 8707709976289488486540) (lf 16643981424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14497276102) (lf 7305757412386998288406) (lf 14497276102) (lf 14497276102)) (lf 8523849849)) (node (node (lf 11879587985) (lf 117659421818926) (lf 11879587985) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 1008923971792142422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103322218701) (lf 990879885260718112) (lf 139103322218701) (lf 139103322218701)) (lf 3457327)) (node (node (lf 33537319477275) (lf 981883682330198068) (lf 33537319477275) (lf 33537319477275)) (node (lf 55530505183301) (lf 6936669403027247153164) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243881) (lf 7969849227131725791292) (lf 62129454243881) (lf 62129454243881)) (lf 3375461)) (node (node (lf 88859811120685952419553286) (lf 1026922977138868282) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132727140365) (lf 78071634460686) (lf 51132727140365) (lf 51132727140365)) (lf 17114718415) (lf 98964972896308))) (node (node (node (lf 1646761) (lf 1135026961187029020) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 9298140910026889052236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136904298930391) (lf 6936768489915630878746) (lf 136904298930391) (lf 136904298930391)) (lf 3178761)) (node (node (lf 98966046916740) (lf 9150548926545760272430) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550665754) (lf 1035951067114553440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8560081975002093977638) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 51131384569877) (lf 117659958689846) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 7010555458514021908492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020815994978472) (lf 104459913527358) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3506539)) (node (node (lf 3825541159) (lf 13825114190) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 6936696429023057936404) (lf 44535523106831) (lf 44535523106831)) (lf 13651140118577370775602) (lf 917509))))) (node (node (node (node (node (lf 548869) (lf 16912449541) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 126457662455886) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465414) (lf 8560009907512451268628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2072757)) (node (node (lf 1812062219) (lf 1144037459110920220) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914660876304) (lf 9372062994310682837068) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930329) (lf 6936804518712649908250) (lf 136904298930329) (lf 136904298930329)) (lf 3326217)) (node (node (lf 84023517546404981246148614) (lf 1008901981559586862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466222637226) (lf 9372063007504822370404) (lf 104466222637226) (lf 104466222637226)) (node (lf 53332690018337) (lf 91265773994022) (lf 53332690018337) (lf 53332690018337)) (lf 3178821)) (node (node (lf 10805797015) (lf 136351656640566) (lf 10805797015) (lf 10805797015)) (node (lf 127007486173379) (lf 8560081960708442816524) (lf 127007486173379) (lf 127007486173379)) (node (lf 909387) (lf 1044942872669454404) (lf 909387) (lf 909387)) (lf 3391859))) (node (node (node (lf 1204363) (lf 11543085084) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 126458199326806) (lf 3959775243) (lf 3959775243)) (node (lf 101553901350691461298487368) (lf 8117396136133673811988) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 8121032761)) (node (node (lf 918813498284261508) (lf 119858310889516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 9298194954321929224270) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960977551514) (lf 6789149504627947126816) (lf 120960977551514) (lf 120960977551514)) (lf 3211543)) (node (node (lf 5972893717) (lf 112162266251316) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021045) (lf 846777891659677752) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 8560145030894435418160) (lf 843875) (lf 843875)) (lf 3178833)) (node (node (lf 10625756950164750401552) (lf 9372080996614564446262) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047159881) (lf 1044912086343876620) (lf 7047159881) (lf 7047159881)) (lf 7584194605) (lf 3441023))) (node (node (node (lf 188423) (lf 15301640220) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 138553498501216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544200348022960848916) (lf 1044916484390387732) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 139104127525053)) (node (node (lf 2214731789) (lf 9371756733043346669614) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 123152819290196) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555767837) (lf 846764697184600096) (lf 53332555767837) (lf 53332555767837)) (lf 3309861)) (node (node (lf 50031738724379) (lf 9298086853637220974644) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 6936642381429482881036) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 846777891324133432) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342681)) (node (node (lf 88255274414894044227608580) (lf 9371873833230728282170) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698520779) (lf 6936768483318561112078) (lf 14698520779) (lf 14698520779)) (lf 7584211023) (lf 918829990421299246))) (node (node (node (lf 1384583) (lf 1008919572671741980) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 139654889193596) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287348821) (lf 82469680971798) (lf 53332287348821) (lf 53332287348821)) (lf 8523751521)) (node (node (lf 10134659219) (lf 11677859886) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 1135024762163953750) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332690034775) (lf 792723699739787300) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 33537051025421) (lf 9298194940028278063156) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115943860034904068) (lf 8559982881516640485388) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751456828358694338600) (lf 891816085681651772) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408231)) (node (node (lf 127005338427555) (lf 113263388508236) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849485) (lf 5903651739295679725588) (lf 121509793849485) (lf 121509793849485)) (lf 7584194641) (lf 13691297868)))) (node (node (node (node (lf 286731) (lf 17046683655) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 139651802185806) (lf 12416524455) (lf 12416524455)) (node (lf 130855776895174) (lf 8560027921910960783380) (lf 130855776895174) (lf 130855776895174)) (lf 8121147495)) (node (node (lf 11476770955) (lf 136347495825436) (lf 11476770955) (lf 11476770955)) (node (lf 97318457376912) (lf 113257214541902) (lf 97318457376912) (lf 97318457376912)) (node (lf 1117012018962432152) (lf 846761397710192666) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3326221)) (node (node (lf 12282159251) (lf 9298194936729743179822) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 9372081032898448162936) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 828759094768107568) (lf 53332555800657) (lf 53332555800657)) (lf 3342661)) (node (node (lf 12819112087) (lf 927841584434233398) (lf 12819112087) (lf 12819112087)) (node (lf 8486466154191170060422) (lf 828739302619283468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 120952588042320) (lf 614443) (lf 614443)) (lf 3252619))) (node (node (node (lf 1597587) (lf 12214255644) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 139652339056726) (lf 11611234443) (lf 11611234443)) (node (lf 101553901350691461298454544) (lf 846758099175309332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712016057)) (node (node (lf 9961593089371192508422) (lf 136350985551916) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363446580124630417428) (lf 9372062995410194464846) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332555817045) (lf 792721500716531744) (lf 53332555817045) (lf 53332555817045)) (lf 3326231)) (node (node (lf 10268893333) (lf 119858847760436) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 103360737558588) (lf 138551150198964) (lf 138551150198964)) (node (lf 13134568226422340206660) (lf 891809488611885104) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3342673)) (node (node (lf 15100813457) (lf 117660227125306) (lf 15100813457) (lf 15100813457)) (node (lf 14564270277) (lf 8117234003248553295886) (lf 14564270277) (lf 14564270277)) (lf 8389501005) (lf 95666437472284))) (node (node (node (lf 1237127) (lf 16912449564) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 136354743648356) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 5903651740395191353366) (lf 48934106488855) (lf 48934106488855)) (lf 8523604031)) (node (node (lf 5436088337) (lf 102266258800686) (lf 5436088337) (lf 5436088337)) (node (lf 104465954168998) (lf 139646433362004) (lf 104465954168998) (lf 104465954168998)) (node (lf 68725718556749) (lf 8560172043696106668064) (lf 68725718556749) (lf 68725718556749)) (lf 3309863)) (node (node (lf 12550627467) (lf 1144013269855010868) (lf 12550627467) (lf 12550627467)) (node (lf 17114325167) (lf 666609716973174796) (lf 17114325167) (lf 17114325167)) (node (lf 127558852591782) (lf 882806687403638840) (lf 127558852591782) (lf 127558852591782)) (lf 3473755)) (node (node (lf 8412490009117514285188) (lf 1144016568389894202) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 846754800640425998) (lf 13893197963) (lf 13893197963)) (lf 7449927727) (lf 95666438012974))) (node (node (node (lf 1384581) (lf 119852807913500) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 1008918473160163404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526963769431) (lf 6936696432321592819738) (lf 66526963769431) (lf 66526963769431)) (lf 8121098337)) (node (node (lf 46731190542357) (lf 918829989012013102) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116994424628740248) (lf 1008926170815397978) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825498701903) (lf 7010609514903689986084) (lf 69825498701903) (lf 69825498701903)) (lf 3522871)) (node (node (lf 33537319477269) (lf 102266795671606) (lf 33537319477269) (lf 33537319477269)) (node (lf 1026932878448541828) (lf 7010483400919983849484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 990895278289190972) (lf 136904835915977) (lf 136904835915977)) (lf 3539303)) (node (node (lf 8486285992611741450374) (lf 123158993305676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990904631520952460) (lf 7010456383720266088468) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129454063665) (lf 1089620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012563281772634) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 15301640276) (lf 15637749925) (lf 15637749925)) (node (lf 1071970524325265550) (lf 7010555462912068419604) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523800663)) (node (node (lf 1155085) (lf 95669054717996) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 9150548944137946316878) (lf 3557187619) (lf 3557187619)) (node (lf 52233044189211) (lf 8560136011600552755226) (lf 52233044189211) (lf 52233044189211)) (lf 3260687)) (node (node (lf 7896026202252887867526) (lf 9372080992216517935150) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064438813) (lf 990873288526495764) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288929) (lf 7305757426680649449520) (lf 6510288929) (lf 6510288929)) (lf 3342663)) (node (node (lf 12819062927) (lf 9298122883533751631926) (lf 12819062927) (lf 12819062927)) (node (lf 4899528773) (lf 846753701128798220) (lf 4899528773) (lf 4899528773)) (lf 1941675) (lf 3375485))) (node (node (node (lf 172037) (lf 918836583665713180) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 14630649946) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 8560136008302017871892) (lf 6107619411) (lf 6107619411)) (lf 1024123)) (node (node (lf 13892706443) (lf 9371909854331165917228) (lf 13892706443) (lf 13892706443)) (node (lf 12416622741) (lf 1135024762163740756) (lf 12416622741) (lf 12416622741)) (node (lf 51133398294605) (lf 6936804522011184791584) (lf 51133398294605) (lf 51133398294605)) (lf 3490077)) (node (node (lf 10805780629) (lf 12080513076) (lf 10805780629) (lf 10805780629)) (node (lf 34638576148527) (lf 5903597691702104670220) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241445) (lf 1044931877553176624) (lf 15638241445) (lf 15638241445)) (lf 3490133)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 6936669404126758780942) (lf 5302231115) (lf 5302231115)) (lf 15906676941) (lf 126452763508764))) (node (node (node (lf 335889) (lf 981896874993221660) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215151174) (lf 6936768487716607623190) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089150)) (node (node (lf 11879456911) (lf 112161863598126) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 9150566962934502342742) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 87967239110688) (lf 123709890977997) (lf 123709890977997)) (lf 3457325)) (node (node (lf 981886983751221386) (lf 9298122882434240004148) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 5903651734897633214476) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 8560280143281303289912) (lf 66527500755045) (lf 66527500755045)) (lf 3318163)) (node (node (lf 56628540203047) (lf 9298140900131284402234) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 882783597659455502) (lf 44535388921869) (lf 44535388921869)) (lf 17114718439) (lf 12080021509))) (node (node (node (lf 1646737) (lf 136347495596060) (lf 1646737) (lf 1646737)) (node (lf 105015105872015) (lf 8265123241897275113548) (lf 105015105872015) (lf 105015105872015)) (node (lf 103972048137830297584074776) (lf 720660609083113498) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3482023)) (node (node (lf 83418980840614172431630340) (lf 9371873826633658515502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 9298276025712291807322) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 6936768496512700645414) (lf 69825364418639) (lf 69825364418639)) (lf 3391803)) (node (node (lf 51131384602653) (lf 112162400469046) (lf 51131384602653) (lf 51131384602653)) (node (lf 56630687948871) (lf 8560009903114404757516) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 990895278423507004) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391851)) (node (node (lf 1384489) (lf 136353133035596) (lf 1384489) (lf 1384489)) (node (lf 1062970472097415308) (lf 8559982885914686996500) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 811091) (lf 15301640197)))) (node (node (node (node (lf 1597573) (lf 138547391594608) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 16912449620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434569) (lf 8560081965106489327636) (lf 62127843434569) (lf 62127843434569)) (lf 7986667575)) (node (node (lf 81000834017446539126980612) (lf 112161729380396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9298140911126400680014) (lf 1482805) (lf 1482805)) (node (lf 104576584816600607743361050) (lf 990876586591518746) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277077)) (node (node (lf 3825410071) (lf 9371765743541136310324) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810925) (lf 846773495223779376) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709823844512) (lf 846773493277622320) (lf 123709823844512) (lf 123709823844512)) (lf 3457357)) (node (node (lf 104464343318670) (lf 8486529194683838267446) (lf 104464343318670) (lf 104464343318670)) (node (lf 5973286981) (lf 8560136003903971360780) (lf 5973286981) (lf 5973286981)) (lf 130857723052202) (lf 3473789))) (node (node (node (lf 1220741) (lf 688156) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 125359358771296) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 8560172037099036901396) (lf 48933972254741) (lf 48933972254741)) (lf 8389369917)) (node (node (lf 1140973581) (lf 7896017207143898185774) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 119854284357716) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398229021) (lf 8560118000500578123808) (lf 51133398229021) (lf 51133398229021)) (lf 3244321)) (node (node (lf 14563942553) (lf 918833285667848244) (lf 14563942553) (lf 14563942553)) (node (lf 1432213954964701238) (lf 5682263784414951669772) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1892455) (lf 7231970454783723536440) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 55528894341157) (lf 139650460008506) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521091) (lf 720654011073822734) (lf 6107521091) (lf 6107521091)) (lf 15906480301) (lf 11543814188))) (node (node (node (lf 598057) (lf 1135019264605519900) (lf 598057) (lf 598057)) (node (lf 8707709974640019669132) (lf 16912449648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14497276054) (lf 846759198686937110) (lf 14497276054) (lf 14497276054)) (lf 8523849841)) (node (node (lf 1204243) (lf 119858445107246) (lf 1204243) (lf 1204243)) (node (lf 94300641405253634983526424) (lf 9298167937122211463254) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1135030266232520908) (lf 8560280130087163756576) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3244337)) (node (node (lf 51129505521691) (lf 9298140896832749518900) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042086981) (lf 7010456379322219577356) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 8117423179721670639676) (lf 66528037642341) (lf 66528037642341)) (lf 3391845)) (node (node (lf 127004935774371) (lf 1135009369001164858) (lf 127004935774371) (lf 127004935774371)) (node (lf 51132458639373) (lf 1044913185855504398) (lf 51132458639373) (lf 51132458639373)) (lf 17114718383) (lf 1116991672560844852))) (node (node (node (lf 7379454317793767374980) (lf 1144034160575987740) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 9298167931624653324364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709622509721) (lf 7010555466210603302938) (lf 123709622509721) (lf 123709622509721)) (lf 3211529)) (node (node (lf 98966248267908) (lf 9298122879135705120814) (lf 98966248267908) (lf 98966248267908)) (node (lf 94905178124558541550600218) (lf 9298194964217533874272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690051153) (lf 8560118003799113007142) (lf 53332690051153) (lf 53332690051153)) (lf 3522875)) (node (node (lf 51131384569869) (lf 119858981978166) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768226848774) (lf 7231916387398939181068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893027) (lf 891820483728162884) (lf 893027) (lf 893027)) (lf 3539307)) (node (node (lf 7046766631) (lf 117661569302606) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784527) (lf 7010483405318030360596) (lf 52232238784527) (lf 52232238784527)) (lf 2072825) (lf 1089648))))) (node (node (node (node (node (lf 90119) (lf 16912523388) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 13825343566) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 6493992585651732906004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1876149)) (node (node (lf 2885804043) (lf 1035953265466703900) (lf 2885804043) (lf 2885804043)) (node (lf 97318457409704) (lf 963883575726997582) (lf 97318457409704) (lf 97318457409704)) (node (lf 1117015867454570696) (lf 8117396139432208695322) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195149)) (node (node (lf 118207768879251) (lf 9298167915131978907694) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466222637210) (lf 9298276032309361573990) (lf 104466222637210) (lf 104466222637210)) (node (lf 6510338129) (lf 8560280133385698639910) (lf 6510338129) (lf 6510338129)) (lf 3195205)) (node (node (lf 10805797007) (lf 138550679928886) (lf 10805797007) (lf 10805797007)) (node (lf 127008023109831) (lf 6936804511016068513804) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 990899676470018116) (lf 909355) (lf 909355)) (lf 3424627))) (node (node (node (lf 1335435) (lf 11677319196) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 14362214486) (lf 11745468587) (lf 11745468587)) (node (lf 101553310987325458780586000) (lf 828743701605318676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8120901689)) (node (node (lf 918828891447050372) (lf 123156845821996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661720085) (lf 9371981930616901648462) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960977551514) (lf 747685504442744864) (lf 120960977551514) (lf 120960977551514)) (lf 3227927)) (node (node (lf 3825475609) (lf 113261777895476) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021037) (lf 990893079735795768) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 882802289357127728) (lf 811043) (lf 811043)) (lf 3244369)) (node (node (lf 1297089471455625232) (lf 112162668904506) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13490512069) (lf 972854491634925580) (lf 13490512069) (lf 13490512069)) (lf 8389501029) (lf 3473791))) (node (node (node (lf 319495) (lf 15435874332) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 139653010145376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761367) (lf 990873288190951444) (lf 1761367) (lf 1761367)) (lf 139104060407996)) (node (node (lf 3288473613) (lf 100067235512366) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 1135030259721961556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 8560136014899087638560) (lf 68725987057741) (lf 68725987057741)) (lf 3162407)) (node (node (lf 10404368996933625331722) (lf 9371873829932193398836) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819292335) (lf 7010429357724455305228) (lf 12819292335) (lf 12819292335)) (node (lf 128108608413863) (lf 8560136028093227171896) (lf 128108608413863) (lf 128108608413863)) (lf 3359067)) (node (node (lf 95119098552483) (lf 963872580610719802) (lf 95119098552483) (lf 95119098552483)) (node (lf 13758980235) (lf 792711605111881742) (lf 13758980235) (lf 13758980235)) (lf 7584210991) (lf 95663149137925))) (node (node (node (lf 1646727) (lf 113257214492700) (lf 1646727) (lf 1646727)) (node (lf 25841409253391) (lf 8043708269816829296716) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106603593) (lf 1044917583902015510) (lf 48934106603593) (lf 48934106603593)) (lf 8389599345)) (node (node (lf 10403094675) (lf 136351119769646) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 1144031961552912470) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034767) (lf 8117360116132747804708) (lf 53332690034767) (lf 53332690034767)) (lf 3506485)) (node (node (lf 51129237069837) (lf 1135006070466281524) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907840344261) (lf 6493974566855176880140) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205353373736) (lf 7969885255928744820796) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424615)) (node (node (lf 127005875298467) (lf 13690896460) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 6493947549655459119124) (lf 121509793800333) (lf 121509793800333)) (lf 7584194609) (lf 13825064965)))) (node (node (node (node (lf 548875) (lf 17046757502) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 14362001492) (lf 15637749927) (lf 15637749927)) (node (lf 113813011087502) (lf 6936723450620822208532) (lf 113813011087502) (lf 113813011087502)) (lf 8121147479)) (node (node (lf 13624254603) (lf 138546787516444) (lf 13624254603) (lf 13624254603)) (node (lf 97318323159184) (lf 1117005965339295822) (lf 97318323159184) (lf 97318323159184)) (node (lf 9150593986187843141784) (lf 7969840201240773361690) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3162383)) (node (node (lf 14429642899) (lf 1135002771931398190) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 666609717308719116) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 8560118009296671146032) (lf 53332555735073) (lf 53332555735073)) (lf 3162439)) (node (node (lf 12819112079) (lf 9298086854736732602422) (lf 12819112079) (lf 12819112079)) (node (lf 8486466157489772093574) (lf 8117396131735627300876) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 1044956066809086032) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251))) (node (node (node (lf 1597603) (lf 918834384642424860) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 123159932829786) (lf 11745452195) (lf 11745452195)) (node (lf 101553901350691461164236816) (lf 7969840197942238478356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16711884985)) (node (node (lf 81605370723237347941498886) (lf 138550008840236) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363464594523139899412) (lf 981902372551442516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53332555817037) (lf 8117360113933724549152) (lf 53332555817037) (lf 53332555817037)) (lf 3244315)) (node (node (lf 10805780631) (lf 123157382692916) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198956) (lf 1044942873944719428) (lf 138551150198956) (lf 138551150198956)) (node (lf 13134568226422340206628) (lf 8560181059691454447664) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3375445)) (node (node (lf 123156108083344) (lf 119859250413626) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012101) (lf 666610816484802574) (lf 15638012101) (lf 15638012101)) (lf 8389500973) (lf 95666571690012))) (node (node (node (lf 1368199) (lf 17046683676) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 138553766936676) (lf 103915728511117) (lf 103915728511117)) (node (lf 47834326425623) (lf 6936669408524805292054) (lf 47834326425623) (lf 47834326425623)) (lf 115457101795695841518534718)) (node (node (lf 5436219409) (lf 837765195719196718) (lf 5436219409) (lf 5436219409)) (node (lf 104465954168982) (lf 1144050653250650196) (lf 104465954168982) (lf 104465954168982)) (node (lf 51132995575837) (lf 891800692518862880) (lf 51132995575837) (lf 51132995575837)) (lf 3375405)) (node (node (lf 14698111115) (lf 8412679166894570913844) (lf 14698111115) (lf 14698111115)) (node (lf 1144019321196298414) (lf 8559955859918876213260) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130857387475110) (lf 8117450199120411656248) (lf 130857387475110) (lf 130857387475110)) (lf 3490139)) (node (node (lf 8412526037914533249156) (lf 963872582355566650) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504387) (lf 8117414147233648443406) (lf 14698504387) (lf 14698504387)) (lf 8523735119) (lf 1116988374025961518))) (node (node (node (lf 1646725) (lf 123151745450012) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 112157702914124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769429) (lf 7010483408616565243930) (lf 66526963769429) (lf 66526963769429)) (lf 3227907)) (node (node (lf 46732801187861) (lf 9371864819434403758126) (lf 46732801187861) (lf 46732801187861)) (node (lf 9150418326558640242840) (lf 9298167939321234718810) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909938767) (lf 846766895268331556) (lf 52232909938767) (lf 52232909938767)) (lf 3309881)) (node (node (lf 51129505521685) (lf 837769593765707830) (lf 51129505521685) (lf 51129505521685)) (node (lf 1026932878649892996) (lf 720652911562194956) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835915945) (lf 103360401899580) (lf 136904835915945) (lf 136904835915945)) (lf 3309929)) (node (node (lf 8486322021408760414342) (lf 125358016593996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062962225558880396) (lf 693635711844433940) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7583965233) (lf 1106004)))) (node (node (node (node (lf 1138821) (lf 1135026961187028997) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 15435874388) (lf 12416589993) (lf 12416589993)) (node (lf 44535523156041) (lf 792714903646765076) (lf 44535523156041) (lf 44535523156041)) (lf 8523800631)) (node (node (lf 24740957921293) (lf 98967589650476) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557187603) (lf 9298122896727891165262) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961290) (lf 7305766421785276301338) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178773)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 846761398985261082) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510223393) (lf 846773492338098224) (lf 6510223393) (lf 6510223393)) (lf 3375437)) (node (node (lf 12819030159) (lf 9371909859828724056118) (lf 12819030159) (lf 12819030159)) (node (lf 5436416071) (lf 7969840193544191967244) (lf 5436416071) (lf 5436416071)) (lf 1958091) (lf 3391869))) (node (node (node (lf 303109) (lf 102262098051100) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 855765298430066708) (lf 48933972369429) (lf 48933972369429)) (lf 1040507)) (node (node (lf 13892968591) (lf 1008900882047959084) (lf 13892968591) (lf 13892968591)) (node (lf 12148056213) (lf 1144031961552699476) (lf 12148056213) (lf 12148056213)) (node (lf 68725718605909) (lf 7010591498306157215776) (lf 68725718605909) (lf 68725718605909)) (lf 3522845)) (node (node (lf 12416393365) (lf 136351522422836) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705591) (lf 6936615359831718608908) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 990888681353740336) (lf 128108474179749) (lf 128108474179749)) (lf 3424599)) (node (node (lf 93469629776035) (lf 12483166266) (lf 93469629776035) (lf 93469629776035)) (node (lf 6107537483) (lf 8117261024846317568014) (lf 6107537483) (lf 6107537483)) (lf 15906676909) (lf 8926396444))) (node (node (node (lf 598033) (lf 1008918473160097820) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 138553901154406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038389123694614) (lf 792716003158392854) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17114710206)) (node (node (lf 10805715085) (lf 113261375242286) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813353) (lf 9298140915524447191126) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 1044923081460154400) (lf 139103322218715) (lf 139103322218715)) (lf 3408175)) (node (node (lf 18143888236565) (lf 9371909858729212428340) (lf 18143888236565) (lf 18143888236565)) (node (lf 111063963566275) (lf 6493947545257412608012) (lf 111063963566275) (lf 111063963566275)) (node (lf 66528037642343) (lf 7231979464182001549372) (lf 66528037642343) (lf 66528037642343)) (lf 3342687)) (node (node (lf 88858040197222780681601030) (lf 9371927876426256826426) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140421) (lf 882783598598979598) (lf 51132727140421) (lf 51132727140421)) (lf 16040911055) (lf 12080685108))) (node (node (node (lf 1384601) (lf 138546787287068) (lf 1384601) (lf 1384601)) (node (lf 7010555477762724118670) (lf 981896876469731404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103972048137830297449857048) (lf 8560009910810986151962) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3514795)) (node (node (lf 810731505810817156) (lf 963865983540953134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064487979) (lf 9372063002007264231514) (lf 33539064487979) (lf 33539064487979)) (node (lf 12913153249393756520526) (lf 7010555472807673069606) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3440955)) (node (node (lf 33537050976269) (lf 113261912113206) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 6936723446222775697420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 8560280145480326545468) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3441003)) (node (node (lf 2751782949) (lf 138552156323916) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 6493974571253223391252) (lf 1695823) (lf 1695823)) (lf 811059) (lf 15301910628)))) (node (node (node (node (lf 1138823) (lf 1135043453861691397) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 17046683732) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192783) (lf 6936804515414115024916) (lf 62128917192783) (lf 62128917192783)) (lf 2039929)) (node (node (lf 112711552835723) (lf 113261241024556) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579221) (lf 9371927887421373104206) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825607806998102042) (lf 1044919782925271066) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293461)) (node (node (lf 5972893719) (lf 102266661453876) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810909) (lf 96763667677232) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101296800) (lf 8560136023695180660784) (lf 15101296800) (lf 15101296800)) (lf 3490125)) (node (node (lf 104464343285902) (lf 9298194941127789690934) (lf 104464343285902) (lf 104464343285902)) (node (lf 7047028805) (lf 8560172032700990390284) (lf 7047028805) (lf 7047028805)) (lf 7584194661) (lf 3506557))) (node (node (node (lf 1351813) (lf 14362001436) (lf 1351813) (lf 1351813)) (node (lf 59926672416781) (lf 126458870415456) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995510293) (lf 891794096388620308) (lf 51132995510293) (lf 51132995510293)) (lf 14020088513050138345532)) (node (node (lf 2214731791) (lf 8043591159733843034158) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930775) (lf 1117012562409111636) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725718605853) (lf 7010609512704666730528) (lf 68725718605853) (lf 68725718605853)) (lf 3277089)) (node (node (lf 14564139161) (lf 9371864822732938641460) (lf 14564139161) (lf 14564139161)) (node (lf 12819325111) (lf 5903624713299868942348) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 846777890384609336) (lf 57731273252903) (lf 57731273252903)) (lf 3211609)) (node (node (lf 88253503491431971867082756) (lf 927843783457488954) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521035) (lf 8560009904213916385294) (lf 6107521035) (lf 6107521035)) (lf 1957999) (lf 1116987274514333740))) (node (node (node (lf 79791760605869320014184452) (lf 1144026463994478620) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 17046683760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118761685827734) (lf 7969840199041750106134) (lf 118761685827734) (lf 118761685827734)) (lf 8523849825)) (node (node (lf 1543675923) (lf 123156980039726) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 9298194958719975735382) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553499295962) (lf 1044923081460269088) (lf 138553499295962) (lf 138553499295962)) (lf 3260721)) (node (node (lf 15944730714125) (lf 9371927873127721943092) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 693631313797922828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 855787289602146364) (lf 62129454227529) (lf 62129454227529)) (lf 3424613)) (node (node (lf 127005338443943) (lf 1144016568390123578) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947140) (lf 5903633724897170210836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040714415) (lf 1144013269854748679))) (node (node (node (lf 1006739467) (lf 1026943867054456860) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 9298185946023162839116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762043081) (lf 792718202181648410) (lf 136903762043081) (lf 136903762043081)) (lf 3227913)) (node (node (lf 1237015) (lf 9371909855430677545006) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 1135030259722092640) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690051105) (lf 8117414160427787976742) (lf 53332690051105) (lf 53332690051105)) (lf 3244351)) (node (node (lf 85837127663781805736280084) (lf 123157516910646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486189767) (lf 792710505600253964) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007725) (lf 891820484667686980) (lf 1007725) (lf 1007725)) (lf 3285391)) (node (node (lf 3825541157) (lf 119860592590926) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 720657309608706068) (lf 43435743043599) (lf 43435743043599)) (lf 2040037) (lf 16643981317))))) (node (node (node (node (node (lf 548871) (lf 16912539772) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 136353267253326) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 738671708118220820) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 138555109966004)) (node (node (lf 9597722763) (lf 1117018059967332380) (lf 9597722763) (lf 9597722763)) (node (lf 797232803100295312) (lf 981897974504915022) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1008925627905540248) (lf 828747000140202010) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244301)) (node (node (lf 12282175639) (lf 9371972905825460846638) (lf 12282175639) (lf 12282175639)) (node (lf 103366643761306) (lf 9372081023002843512934) (lf 103366643761306) (lf 103366643761306)) (node (lf 53332689952801) (lf 6936804530807277813808) (lf 53332689952801) (lf 53332689952801)) (lf 3227973)) (node (node (lf 12819112091) (lf 139650191573046) (lf 12819112091) (lf 12819112091)) (node (lf 7896134315035445444742) (lf 7010591487311040937996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 1044943972181082182) (lf 811083) (lf 811083)) (lf 3473779))) (node (node (node (lf 1597579) (lf 12080021532) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 136353804124246) (lf 11611234467) (lf 11611234467)) (node (lf 101553901283135817486237712) (lf 8560117993903508357140) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 66527500640313)) (node (node (lf 918828891648401540) (lf 125355869110316) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363464596172608782372) (lf 1135020364117442638) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14698496154) (lf 8560036935707285307424) (lf 14698496154) (lf 14698496154)) (lf 3277079)) (node (node (lf 5972959257) (lf 12080283700) (lf 5972959257) (lf 5972959257)) (node (lf 103916332548268) (lf 990893081346408504) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876069) (lf 8117450194722365145136) (lf 1876069) (lf 1876069)) (lf 3260753)) (node (node (lf 10625756950164750401552) (lf 113262180548666) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 990868890144440332) (lf 14564270279) (lf 14564270279)) (lf 7315693645) (lf 3506559))) (node (node (node (lf 581639) (lf 917532) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 126459138850916) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 8560280123490093989908) (lf 52232775721031) (lf 52232775721031)) (lf 2089087)) (node (node (lf 5435957261) (lf 819750797209681966) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 1144037459110920276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555702301) (lf 7305793446681575456800) (lf 53332555702301) (lf 53332555702301)) (lf 3227943)) (node (node (lf 12550627475) (lf 963869282075836468) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833775) (lf 666609716033650700) (lf 140200551833775) (lf 140200551833775)) (node (lf 130857454854342) (lf 8117423177522647384120) (lf 130857454854342) (lf 130857454854342)) (lf 3391835)) (node (node (lf 99517413531813) (lf 102262098264122) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893198019) (lf 8560081961807954444302) (lf 13893198019) (lf 13893198019)) (lf 8523735143) (lf 95666437783598))) (node (node (node (lf 1187973) (lf 1144027563506122780) (lf 1187973) (lf 1187973)) (node (lf 34637770743823) (lf 927853680941187148) (lf 34637770743823) (lf 34637770743823)) (node (lf 66526426882133) (lf 6493974574551758274586) (lf 66526426882133) (lf 66526426882133)) (lf 8389599329)) (node (node (lf 10403111059) (lf 138550143057966) (lf 10403111059) (lf 10403111059)) (node (lf 833265998702641304) (lf 9298276023513268551766) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825498701915) (lf 8560081973902582349860) (lf 69825498701915) (lf 69825498701915)) (lf 3424567)) (node (node (lf 51131384569883) (lf 1144013269855240244) (lf 51131384569883) (lf 51131384569883)) (node (lf 918844288368394372) (lf 6789122472035066576908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835916005) (lf 891816086621175868) (lf 136904835916005) (lf 136904835916005)) (lf 3457383)) (node (node (lf 127005875364007) (lf 117661435084876) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629901) (lf 6789095454835348815892) (lf 130306960629901) (lf 130306960629901)) (lf 7584161873) (lf 13825515598)))) (node (node (node (node (lf 286739) (lf 1117004866700378188) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 14630469716) (lf 11879653541) (lf 11879653541)) (node (lf 130855776895118) (lf 6789194534027151147028) (lf 130855776895118) (lf 130855776895118)) (lf 8121147447)) (node (node (lf 13624369291) (lf 139646433361948) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 1144027563506171982) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454455960) (lf 8117414153830718210074) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3211535)) (node (node (lf 118209782145171) (lf 1144009971320356910) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064504349) (lf 792710506875322380) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288977) (lf 7010609521500759752752) (lf 6510288977) (lf 6510288977)) (lf 3227975)) (node (node (lf 10403111055) (lf 1035927976699134006) (lf 10403111055) (lf 10403111055)) (node (lf 8486466157489704943750) (lf 828739303558807564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 127550328914000) (lf 1958125) (lf 1958125)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 100063074762780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 125358956118106) (lf 12550791339) (lf 12550791339)) (node (lf 5839167571) (lf 8117414150532183326740) (lf 5839167571) (lf 5839167571)) (lf 136904835801273)) (node (node (lf 9961593105863934074886) (lf 139649520484396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103916265447589) (lf 1026938369496236116) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057755) (lf 792721501656055840) (lf 68725987057755) (lf 68725987057755)) (lf 3375389)) (node (node (lf 12416393367) (lf 125356405981236) (lf 12416393367) (lf 12416393367)) (node (lf 138551150149804) (lf 990910671921840216) (lf 138551150149804) (lf 138551150149804)) (node (lf 13134568224772871192612) (lf 990888681219424304) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424597)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 6124994650483552600078) (lf 15638143177) (lf 15638143177)) (lf 7315497005) (lf 229381))) (node (node (node (lf 1630343) (lf 927853678659469340) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 139653278580836) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 7010456384819777716246) (lf 52232641372183) (lf 52232641372183)) (lf 2089198)) (node (node (lf 9731956877) (lf 9150422825756193669166) (lf 9731956877) (lf 9731956877)) (node (lf 101167352037526) (lf 1144052852273938516) (lf 101167352037526) (lf 101167352037526)) (node (lf 68725718556701) (lf 972865486348484640) (lf 68725718556701) (lf 68725718556701)) (lf 3391789)) (node (node (lf 14698373275) (lf 963869283820683316) (lf 14698373275) (lf 14698373275)) (node (lf 4765294659) (lf 5903633720499123699724) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 101161378644024) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 8412526040113757855876) (lf 9298122885732774887482) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8043708269824413548682) (lf 8560136005003482988558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523735087) (lf 1135002771930857477))) (node (node (node (lf 1253521) (lf 126450682986524) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 1117004865827668044) (lf 105015240155303) (lf 105015240155303)) (node (lf 103971162662587912732344344) (lf 720660608143589402) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3416479)) (node (node (lf 83417800140907063963435012) (lf 927837186387722286) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1116994424628641944) (lf 9298194960918998990938) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 69825364451415) (lf 8560280132286187012132) (lf 69825364451415) (lf 69825364451415)) (lf 3326265)) (node (node (lf 33537319477261) (lf 9150422830154240180278) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 8117288045344570212364) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 1044938474622943292) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342697)) (node (node (lf 8486322024707362447494) (lf 126457528238156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1062970472097464460) (lf 8117261028144852451348) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 974947) (lf 14630469637)))) (node (node (node (node (lf 1204357) (lf 1135030259721961477) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 917588) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 8117360107336654782484) (lf 53331750412365) (lf 53331750412365)) (lf 7986798679)) (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 9371909873022863589454) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 8117423161029972967450) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195157)) (node (node (lf 1677910037) (lf 7896026217641687826484) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860061) (lf 990882084619517988) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 7969840213335401267248) (lf 123709890961569) (lf 123709890961569)) (lf 3391821)) (node (node (lf 87971266216078) (lf 9298140897932261146678) (lf 87971266216078) (lf 87971266216078)) (node (lf 7047028807) (lf 8117414146134136815628) (lf 7047028807) (lf 7047028807)) (lf 1958059) (lf 3416479))) (node (node (node (lf 565253) (lf 13690830876) (lf 565253) (lf 565253)) (node (lf 26941055131661) (lf 138553095848026) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076869) (lf 8117450179329202356244) (lf 51133264076869) (lf 51133264076869)) (lf 1007707)) (node (node (lf 7600842263877932630150) (lf 98967723868206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 846777897163456660) (lf 1008926169741606996) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 51133398294557) (lf 8117396142730743578656) (lf 51133398294557) (lf 51133398294557)) (lf 3178785)) (node (node (lf 14563877013) (lf 138550545711156) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705583) (lf 639588118269378572) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369543845) (lf 8560280138883256778800) (lf 15369543845) (lf 15369543845)) (lf 3473751)) (node (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 6125039686479826386958) (lf 6107553867) (lf 6107553867)) (lf 16980484301) (lf 136348368306204))) (node (node (node (lf 335897) (lf 112157702848540) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 139653412798566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441649815) (lf 8560081966206000955414) (lf 119311441649815) (lf 119311441649815)) (lf 17114710206)) (node (node (lf 11879456909) (lf 11677630510) (lf 11879456909) (lf 11879456909)) (node (lf 66524279136309) (lf 9371927891819419615318) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766861) (lf 972865486751203360) (lf 139103053766861) (lf 139103053766861)) (lf 3440943)) (node (node (lf 18143888236557) (lf 8412697181293080428596) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 6789095450437302304780) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 855787288662622268) (lf 62129454243913) (lf 62129454243913)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 1008908578629353530) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 8560172033800502018062) (lf 44535388872717) (lf 44535388872717)) (lf 16040911023) (lf 1035926879268028468))) (node (node (node (lf 1646745) (lf 1008926169741606940) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651750) (lf 9150566957436944203852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509769) (lf 6936723453919357091866) (lf 123709622509769) (lf 123709622509769)) (lf 3383707)) (node (node (lf 83572884127876) (lf 1144009971320127534) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665770) (lf 9372081016405773746266) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12913288357932669026382) (lf 792724799251415078) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3473723)) (node (node (lf 51129237020685) (lf 12214501430) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 6936768482219049484300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129196200) (lf 1044938474623057980) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457387)) (node (node (lf 3288670247) (lf 139651667968076) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784583) (lf 6789122476433113088020) (lf 52232238784583) (lf 52232238784583)) (lf 679987) (lf 15436128358)))) (node (node (node (node (lf 1204359) (lf 1144050653720461432) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 119861129461846) (lf 3959791659) (lf 3959791659)) (node (lf 62127843434513) (lf 7010591491709087449108) (lf 62127843434513) (lf 62127843434513)) (lf 66528440164409)) (node (node (lf 112711552868493) (lf 11543412780) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538930286629) (lf 1008919573745631310) (lf 33538930286629) (lf 33538930286629)) (node (lf 14765744330) (lf 990876586725834778) (lf 14765744330) (lf 14765744330)) (lf 3326229)) (node (node (lf 2214797333) (lf 837768494254080052) (lf 2214797333) (lf 2214797333)) (node (lf 68723570745373) (lf 96765278289968) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101264032) (lf 855780691592855600) (lf 15101264032) (lf 15101264032)) (lf 3440975)) (node (node (lf 1318945) (lf 1135007169977909302) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 990868890010124300) (lf 5973352521) (lf 5973352521)) (lf 8389533805) (lf 3383707))) (node (node (node (lf 1613957) (lf 14630469660) (lf 1613957) (lf 1613957)) (node (lf 59926403915789) (lf 15033303136) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200349672429731908) (lf 990873288056635412) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 16980484317)) (node (node (lf 3288473615) (lf 8486313017503677579310) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 1135026961187029076) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555767885) (lf 846764696245076000) (lf 53332555767885) (lf 53332555767885)) (lf 3326241)) (node (node (lf 7969822190145161576596) (lf 7896134304032744914996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200551866551) (lf 6493920523659648335884) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798918) (lf 7969840217733447778360) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227993)) (node (node (lf 88255274378863047984037892) (lf 927843785336537146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 738668409583337486) (lf 13893214411) (lf 13893214411)) (lf 7584211047) (lf 810743599364210734))) (node (node (node (lf 1187975) (lf 113255335444508) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (node (lf 14430027926) (lf 8117414151631694954518) (lf 14430027926) (lf 14430027926)) (lf 8523817073)) (node (node (lf 1812111379) (lf 125356003328046) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 9371981935014948159574) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553297944780) (lf 6789194542823244169252) (lf 138553297944780) (lf 138553297944780)) (lf 3375413)) (node (node (lf 33537051025429) (lf 1008905280094470196) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 8117261023746805940236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 8560145037491505184828) (lf 62129454227497) (lf 62129454227497)) (lf 3457381)) (node (node (lf 127005875314855) (lf 9372062984415078187066) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 6789077440436839301140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144045712428351662) (lf 12483338298))) (node (node (node (lf 1812045835) (lf 123152819290140) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 1035940071998275660) (lf 1450033) (lf 1450033)) (node (lf 136903762043033) (lf 8117360110635189665818) (lf 136903762043033) (lf 136903762043033)) (lf 3260681)) (node (node (lf 10256632912558071889926) (lf 9298140893534214635566) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124557991190806554) (lf 9150621013826612281444) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018385) (lf 855775194034716710) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 126456051843126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023060679) (lf 8117360102938608271372) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 8560181070686570725444) (lf 893003) (lf 893003)) (lf 3482023)) (node (node (lf 7046766629) (lf 123159127523406) (lf 7046766629) (lf 7046766629)) (node (lf 52232104534031) (lf 8117288049742616723476) (lf 52232104534031) (lf 52232104534031)) (lf 2039989) (lf 16644087928))))))
set_option maxRecDepth 524288 in
private def p22892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d601d80f49cd302246e341e9809a07a20f5c04d03d507b602681ec83e301340f8438b809e0e2a1c4c04f07110e1e0278386871b013c1c6438f809e0e3a0f7c04d03dd072e01e81ca814b00e405240a38072028a07cc03b01f103de01d80f6816f012405b4671807619c2089c04b0225029e01c80a69ccf00ec07d41c9807a07220e7c03d039d073601e81cc86cf00fc1b3436b807e0daa1b4c03f06d10db601f836c804300f40104d95807e36523d3c3950f4d312e52d88e7050222b25a7cb4f17ba05746254e6599e6341c15f8c529cc7171c2a04e6186a60e2272ec5a90376090272bc33d1c210b961728e5c9c7f04ec0d64a79890238fa538ce5710b629c425b8a7896bf05540b48b5e8907120c28f4e5f877e103a72ec2e300f5396e52a8373145130f661e816d02e22d2a61ecc4502d22e9a010c063004207325d6cc41175a0fe461e4e59809601341684e579cae133425d8abe9caf21d42598878820f0b9408382cc9cab148c2e5861903a6150236bc6d704d50ab62d285210c661d6436f87930a5e0ab421e863c8da71dfc3694e53876e365a728cc6717ea05745b24d9b8442366a727c43309de125a6aacd551abd1c863bf87209aab14a46aa4e4d9c962da40ae8c6a9c9705540b48b588ebf18e4110833305ed0a9e153875d8ebe1dfc37146d18eba1e3436846d98db21bda38cc7190bf139262cb82569c8f1dfc3af4e458b8e14fa393c4df0a3910ae21581a50e4e1df435e467d8f1619f402e46bf8e56068c37f86be8f4f10ac3d3805c9c871d743c687989c83115c0ce46a18f1e1a8271fc48300f538f63b3874a8f071e5c3c185f89c73068c6f1ce390d4929ee39e86978f221a5a0d3c6bb034d29ae2578a6a94e72adc2658a7294d712e425a8a6a897f037408044ad897e12b453d84b3158912b625584ad14e112fe5768a79097e2afa342cde30d0938ee531833711cd1b9e3c686e68f0b1e343c285f88d1b1e3c3464e398f161aea54ace39152a2b5271cc4ef09e62a6a71bc9b9066a261271ac7670ded38ce3c886849c6304441674e2f8d0a1e443514e2d8e5a110233fc05d0cfe1d023d3c7a70cf91cfe39f87a78f161c923a6c61309de10cc24b874d0eae1be43d382fb0b0a1932715c47908b52a562788a949c53087c18a82fa9c4f0bec24e86fb8df61c043a746518ba6194239ac78d0e6936ee31c8143097636ea712c7010df51ba637487678efe1d9a6fdc58d1bf61bda6fbc639066a37da711cdaf0f2537fe2918dfe9b570dcc29f44c7898e16bc04b8daa9c4308541784e1f812e0d6c1f04e1d877e0fa270dc3ad00f5369e6d386449c331af470bc67f00b91bb63a986ec8f2b15142ba47778eee16323a2c4d5093d19be3378794891302d420744858f3e1d120a8c23302a20c1a144c48500ee1222142c28900e20a1232ac3430ca938561a186529c27053c2534e1182220b421e5c3cb078e00ba707c3850815150e29185428ee30efc3794347868e194233bc6770ee216323b9c58d04d61dcc3cb86d49c1b18f4705c58d0f261e7c3b846758cea1d323a3c7970e8d38261e283c1005d36b66d687469c0f0c942dc82549c0b1e6c38dc77f0e35380e26c8da29bb3168c20c83b3012e0f7a379c5bb1bb119ce21884b3092909e605a822f068209e21fec111059909b629186f30dee19bc33986d50ec61ddc136854307fa163236bc6d70ecb1e343b24e01843a0a0413542eb85d616326ffc3730a8537b63268ded04d537f62c6874b1bf71dfc3bb4df9867a0c0a6d4cda90c9937de14b82f69beb088414b82fe9be7044422f4715892a0f7c3a2879f0e2937c609e82f09a7317b42f38d389bdf1d143cf87928db31dfc36c4ded8db21dfc3d24deb83d2175c0f6467f8efa19fa6f4c03d040e06c40e64de781b206b2050c039049a02826f2c6971bc71e4435c4de1818606826efc03b0bfe03ea6eec03b026a01ea6e7c5450752373a6edc2b70bfe1814109857499ab013c1a983bf070d089e0268225044e07aa665c209040e0952664cddb19960e6466a4cc7998e0e541c98cc8998f33341cc8cc69bb70e841ce8cc89bb308a42cd4dd78baa37561df859a9b9f01346e74dd3809a082c03d40f581ca03d26e8c2250b760f0c2cd4dcf83da00b41c54dcd809e0ea403d4dcb8bd217b466a4dc985620ba42fe81cc9b8f093c6e04dc585de17fc1734dc39b82028c2dd82549b8300e40504dbd84de36f26dfc04d041607b400c807a9b7b013410481ee80030034002800100ba0dd433c870d8f1e1c32378c6330de21be433b86750f261d3424c857f0c7936ee17e85f7093509160dd8319048936e631a8613085e36de6da863d0f2619dc378878105ee16242fc4db58af616042fc82f70e331e143c686f48ce3038c07c4245899a0d6c04b85210a5e1d7433886d10e3209142c583e09b6701bc24347798e3a163433a8778829b17742094149829205340174db19b32129c1e683889b5f1e7c3784dad8cde1e826d5c41707660f7a122c5af048936a66cf82fa9b4f164c1814da58222116a252c3c30949368e2db86449b430f2424f4d9f8f4236763cb86f2848b025c1224d9b85220bda6ccc3c9094d0bae3cb877285d30bac03a82e89b2f18dc21884b5092936561a883a50bfa0da26c9c5d703ce15321c7c353071d15c60378075051915be2b780790ae1) (ReplayFast.packedGroup 6 0x6f2796c0c101321a1c38083f906e909de2eb82769e5710ec06e80f29e53163c2ca83ec87e715342b943eb87e616441f543e387ce0f8c2cd46bf81961afc2124f2781de0b64376869c8e170e4c1a780f10e160d726eac36906ce16cc6ea4f258062031c3364f21818600c402180dd0cf21a5c7904f238b2616641f74f2182d203c20dcc1b906c13c7e38986aa882310ec1a7835c881b10342084ed380ea3b4a007c0ff001e075278ec13903593c6e14582151e33085c3184f1787520e3278ac1870ca53c4e2c7859507dd3c462dd8eb88e171c2c34f448d82761232787c0d9051601d40d64f0d81aa38fa785c3970cf93c2603c828a9e0f175c0f385489e0b048c06e844b02053c0e02880530c4e0b6a780c7670ee90ad61098029056a3bfe29981cc9dfb039407b45358a6a0da23a8c6930ea13bee04480a29df31b0c34e468f80fa02ac04c8e330d1d1ab650389ff0cc2282a056c07d01590516070814502021a9435645318a620da277bc1af0382075c293853b0ae9386e01f8e1a9deb02d41a64ef389de36a2778c433085e2afa777c2970f2d3bb605f80bd19552ee604180aa8853032c0608bb88847108c02a84288e531d4c3944db1874a36c2775c1af03793ba612581ca9dcf0c4c4134ee59dca0c3418788229dcb226418c88309dc70c74411465d8cba296a770c229060d3b7e09b8e669d8f3b1c52d4edd88c603b421784409db703540534ed98b9e193276bc0ed05513b560ff8e169d970c7c73a4ec9867e3b247654eb78b4e3ada769c06f05153b461da83e09d9f03b422146af890a1aba766c1e705a13b2e19f86569d93165c1844ec78cba28fa762c0ed02fd1e7e2e7879e9d8706ec2964ec18b160bfa75fc5210f0917c62f8864c9d7b0c443be43478bb60d1a75dc60b0f0916062c0863c9d7308942cd4eb786b614ba75ac66714b11bc618b81430de1366e1df8d9a9d67161c24a49098b9e24223a6c1430e993a9614b8ea49d6316ac6f74eaf83a63954374c6e905893ab629186190f0936d62e88db494cf0edc1da8a669d571a0c3c94e199c320682754c67d0d213a9e03c8075091d3a96147891e9d0f162474342f9852e0be2378c6f105f125967528965061e276a752c31d062e247a751c20b03dd3a8609c82ee9d1710bc7454e9f80de123a74ec21f05f50c0e11483029c8b0f0c7224e9b89a6147274cc5d30c9d3a5e38087249d2b391c2954e938bae151a748c63d0e661e72700c43308ce3802747c31d0c793a361ae870b00b93a2e23384529d1308bc13e4e878cea17e2700c35b1c0138361d98e0c9d0b04f42474e83843215da740c21505cd39fe22987350e9139f611783029cf7154c6e4c5a71b9138062598e010ce539e626c851c9cef1e843a386729bdf37bc31e4e758b5a18f2739c1030d4219b26f6c07508fe37b43184e71877e102a3bdc6170f4a1e8c3b387350ef6114c2a784610c6139be2ed864e9cdb14ac21f87330ec1398e1108e629cd70f243a24e63862e18f471182fa9c9f1c843a54e4b886612e41da84949c8b134c24f4e298b2a193a706c63304420c5c70641cf841e073a713c4311c1f0edc24a4e01887e37d639787489bdb17f42b94dc986b614aa6e1c22105fd36ee10b85769b6f1764327471f8e3e1cd42294db5843a1d52206c595081936c61a8838a9b570bac3b14673876a19ca136c5d104d9366e2ea8e0e8f4f011c3d34b5f8c72389a3cfc6351bd91c5631b87148f2f18cc6db4791876a36ea3a6c6390e991e3e01c8dc28afb15f46da478d8c2e36aa3c5c2111b911e260278db08f0f148c731478182da2d7a3bfc16b1c951df631c8d9a897f010c25f477b8a4639123bbc6351c9d1dbe31c8e288eb717147004757866637d2339c6370ce503ee01c80fa85f718e417d452b8a4214aa077c03301dd14fe291853e837f00d40df41c1806a07020dec03503790d7e01b835e86bb00dc1ae4361806e0d8204dc0310135026601880988207010c08141018086040207fc04301fd03ce01980f28153010405440ad808202b2055c041015502be02080ae83af01140eb41d5808a07521b1c03706c5070e01a81c283b301140ec40f1806603c21bbc04706ed0de6023837886eb011c1ba437b808e0dea2a0c5230a811b3e3cb86ce8e2f1e5c38b47118f2e1d6a341c79f0d051c263be87088d931df436446c18efa1b02344c77d0d111b763be86dc8d271df4349470f8efa1c42009c78b00251c1e3c587068d8f1e2c36346a58f161a9234cc78b0d311c063c5870e8dd71c0437546b58e021ad239cc7570e711cce3ab87328e3b1d5c38e46b38eae1aca3aac77f0eed1b863c686e08e5f1e3439746ff8dfe1d52385c6ff0e151db637f876e8e871bfc3a1472b8dfe1caa389c6ff0e251d4e3a9876c8d971d4c36546c38ea61b0a382c7910e091b163c786c48bf31e242fc47758f0e17e2341c7810bf116363bd858c8d031dd42c6405d8d06017233dc68100b919e633d805c8cdb19e402e40138cda004a6d4c3370b9e18d40a182211b510bde31c82f685ff18e417f42f98c720be217ec63905f918f6319863c8c9b18d432644998c6e126224ec6370939125631b8494892f18dc24b449b8c6e126a296c5210a5914be290852e848b16bc1224e61809e39826f5c04d1bd5028606b80a09c0f08a470342798bba09e26e7c20d1b9d)) (q (ReplayFast.packedGroup 6 0x1a5c08b8f651e56149c14d81cc80af045c021805300460eb468a8d111e4a3e845bb4053805207cc02d812f18a6014c68381fd040a338468e83e307520ebc1d68d131a2e344415a8c1100ae0a6c16a81cd0a4e3d9215ac0531a0e081468e81fd056a33827f4c3f71a353e265bb83d71a290f8e0298d07040a34740fe8ce103e600a41f18efe9ecb10ec1a78f051eca0d82750c13b09890f8e0298d07040a34740f985ff0c0a15e2123c24707c6028a6f5c62f05dd015e225805b00ae3cac21d86950d361a7c38687090e863e242374ae18bce2b820dcc1ed1bd6151a029c0530c5606e23c5c54503d906e60dc8017005234740ff878b19c1014e0dc81f31d42014c65444378592314a029c4371a2e015c0298fe3034a1adc350812f18a6036c68d84491ecd3a0e0f48cf2886f06e40f981f5827a0bba0dcc43719c207d40ff8cf31a3a06e42a283a90c563a0a0dcc43719c207fc68e862b1a2610dc67081ff1a3a0ae40978c5300b6015c0f980db005606e409e83af1f32111408186a70a621c3c688834f06f214ec2ba86051f6506e668981b91a2d3e2602d834f06ea0d7420b8d148373036c0978c530572015c22581030d461c1434b843719c207fc68e8fe91fe234441a78f8900b6015c795843b03713fc60158fef875a14c27f6c3e516ee3fae0ae8fc29fd310dc67081ff1a3a04bc629805700560a6c30282b318223cac6888fe7875a0da27f2c5351a213e2609a8c109be318842384437805207cc15881cd0bfa0ae40978c5300ae036c6f88d171b8a00a40f981cd0a6e34442938f8900b61a8c3828fe51a3210dc1b183d51a293f9635587430d461c140978c5300b6015c7c58c1108760d8c1e884e109f2346c224846e9fc7144468a4fd982ba2ddc06a8fd187ca028a7ccc13d0c5e0ebc2454dc582060b262248d1a825f07cc0978dc51a0e0b2467981fb03ea34747e68ce09b8b3f440fc81fd040a33cc6708f991a3904be0f98fd91a0e04bc6e282e69fc30d745bb8fdf87a23f7606a80a29fb3081468e81f3005207e467981ed0a8a344c01581fd19c23e6429a8d11069e0a6c29d80e31822016c02b80db1fb2345c21d80f30d2a1c341bc8fdb888e346a7ecc1fd19c2081468e81f303f233cc7cc85ff0a660ebc2bc4fd782aa32a27e9c62d05d93f4607186051fa634742ff829b1fa230426f2c0ef1bca06827e8c1f31fa215e26e2cfd31a3a07cc6e282c919e63f340fa8ce09b8b04bc0f98dc49f773eec5e14fd581aa37027e9c1ff040a33841588d069fa3016c02b80db004601cc1d483af075a344c68a8d171a2210ec079869b0e1210441e883d71f9f028c5bb4fcd80520ac477f4fcb83da33ca7e4c43b06ce34427e3c351074a0d9a3a8c3ab090d13de06083fb09f6124c055875109ed3f1606383d701313f0e03f80989f830e541ba4e39823238e408044138b22104a347c0bb07ae0fec3474fbf875601ea7dec07d017602aa7ddc2731a1d3ee628a81a29f0703740218033195201c47dc80f30536069435b86bb0d4219f47c182b905aa0bb46834fb98d2e1ae40d24fb7810e033c0514fb5842637327d9c21905e103de07280f69e17011c7854fb1802e007c03d4faf872a0fdc2124fad808638627d5c7830ec6150a7d4c3e506cd3a36023834f1d193e9e2ea85488117022c046859a9f4b0fec0554535875a14d27a9c2071ea53e8e1fc80aa9eff00cc7bf4a738066048c1cf8f7e94e30d3c29e837694d701f41eb809a90a7033c6e044c58072035403d44ad90a612b453984c1098a29a2429ca6b095912e653884b91f46133c26588529f4712e443584d114d112e625e84b5097221427d0c39100e61c0c20883d101453e7e22581009f3b037c15180ee9f3701d403b85450aed3e662998de89f2f01cc0388369005a07327cac1fd057a0b6207bc13701ed36ce0398db29f2705b47c8c1a31bca03c27c7c0370736385a7c6c08301513e2e15981348eff1dfc59d815916853e26301860103993e1e12a825b01ae028a296c52d0e231c443b14f858092017c13e828a9f07037407f4a478aaa291a7c0c2c903d93dfe70b869b01e104ae09580e301ed3df60a189b6838f01d40e38e66975b03b45d6401d803a017c0514f7b810e02da7bcc6a702013dde3aa86f705f93dd6038806f05e13dce03b807905e121ce4398abd028627227b8c1331ccd3dbe07280f89edb154452948858aaa156c4424f6b924e24bc1ad89228d0b1a140d14f698046028a7b3c11902013d9638486a69ec702c42074e6d8b16126a445cdf5088122262d3835b1cd91eb62718433092d1eae3d587ad00f5221e443888b0aa2222209ac1351ccd3d8610c82e69ebf176432b479587521e5233fc67f08dd3d76098845702253d6e09884571eb30e9c2454795841a1e527abc35106d13d561e4840e9ea706c40e44f518b76096a07ac13701e93d3e7a583069e9b0f0c26984a29e9716642534f4981b238fa758c35b1e69392e72584b91d611e36291878c9e8f179c20146558bb21952246c48d00e638fa0d3c67d034d3d16709814f0b320c227a1c3c3094d3d060a78d989e7f06a423d851e9e7b19dc3664f3b8eaa1dd279cc1ab0a3d3cde723874a9e6b14ac1ee871d8e3a1d82799c28f0d051dae39084028dd70b8416642c79caa074c3b586eb058d3cc61a48112820b041422d4f2f8546) (q (ReplayFast.packedGroup 6 0x11bc70d8ca9025a10da0e5c0eb00ae04bc6708c110056072c1768d170a6710ec21c8d111a320eb47d442ed8c3a014c06d82ec839730440978ce100ae036c078869d0dda1874029862b1a0e0a8c16f40eb9822015c1bc8b7701d6072c68b80db00a637ac385453181721c2a0e5c37900a6036c00f801700560ebc31485311a2214cc629811701e21a543508a6b00f602e40e58f7e94d7045c029813b1e5632a468983931e4114ce1d7837900a6036c00f8017026201ec05c85331efe0e4c7ad8d128a67039c63c807f002e0ebc00f813100f6016408f81211952341c29980d11f3234545e1844508ae344c1a78f2c8e1729cc68a40eb982200ac0758d1708763fbc6884379808629ac62940eb80ae04bc6708c1100560ebc0758d19087a0ad2075c3af005603ac62981310c52123c04a8f5b09f232a46898d1b1a2a047c29883f7072a34441eb86be81d7014c06d811701d61874176c62f1a0e0a8c077869d0dda0b7a075c117075e00cc06d80951952030c07580ef05360a8c683825d827a3eca075c043075e014c06d86950d361a8470b80eb1e56344c1ca8d1481d7025465483790915025628b813b091d015e608809501d609745bb815d02ee31e468c80e718a6015c1768d170a2e04ec314848e85db015c015843b056b14c4688425d8046007c06a80a3044e345c21d84391a220f9468c4227875e3a82075c0eb0066014c06d802b195205540b4816d18f22ddc68c80e71ce6314c02180570386345c3148fa91a2234541cc8e170d7a1a9c7b38445051213e40d241c388763f241f28d10812b04bc6708c11056a0b546298095195205a40b68b771a32070c68b8e7304ba045c021803300a6036c70b869b0e821a9c07980ff05360a8c15c8d071fc611d430e82e8838732a408b803300a6008c01586291f5234441138d1305da028c03781c286f311147b342ed87260f447398e8c844f18a408b80db03863cac09e86a31a0e1a5c15180f2838700ac7d48d11022e3ec424780b909f234541cc8f82812b304415a82d518a604bc670822716ee05dc68c80951f62070c68b86290e15070e68a80b9022e010c019805301b60e7c70b869b0e8203cc14d82a31a0e143c23a861d1ee90256608812f056a0b54629822716ee045c0218ce10066014c06d8029027604e468b8d07054603cc34d869d0d821bb404a81c31dd6149c67983791a261e2c3ca82b90c3a0b6a04ac053012a385c12ec39f1a29094e129859304b9089e08b8ce100a6036c011801f0052131406a8dc1027604e43c782351a2e341c11282a301e61a5434d86a10d823bac67981e9044e0ae42a28f051a250b5600f80e718f205540ae8ca916ee04b426242b580e60e441d483af075a344c68a8d171a22048c02b8c5301ce0ad47eb8c7880af0ebc68b81230752344c1c880db03da015a15ac03300a6008c0738c7902ba2ddc0c480a317860f447c4412f982200cc0298023003e04bc62980e718f20b541768ca9025a376c77f82b502ba05845bb8d19098a03540c480a31fb20ea45e183d11a2a34446898f8981823a3277fc12d005614d4688843b087a345c68c8629075e1c2e28b848e856b30440978c531bb629ac1768ca9025a0b5402980db0046005c15a8f7f1a2202e46e68d131a2a1c2c06383d11f9d376e0908fcd1a0d29ae014802b008e01145358d1319e6043c1d4854507150bb60158fe505da3452535c047008a344c3c58cf285db04bc62980e718f2304406583e31a2e04c41d782ec87c7032c0aa811f01b610ec2888f9085db304408f812f18a618a416a8c110066014c0148f5b0916344c22280471f9a346c3368eff1bb60fdc386853b06f50b5615a81cb1a2104be15a8d11025e072e1cc8d14825f04bc68982b51a220ea46088117008600cc029801f00520b547c4806f017219b433e86a10d0e0bb46e78ca9098a03445bb8d15178629ac11a81c90c0a072a176c62f07c60ae415882ec9f13045c021803300a6005c6e68f2b0d4e3e8470b4f2b827632a409e8dcf81b603f47b380ff088a0ae46e78e6485ab0b5468b4dc59bd62dda299c06f098a3e2216ac533025e344c15a8d110752304408b804301fa00cc02980db0052073414d8f2b0d2a1a6c3508e1705aa376c2a28e651b890b5600b80b91b9a04e47b2412f982200ac16a812f1a2e1c0c7f24deb818e3452381c11701b600a41a7843b06f23cac14d81cd0a4e0d840f6870286f3036c34a81ed8d423e7a097c2d5025e304401483af056a34441a381ed039a17fc2bc4347857203f400f8017005202e403d813d0276341c7328ca9057a07a405e8fba83db0d3c15c8117008603f40198053005219b4386834706f207b46f58e6486f30ebc29d856706f211142454347857203f409e8d071cca0af40f681e91a1e14ec139837717860b761fc8d1485ab0e4c15a8d10825f304408b8033025e345c15a8d1105aa0b662278d1a85ab3fc41f18d07069e0ebc021805301b6007c00b802902060b5435486a70a761bb43878e1706ea02e41fa807b027632a406180bd16ee2f0c7bd897905b20b741a3829b1456073432c86011cb53fc61d7804300a6036c00f8017088a040c3538e17017201ec7d0c13b1ecb32a4739c0cb1a290f8e1d7804300a6036c09e8fb11f3202e42228e7285ab040c78f8378856b00ac29a412f805200ac7f28f050d46) (ReplayFast.packedGroup 6 0x5c03d8fd1074a2ddc689807f1f46040a002c099057601740738c7900ae34740008d1707460144608803300a6036c0118029000a0b540ae816100e62ddc68c8fdd03123f441e88bc31a22010470b86790d361c1417680f2800b017404c812d0576015c68e80011a2e0e8c0288c1100a6036c011801f002e3dfc078804700820014003869b1a262f0c344870901a201ec1d28d111f8a3f8204cc2bb00ba039c63c80571a3a000468b8051182232a468a809907c6344204cc51101ce31e40aa80db1f221444019805301320e946898fe90bce1e9a04cc4391a3214440738c7902aa00ac7e481c307a22ddc03f868501310aee02e81b99a2a032c0608ca9020706245e140eb9fb6344a056c43b0872344468c83a50386371202ec0571a3a000468b80511822036c62980ad00ba344421d82c90746188408a405d815a314c02b8d1d0002345c0288c110592017465483a3008600cc0298d15019614440d3405d815a015c68e80011a2e0e8c0288c1101b6008c00f805d1a260e940758b7701aa3f442628d19027210e46838627022903ae02e8d13074a02b4629804300ae34740008d1707460144608803300a6036c01581031a0e04e47d880b901a219e47bf8bc31c6603aa081cd13074a0e8c019805301b600ac58d8b190c4e045421a83690a4e345402180c71e4a19ec35087530206158c2b282bb057e0b042df8faa822b03c453d847080bb02b4629804300ae34740008d1707460144608805301b6008c08a805d1e0a1a8c350869701e210e468c8fd116ee3c9468a405d9822015c68e80510002345c6298043074600cc02980290572089c0dc8bc31a2a0fe4060837b0e2601720dccc53037233cc161818d1a1d06e615c805706de00a40dc42bd9a1e0ac615e8d06844f14ec29e8fca822b0e8c019805301b600ac03980b901aa03447858f7f16ee2f0c34380eb9f9201f41e88098815b314c02180571a3a000468b83a300a23044019805301b600a40758d130896045465482b11a22089c05c80d501a23c2c3368b7717863454348870d0d420fe4056837b0206097c29e82b91d050ac60008d170896015c68e83a300a2304421d834f0e06338429483610e0a1cf46f842279a2a015c68e80011a2e014460880430746014c01182b1087234647e88b77044e3c921a3c62108e5045668e8d170746008c0b4816d022a2ddc68c83b100e63f42075cc5300ae34740008d170746014460880eb074a3454688843b05920ac2176c3630536149c29481cd19c10ac668d84ff08de1cec113c6a1097d04560198053005605a40b68b771a32345473981c30a2219fa077c0c11a2903ae62980eb0086015c68e80011a2e0e8c0288c110066014c00f80170d4e1aac70b8743017201ec68d84491a2a0e8c06584ff195211cc09c86271a0d03ae62980011a2e014406d80af85920402000c05100ae3474608803300a6036c014802b000232a40758d13074e345406583a101de0b5462980430cda1a34350810101fe111415c838707160fd42ea854903d2097c05780b5178503be02b8d1d1a2a0e840008ca9019603ac68983a700a230440198053005604541c383f501de314c073813118f23ec405881d7978601047548bb881df00cc0298d1b019603ba08ac0cb08ae314c68d80ef8a0e010c0d340eb9a2a014c02b8d1d00a2304401980011952032c78586bb01d6314c0738c7902aa3ee2075c04700ae34741cb8c110066014402980011952032c33686a105b212fa000cd1b01de344c0758c5300ae347468a83a102760144608844f07ee00041d58d11069e0dd438986ab097d00061fb844f0086014c00f8017098a01ec5bb80b901a23c940008bc30d1a3e8a077c0eb18a6010c02b8d1d1a2a0e8409d805100a6007c00b83a7098a01ec5bb80b901a23c945e1868d00fa3e9468d40eb8276007c00b80eb1a260e9c22b807b0356121a075c0571a3a34540288c1100b3039c63c803300a63fa40c48bc301823c2c3488bb880a3015c68e8c110052045402c8117024604846298d171a0e039c63c805116ee057403f80ef1a22072c689834f01d634520e5c3a708ae04be316848a81df00ac1d5862d06d2122c302810f1fa503ae1eb8fc50d0e1c1c1af85270a52338415881cc80a3304408b8c530242341c0918d17023e32a40288059022a015c68e8023003e00a426283a70756344c6888d151fd23f7c075870d0e46179c21340eb869e29c41bb8cf30a763e0202bcc11003e03ac02b811f024632a41138d1680af03ac1bc8057025e3384608803300a6007c00b81cb03ae345c1d78227195203bc03d848b0172033c2228bc31a2a0bb425f8c5301ce115c63c8d1301060e547548fa285db1a8435b81a309f2123a077c01f044e32a41d783790066014c06d8029026204f46298d07054603bc34a869b0d3a1a3435086c50d821bb46e78f951a26343c176835d05720d1c0f48e1704be09cc5e180af06e212fa1aec0db1a0e014c79342ed99e6399477b41d7839603ac1bc80571822014c06d8017005614cc07886950d361b1438484370a160f441768d1107363e3c208836306ba344c2938011075237343ca857519e614ec0eb8f65025a04e4732450b9822015c1bc80eb005614cc7b4843780a6036c29842ed81b600ac29980f10d3e1d0c1bc8053003e0f9468c8d1514e60e7c28580b90196)))) (q (q (ReplayFast.packedGroup 6 0x4dc103807f19c2341c000807900ea122c01580e518220adc2fe82a306d23444294892e826f00146898451089a347402e8d07088a000403c8075002e345c24580fd16362c646798e650436152c29e81b700fe03941678c110bfe17f42fd8919131e266c4ce829d0d060ab203fc00101fa0014222807900ea005c68b848b0bfe399c074405d800a111400080790056082c10c805705b2344a02bc3871f4e0e2a00bc2c90009001e03a80710359001668a8007022e304408d8d07000a015c654400780860004038805301b6008c01580071822040c00b81010d4e1a8470b8f25006a2ddc6e081c719c1005e01580071822040c0728c79000201c402980db0046031c0608b77178637047db8d1b046a16ec1e881010d521a8c35586c30e0a1bfc00b8cf3040e08346658ce11a3a089405b83f5026e34647e88d110a520d7c028c011037d005e06d80c11786031c5bb80071822001465481010d561bfc353870f0d521b0c365818d1a1e000403880231b8208d468d80e518f201d402982c3002e0fd409b8d191fa2344400f8d130812091c6708eeb0536399a00fc34f1f81005e00080710046370403c805300563dec12f822503b21e3c29d82130712005a003c00519520004038807900a6036c0158051000e031c0608b7717863dec0c2818d04be040463c8d1b1a1e1aa435186a70d961bb434b870f003e33cc16181d903aa14ec00883891a260fdc7e0401f800201fc0ee801e800f014402184bf0d4e00cc02980071c2e3444000807900560e841ca8d1d1a260e242b48fe680a300cc021800100a600ac02e86c100a2001c70b8d11074234741068213043233cc6708d07035e0a8c0e085271fcd01460028ca901822f0c028818518f101460608bc3018e2ddc02a805d0d821c3c1fa80051952000403880db0046040435486a30d561bb434b86ff031a346c68781371a323f44688805119e6082c158807e80a3000403880231b8208d41fa805119c2084c1238d1d081229c46894051800201c40298023035e02bc0df8d070a52014209bc4fb092613d2096c00100e2008c0b08dc1048e3462057c2a31dd608d46e0407f800201e4029820b040e08346838ce11a3a0a8c7ce82db1e06058430e8d17012a346202ec6a7097d014610c8d1c803f0ae403a807100f236fc13982bc800b010c02980db005604640028c7901ca30440198d150196040c70b86a71ecd00160028d14802f344c29e8d1c800b010c08c80db1ece1a9c00286a31c66000403c80530056032c71c850d1a32001c6888fa916ee01fc1b34007806e0e6470b4005800201c402980230056055c5bb80171a2200dc68a80cb0206385a000c0011a29000e1fa83868003001c654800101c6314c0728c7900a6036c011802b0196040c0288b77015e00dc6888003019e001468b8511002e0b2471c401782b63f4468c4005803e005c09b8fbe800702bc001812d1a3a00ac0008103000e32a406580e318a604640728c7901b600a45e1805d1a2607b41fc86910e021a941bb800501fd017605780371a2200ac1d28367015e00dc68883a501b6014c00080e518f2038c6298007195200ac081805116ee032c08c83d107ca34640ad850d0d7e017471c40af8056000408180071952032c0718c530232039463c804300a6036c014866d0d1a1a8407f8101057211141138d13015e2f0c5dc8f8d07ea097c1c381e900ee39946ef82ee815f00040718c53000e32a408c80430056040c06580530cda089c68980e518f201445bb801f002e033c0578d17026e0ace1d3807a815f036c029800101c6314c0038ca90056040c08c8043019619b435080ae844f00040718c5301b6001c65481190d420b6408041ed81063e8a096c02b0002040c0038ca90196038c62981190086014c06d81ed0cda1a8409681011a2611147cf8d17026e0ebc314848a83db00ac01b80351a2214d4670412d8752036c029800101ca31e40718c53000e32a4015810300a22ddc0658119003e00a434686a101fe040415c84450f160e1c73283f51bba2ee40678bc282070e44081405182ae00c406581191f59001e000801f005604cc68a80071f6213145bb805102070e841cc8099856a3472028c0d1178602e4028405d87ea11141c340518062038c629804301ca31e40298d1b07f62ee4348867d02363e2c683400780a2001c68b83af1a3a01743118d0680bb000402bc2b31ee101460398001026606b40038d17074e344c1d78d1d00e6345400080e318a6007c00b8a7908ee346c2278ae0800f0e4468a800101c6314c0038d130752347416480e318a6047406d81010d561d0c68d84ff068d001e00080e318a6047468a80db03da001c68883ad1a3a038c629844b06de0474230839100e6010c0728c7900a6008c391873b1e4a2ddc0518fd11a36117425083d106ca34641fb84ff0926108c239855b15a1001e1a780e318a6112c08e80db1a360fdc7cf8f1f1f81001615c82268003345402e8099025a000468b8c11000a10ec6888007008e01046898bc3074a03447d840078046304402e80e718f202640008d17000a10ec68884391a323f6415d80571a3a0e8c028803300a600ac33c8e33000e01cc06a8fc916ee01fe1e88fc2800f3044011805d01ce31e404c80011a2e001421d8d110872346402880571a3a0e8c02982bb006619b4346812d003e) (q (ReplayFast.packedGroup 6 0x395216dc3a9070d0b6632285910e890b5631a85cf04420cdc3aa86f70e960bfc2fb849a85930a0410e8f3d04850b1e2ce85510a5a0b0e2a88e5481e3047c07842c180c63e1215ec3b50e290aee0708e388107020c27b42b58c320b1a158c4bd0de10ab603b8dec853b04847ce41fd83fa3cba13dc4b7104909d6331865c84e70c34773425f86363b8a08ec0d7023901561e2805484ab0eac7d4424785c20b2a115c5c90f19089e1928ee08433133c7654213841e3ba20f6c0c11dd90766066842883af18443c341cb822e12fa099c6390ead03ee09980fa838f021c42941c3874a3d5a0e0c0cf1ef506fe2ee80b504f906e60b48c1c826f13c424c412f8df60bf2096cdad0c99048e1d7848e823b083c125828c822b010c08e867c8207164420740f381ae0162078c43d1f2503be2c7859704a903ae36e86bc81cb004443b886b098221e2071c58b0b0a1c843b384030bce14fa06dc3b307b902be747828f1d5502b613d859704e9026629185bf0ced01fe2b38f0680a7014c1f4405d81aa01660448dc08023004425584b1095e21d202bc877156e133c5764055813a08ac04840538b7637041f54017830e128a008c011110212d44364011897a12dc56240059c2e1d042394003881a36c47e38cd50baa103a000c00100f201d40028c5301ce31e400884450006345c24586291a3a014c02c8055002e346c28b8d151a3212842f38493157501560028c530006345c00080e31822039c63c80711c7e32a40aa88410a12346a029c0031a2e0044222800100f201d424586291a3a0154689839700ad005e0028c5301ce31e40718c111952055402a8d13008e13e400b803300a639cc0d34057800201d4008844500f2000c68b848700aa344c02384f90916005c0028c5301c6304401980e718f2014c01585fd06d2344421e8d190a2e32a468a81550196069a02ac0031a2e00146298011088a000403c8075091618a468e80e31822039c01583870716072c68380571b2a17f42ff82071d3234446708529054636644b0895709de346a001c011088a005c0028c5301c6304401980e718f2000403c80530056016402a8fc90872118c68a83d11a32070c5bb80c71fd61a1c345867d0e56011c21280031a25015600880eb0022111400b800518a6038c608803301ce31e4000807900a600ac1c383f500aa075c02a8001002e001462980e31822014c06d8d151a3613fc02e80f11efe1a7c022874319e611d4105820d1a0e189c68e405d800a314c0718c1101ce31e40aa81891951015600281b918a5004600b800518a6038c608800101b60044689805900ba3474109821900aa33846838d17054601fc079869f0e861894238407f8002017468e820d19e601140088d1300aa345c02c8017000a314c0718c110066039c63c807900a600ac05685331f9219e45bb83d11c663faa02ec0111a26016400b800518a6038c608803301ce31e4000807900a6036c015805d1a2e01fc6888099015e08441038d0719e6189c0228115015a3f2421c867907a234647198fec815f01fc688809900ba345c0088d1300b2005c0028c5301c6304401980e718f2000403c80530056338405780ad1f9210e41e88d1907ca2ddc7f586870d3219f47ce80451a0e082c67940af80fe344404c805d1a2e016400b800518a6038c60880db01e21a7c3a1846f1a3613fc68a4099800a314c0718c1101ce31e40008071004605840ae8d191fa22dda03fc00518a6043402e8d17000a314c0718c110876153c0088d13000201e4015807f00ae017468b800518a6038c60880010416081c6838ce1056e189c151895080ff00ac00080790022344c1c3838b0baa017468b854f00b2005c0028c5301c6304406d861d022a152403f85ff041633844a382a31a0d01762a780111a26001462980e31822000403a80790056072c22b8d0709160e1c1c585d50a9236542fe85ff040e344467085290546253202cc02b0206345202ac00518a618a47ad4011800201e4015801107260e5c04c4011802e001462980e31822039c63c800100aa33cc1068d1d0022055465480591a2900460028c5301c63044000805519e6082c683820719c20a8c00b80e718f201e4029802b1f3a1a5434d870d0d82346c02e837500220d3c0e08d110a4e0da202ec047080201745e1407f800a314c0718c1101ce31e40ae812d16ed015602a8bc3008e017600b800518a6038c608803301ce31e4000807500f2014c08681891a3632a40aa8f651c2e1af40d184f90a06121c68b405585ba011c00b800518a6038c608803301ce31e4000807100a6008c02a837b0a7a3474109821919c2341c0778e170cf61a6c3618f9d015e05745bb4055800a314c023801701c6304401980530e1a03bc3364017800a314c0718c11000201d403c81230242345c683862d021a122a002c00100ea01e40028445002e046c08e8d07025e345a00bc005088a000403c8075002e345c2458629000a111400b8d1700ba347409b8001005601e402b8207037e015403f8ce1000201e4015838b0a76341c03a848b0c3a014c0728c111b2a0a8c68885290ac61db437782de837f34740df83a11a2906fe000802b00f20014222813700ae081c6708035071614ec68e8075002e345c245861d0086014c33d87530ac6149c29483691a2104de68e805d000a111400080171a2e) (ReplayFast.packedGroup 6 0x2ee23d4c34d03351e5673b864c8e33240c27887948df3211c187860312651b9e301861d05720ba453986010cbe198430782970c7228fc49988471492380c2908a1713e203b437384cd1336399c38c82d91e7e287a16cc4d505b1160e71287a90df219d421984ef0c9a160c24e4c53946e050c4254bc38aaa08aa539c65f14e6285a237c4bb08dd29ce5398bb98cb21dd632f8a5a8c431dd43108e9494e7180c539865f1466183c31c8933164a211a57ac7010f4129ce301830b14e6135432f83351266211c38886df1b5e2bd417c4575828615d25c5c60f052e18e437087850e2210c441f4af582821282568c92b125e10c475f4a7d89e6287a539c66106951b1625b86c492071734278864c91031734279864c8e230a5c388476f8b9e1734478468b8a463c0472a46838ece39522a0c52106b61a2a292c4cf0996215a14cc52505321a0a295ca7312fa0d2e2a0834b068614aa357c8810c9d0d2e357830b0a5626bc14b854106620d2c46e8e99044228f417b86f70ece08fc51f46af8d5e26bc14b86390c1e15041988601147614844208903145a10c425b876e92071abc3008a3b0a5615041a5885311ba3a644f582dd14791b9e16b80ed061e3072357c52b135e15041988a431082133c18b86af086228b473786e68b1b12dc29a858d14f91b9e14b8ad11d32050448181330dee1bd43b386e715ea2be43328afa971308845c4471185ae0aa6076830f05510b7616e87111cf52e2617b89059c4618f2481c90312092d7e0768c44964f00fc01c83f0858b074c37a86e705892c9625b871896371e8c32649038cca240a39bc7990f261e142428eb2870f0e1c39b4ad1894e2b442504af58c1e074c72a8623058916066ce866f0b020bda570c555026638d472a4ad18786138255bc4cf062e1b222e8c2210ba11dbe0a187850a6a1bd43b74a7d82861dbe73682fe8a83194c295423f83a6150211cc239047e1d52295c76f1489087e189821f0b4614aa368c59d05023b0c3688e5c94f702247ee4a73947e1de432f8a4494e30f0c26b849e94d718344cdc42f08ce1a0c716498f8e9212524a3c4411bea12523b7c65f147d17462e883b30ced0c5618a876f1ce91b2e1db86ca8e3310c4076829102860c3c4a3849b0b16161c38c82fc92af02d40ce49518b2e09624a6c29104420bf24a3c2910e921d3c33a872f0dc2389422082a905fa187c2c485f8923316743aa42ef8a460bba440c595094d21e60a784a08edf388c3b748758a46172470548719c52127a435c29b05d11dce29185cb03a61dca429c4d71b451e9e2788e268e0318e46ce87008f2b36b4707479180fa02ec04d478d8756123a3c5c1c1032d1e1e0398f088ef30d24329470982862d7a184c709061112661a1814f09311c0638087828edb0c94181475782ea2d4a3a9ce3f027601cc24747458a6a11d2315c123075e18aa3a1c60f1e651cee255873a8e8316e475c473d87560db206dc77901b51cee2728e268e573dcc74243cd851e0f3229dc42f0a751c8e0d8825687bb1c6c1ee471d8a4617241db8754821f043c07447158a463aea364c2970d911c4e19e8f448e17053c7a6470984520cba295c52b05f91c1e2ea85468e0718cc217853e8e0316242fa82f68d9310bc36446ff89da394a378c52906bd0ec625a83b08ddf05745b746ed86b6036a1d1c34107451ba61d987548dbb0abc19546d78b56174470646cb8ba21d52364c61b0f2d1b160a185328d830134027854c8d7f166412b41d583aa1b2435346af8c1e3bba299c4310a6515062df85550c161502355c5b50a711a7e019803708851a762d985388a7f148c29f469b8792128a34cc3c906f11a5e1a28ecc8d2b1c74342468b887e1a2639985f88d0f1bec17d468589663b4209fc47b027d0006000815502d231e45bb867f8112054a23ac14308e919765c583d5171118ae03a85788c4f11d4357817e825f04bc23a45f782aa32122c6c6f50aeb126c2c387848ad313345bf4563990a3dbc6114543828614d423a453f8c2e1e1227fc4310b8a088431c85a108ea13fc2f785f50a6914f62e985488a77119c22045358c721d243a787851c4a162417f4475896611d2299c3b7093513fe25983b509fd094e01e803904a514c62d0859d14f914b61df83ee8a5717d43aa450b812e16bc121450387660f8227fcdfd08e913ee6098c7b02ba2de227bcc2f172e05a466044f582ea05dc66044c182be31a2190c22906420c1a25fc321060512be1db849c89330c242cb8656891331fc0ae8b7e88eb10c4237447182d605bc5a6446f876a126a22ec08b014511460b5816f168111367c3808904b5108e259842288730efc1bc443781ae029a21ac58f0b2a0fa2214c3ab06d1109e2db8e1c884716742ad843106b60ed42958f3709351046208842302da108c0b08c6688472f940ad8bf4882332b460b815518fd10266118c8502ba2e321f1c20b03d50f5e6fe849a879b2c9c5928682876310c424d43ad809601240ce43a595ea2aac2768ae8874702d40cd43878ece150a1c2c33d06110dee304861315610de62ee848886ef08bc1a0830886e30ed42c687551c4a1d2c3c84367811202921b2c3a90af10d8e058840c86c3053c7a7435d879a127a1a3c111070a117a186c1d30dae0b0a177c2210b9618e47bb42ed938e21c40a18aba85bf074c37482dd8aa6))) (q (ReplayFast.packedGroup 6 0x1b2a36bce53096a37ba358c43106b612cc22145f19aaa33aa17bc6350b9a0ecc3aa86f70f4a17c417b468b8e361ac21c3c0fd03a20e1c22a401f803e3a5c7d743b986b636120a2c3b9028a17fc265c65b14b10ee62ff860314bd0b0e26886d6856b132c6e48e430c7905162ff8a610dbe14842ff86031cde36dc70a86531d32193c3bc83310b7a286452c8a5f11ca281c4db8a531306167431982210aa20a5c30c82c303a63abc34582b50ec609b4218842f02360bac099875f07720c5c0a246e58cd22902371c0df023e379236fc5ff0c0a1b7c52543818702117a36fc6df0c0a1994524412d89de04b43bb46df8c06181452646c78b8617144794695942e284c2ad8a188ccf286c41d84bd141d158e68884cf096a20fa263c3a707150a3606c828c894b12ec2d78097057911b625e8736879b1cec076843111150c8e1478782857304ec03d83a708190aae012802902a5003e35286c7001d01f603e80a881e7093407942a796ce05dc5fb425b9b920d6c34a41518de226ec3108a63143a0c8c12d83cd0cce24e4147815110a627da0a8c84d054e03b41e8860102a2293c12288af04523e1c0db82ab0eba3ada153c5b90b622b4445782a7149d096e3108a630c06096c4268a1d147212dc19186f11376187415c82e90cce24e46a080ed0632158c45781411dc10f363108dbe84b72874426862114c6096c076871084b728e43108a63079a180c50e8431109a12dc31b83230c42298c37889bb0cce24e41478319115e16e411484a50e861b7c39682ab088206dc2368e0704b6291406b84d91df6089a252c52110ad0f3650e8a39086218dc191862114c6187415c83cd0e5a129430182e912722c8c3a144a58c42298c3018666879b2874218884d096e18845318441088611b452284d913ee0d6c42b4323943a21343108a630de226ec18583230cce24e41478ed70dbe129451c84b7086219041e644a58616287437889bb0c42298c1918939109a199c1478ed70dca1acc371871b01da0c9445784a513ee133404b817f0282366450584c7148a135e26a84a0894b188453184d7094a188453184d7143a1bc44dd83231272213433380ed0572187417481410ac6130c7228a44910336ac72a42a786320a9a42bc601149d0f36307861d05720ba433383cd12711cde21984ed1c1d1be603b81ac8de30b743738a1c8b1b0e7437844f582d213d2298c613110114962cf853085f3012420642df80e215e2153c5a91d8606ec15342dd8df2163411f866505be194c327852506621654253814105ba16ac4238317120a0be216ec6f90ca60cc411f8e6f1d32199416f885714fe23ac18b82dc8df3371411f46218cca29721a5cc3d19b230040bb8b70847f188411f834b0cd6296c37c834a85bb183c16e46f98cd61be43078e6f1d32238c528833305bb1d7c16286f70c461a0a11fc58d0c421c5474c8a5b14aa0b7439b875f1c6a08fa16ec58d0c421c5474c8a5505be27d4425830f126e181452682dd0e6f39bc47342c5852e0b143af471589aa21c237ac30f1b7e24e2310c58d05be1b9c53189f7109a15ec266852b09aa18041ae836b149e0d6c301861d0572199c1748d4c8b1b18842c686651465188614b860f0dce0b7c2c68c85109a27dc18b87368b1b18842c686f505be18e438a85f3146627a42d08db71cde193c4fe88db0b7a0ecc1108dfb0ebd2e2e3358a328e2b1634519858d0dea183c14b86391d3239bc5188b8b11b51886310858d061e28dc301892a8c4320fc2c6c4310dea183c14b86391b2e12cc3108da3164a163423a83310e92194438a89310c0629526d1c8430c02212a6cbc60f0c72365c59282df13ea180c4914d9785be20da39bc4310c72050c23a8e87025d1c4630189388deb0b7c373860f052e18e451c8a6313ee10c425986010c42293a333c2d712711886290854106b6169c310457b8cd629722aac431096a1cdc31e857b0afe1e143a48d9685bf3744333855505be0d2c3358a5b14e228ca16fcdd11cde3a642aa8da305ae183c14b8dad14e2180432983311462236c16f8a2e8aab368c3078639164a15541a5866b108d155631c8da30c1e2c942488dd1053639bc2aa8e030c022094185875f0e221bd26e8cdc51ba21b9c53186e714e228e26e8c6391b46183c59286e71099199e333852b0cca37426d1cda31bb637741a58deb8cd624ca6eece451255376e6d1860f052e376c413858d066639bc45b4ddb9b461b9c49c4da39b46199c332852b1b8a37466428e451465321673786650c1e0a5c4238c8511c5373e3a4874f0f0a38942c482fc9b8b19943738a5c9b47368c1a5866b0c06296a6dfc60314c5368e6d18e6f0c0636b62aa8e45146d155674c84910aa9368e30186e714c5345e0e9826c8aab183c52d8a550aaa0a5c31c8a3711ce2954218868a9a2712dc26689e8895712ac261883e9a2328dc25b884a99e710c42178ad699ab335426784cb106d33564fa84cd1095332e0398e9e81b70ecc06d4c858666163263dc2d7116d2e2e2aa868a8ebf0a5c3af4ad1949e156c52e495d8c0625724acc60312b11c46370860f052e18e4568871117161484421449d9b3a1d1c24e48b18b4222c25dcc5d71ba1107e20f8402893b3b0424e46e98b561ba2539c5210b4e240a4cdc1411b31240e31c85cf04421d522c6c1430c7210c42c646e78dce) (q (ReplayFast.packedGroup 6 0x640358e2d013219440f580670516006c00a8759016e00e401e87fb04d20a043f182b10f7509a65e38d2304d233e2158c6570b763922143c4ed0561015e1888ebd04d61bdc2f48682807f0c445c4401b8eb21f9c3ec83f10f76019c716806b07e20a1c03687590132005405b801b007e087474c838900ae1ecc3da87ab1a62100469547b5807200f459b8bbf04762f123d9c5af07661f5401d841907aa206c40c8633063621d431e47ab85021fea1f8c0990c9e163c1f847599bda36dc40447318cd23ad22bcc4330935154e2178ebe8a5305a40aa8b54807717ec01d87fa87e338b40338039007a01ac2cb8e5284d70884135403b80761ffc33587f087bb38b43e087f50faa1eec36887fa87a736046a282a5184d09ee7168067007a01ac11a828103760a1c67340999bda2022034c1d314e5015e02b8bd317aa0fdc5e8403b8bf6390c3008ded1c5a01a4033803b00d601b404c87d10f9a1eac38a87c90af20f4c3e184d90c060fc43e387bf050e1ee413d80ed1c46305a1e9ce2d0f9637b43e887150f921f1c2ad859d007600fc211825b06b6057461d4099813237b440f871510261edc300803b007e01ac0368a590af2167440884b707a6180c3ed80ed07e2203c1ad83b50d6230ec39885e707b90fc62dc8e2d00ce00e401e806b09b2164c72943d381321edc6f6881f0e2a204c52c8811096e01ac03686010af238b4033803d007e0a1c3de828107a6203c26c8e571a4e14a467243d3807200fc5bd40998fd637b440486030c020fc41ad85a71c5a019c01d8039002a006401f806b00da15e46db80b71d3207ac2a98dc918762cb45ce8bd71b0634043ac87b50f660f4c13280988aa7156c2a9881887e3193c3f185950b1e00e401f84d907e10dc631b83709caf00ec01c8b83183605dc69b4ded9bda1fea384c33704421c223d3c4b70f4d37b66f688050cbe17ec3ff4d81853e360234ec03d007e1a7272ace2d00ce00e401e806b0b7608a4729c28b04ad393e076853a8fb338b43e047d7851e3afa3d9c7b301da1f5a3dac7b501da1f6271ec4310e3138b671e85fb1c5a37b44024e1f8b5e387a721c6010fe938f63ff87fb0cbe38b271cc4ef1c9538b673788088ddf2ffc3778c709c4700ec01c803d169208ec6044b7b86b6025c5bd4e1d96862fe40ab8be88fd701a4033806b00da1faa2d9c38908bd163601e803f0b6614e42fe857685f3013c17c40518a5201442c64573841a0ea42a28572853b051c1bb41fd83fa3be414e4de3828a3b7a0d0cde30341199e333886c9b030a8c6194d7d8b4e3ac2072c4e11e86137202bc0571b020fe46be405788020fec6bd401181ca004402b4e1b8a2e06b270bc615052e0bfa0eac34f06e903fe0ea80fe9567113c5594e0f872a385a437c3971c2d0aee0ab82ba90d3055c7e1485f90d221bc1b9885e888701840d64309885e110a13ac275061138362d38f3480fb02ec03e4e0b86020caa6f2c59f0b4a2c02567c24d050908fe11f8ace80ef01dc03c82e69827304c52e4a4594ba3794522473b8e762982445c9bb1116298a703c5ed161137fe4dd8333130d0ad62d282b49bf708040648282954b16fc2e18aa49bcb19a45314c1391d20a044574b278cd62c9a295c52b14811b4610e86d0912322444b480ed15992b1e5318a5d0cca29823bacc190c96304a265c65909951b5619e8de51cae0ff410581110eea1b52295c52b158d37d63308abe8eeb379419e86530c0618863108a5f09962982310c7750cb218823bac77514c52afe2958a10846708cc0a58384920b0ed41db89e28dab0bc409e845a81cb241400880e509862afa333c52b1481158e2b18666895712ac42084b714591b3e36786d49be3236c14088a2861328fc32d8a42860b0c2418241e5805a07941c441038b1e040a6f6c65b0ff50f3626183cc9bcb0cf408883fd0c5a116a6eec899012e20c2209c58f0825376e2eb81e705b61d026e8c35d029212826e2c9850666239a6dfc9b5137219944db4db5807a3ed26d6c4d510f136ae025804f08bd368e1b581c30a5a365e0e3840c986f13341ad8c369a9b0d6c2668d4c8fdb117c23b83888fd71fac3f6807a8567013c1594b278cc629822c9c5990b262c9a6c2c3131d3935567ba8f1c8b9738f4539426b8b9609aa2c1c6130b0535360768c369a230b2c0c882ce8b0b0edc39b8e4f080d12760b48b9085ff13bc2198583093a0bfc3d085850c9912be21984ae94e7185c6884919876629cc3d246198c221932162c61905891e5e21887848db3148448c43538be617bc2fa879685b715342a4835305b509ae199875f03a61b641354cb5970e307c0b48cb49a2317246ff4137876e04da183cf6f060d321626885ab1d1d30f67a3822a96bf12dc5af49e1805a01e41b4473b82a2261a215c55b0aa629420a2c9e10e76051461e866508562c8e5918980885738542154c3d885638540a2873b13c2180c53f4b2385ba26d253fc9b905ba26124f0c42b0692194c21549058992039239dca17028a199439d45a98a4216a22e8c6390ba123ae0498f2891170c5c426442b8856180c53181450856188242bc60d1d1508fe4f0823f1345214e23085188f070cdc19c896a8dbf1b9c4cb442b8c061b7c3ba8144824f049c065842a8b5316a46da475d876629ca39dc60314351b7e32c814481b70d6c06d46cb8442) (ReplayFast.packedGroup 6 0x15444984679808a01045d7404d809a082403d45138a12144a0fcccc903f21ee433c47bb8242047c08b8c508f731eec3dc40d38092034a3facd33073a34923f9cb6d0bce2dca3f8cbed0bce2fca05dc0bb018e2f123f7c5e718ad1fae1078215056d1fa65e285e7178d1f9e5c185e716f91f963f280c301962df23f2cb65018e32aa0a6c3cb029902f605e87e5018e030459947e596da02ec5dd40bd8186032c05e8b368fc731d42f38c6e8fc32eec2f38bbc8f8734cc3e18d2a8fbf2ff42f38c02824b049408c8bde83db0124067807a83b307b40ec8bc48fb732ac2f38cb08fa7306c2f38c148dcb1f4c33286e48fb32b1c265865f14bd09d613a8a448fab175c36047d3948619ac52f47c1989619a43e047d1883227fa3e6c0bf17751f2e20c88d48f9308ec45347c780822ec205bce6f016d1f0e023886e8f83229414088dc8f7f039c08947bd8bda2e8a3a8c5ed188514de07f88e886db04ec3a842038a6e0db20fcc04500822eda0fbc1f90f7a080c0fb8cfa8f7b07e467881fb1a1907e60fc8205040233e23ddc1fb040a328a3dccca703f232ea3bfc26302de1dfa3dbc15f02c62cf2131ce4d1c39002613180088157100405547b5872a0fdc05547b3887a0f6c0bb88508e67100439947af8dce223a3d5c8470f2f2104334884a8f0719ac4204761886639fc39b475b88f2147a379c5a70de51d661928e028e83175c3a04733817602aa38fc3e51df51c3e09d8486894b106425242fd8c260a4427781fd05f91bd61ad830885ff050c17f46ed899a222217ec14305fa1bec3bb46e997d631b40b48b5a8ce713bc33941bb81da06ec60446cf977632941318caa8d97056c0aa8c4484d3074c13446118c2a184430989908d8f05740ab8bfa81a7034c03d46b18d622e9c5a5816116c11ac63588c9f02ee2fc2358c15d02ca3112344c04d041a01ea184c42f0d120c222fcc17502de300224ec49d16d632f40ba8bfa893b12740b585f88a2714542898d888d3f108420b88648d3b21fc42a841910c51a5e5cc8c3102d2330a342c35b0e961d2438d872f0d0a05d4358468b8d1617b42f48c9c8d1731f42f38c808d0f17a4698467b8cf635b42848cbe8cf7141428a8cc28c4f01e403a8486893b1274614461984420cdc17d45f997f605bc5a2453382ea2d9a293c319076303b404b83b087af18dc1eb437186e217d40974423866600fa0dfc379068a16641e581e1037d09f6198850284b70a4475f410b83ce042a118c5c70b82242210fc21f04b61c5446d825b043e149c11888d30c0622dc70188d7104a09f419288cb0652182c74c88e084fb3854193425b8cd62372118c8df11ae156c2118dc904b61d8439986b102ba209210fc65f11d103fe3c188c5066a232a007c9f10502234a005c74b0e9e389410f400983ee003c34880a90012002c07f422d83323bd40cb410b8baa15341c180b5068a09f4118822d005e042c34b452f866e3b6224ac3b509761252281c5c70c3112d63438532806f1acc2fc40358c4e140c3d780350fe600dc25e867b0fd23a4425a40378f5e0c7430287d2806b00d43b08733096a1fa201ac035006e1694297468384220b9a281c6270a061ebc18e81450fa5140e313803100661fa43f787af099e39143f085ab0a0618f43f2879d0d66266c0bf467b8b3e1fe2281c5ab0a06381431e46618d1605fa313c8030bf61ff2303c1a9035601ea25ac4b508621a7a2edc6130e31140e01880370a0517160f781f100f200b41c442b38c2e0dcc2e484ed076e10cc38f8402802b005415945bf802a374215cc0150571052600a814885cb005417245bb802a29e21e5c0150795169e00a8e088b2700546e9458d802a3732017c015005d01ee00a807a879f173c096408f811e0f3a2c5c1ef1d46083431844838352120a0f5c5db0ba607aa093c39f024d15563198554800305ac00042c98b8a0b2218dc047063501460ff8050807f0a4401f458589da161217fc61305fd16262d386ec825b184c096457b8c6e1b2a2b3c3170de914f62618edc80cf106403342db8b2a0b6a285c3bf1ec5096e2d3825a858b0ccc16244278cc215ea0eac39303a9006e1d3801a883f136421343f18b821b1a1eec1450c0d087e31c821e8593168c16440af8c6602ba1d8c4bb0c4d0c362df830c86eb170c20f433f8c661ba2154c29105510ca631b8b2485830134160431b8196383a055c11701ba113c0558f7884bf097c18f831d11290ac6170893283fb162c2c4863708621e5c4c741af835e07f212fc25f104d02ae349870f015600341ba427b8062031c33d4269843a0a043ad86cf0a15094e03980710aed090605a85dd06823a2204ccf4d1f6d01b6061886880d70e641d08d7e80cf0ecc2e18402807b168c10e8281048100ee013802b02a500e601a8ed48037115c7ae802b0715006625a8def076100560a2803b100a006c3f180390f7638b43e087d5063600e400a854f0d3a38b4033806b0516026401d8019007a1fec14087f50aa206ec3fb8ce10ba614f432b8329067e07a200ac7fb0fb2005400d87d5007601ac03688050fc600e43dd831b07ba16342b386650ffd00e6716806700d60a2c01d8e550656094a00ac015066238b4033806b0516006c3ea803b007200f43fd88050fc6167c34e87f504f61eec72a85bb04ae1f7c2c98291095200fa00ace2d0f82))))) (q (q (q (ReplayFast.packedGroup 6 0x24432780631e52165c7378285017a3d44107828b0bfa3e5a048ce1500c6193c78984a902f6165c2c780bd04b217ec04886530326098c41185a312a505ee70a80630c9e3c4c79480910566134c329817b032e00ec3db42b380c6193c05e85fb012239bc2cb858f04b20f043d540bd8ca60d0c05e417b82623cc401587b6817b17ec19540918b2a163c048836d07d9024628b8f1280c736dc0bd865300c602440c88e99071a39bc3c38ed3017a121a0fcc9b3134e26ac15989ac817b3a6430e80350ef2194c7378ed31d020a146de8343032617ec0c38125046a02f425487c70662382c2fe86290e7a14940fc88e108e2179c43280aa83f302f43f98cc70f7207e43368e330d1a1f847de879108321ffa0bdc65300c6024473781870f0e3b4c28e8486812318a404840e992ee26a446b8423124d02462fd80910ca6018c32785970b1e382c12c856101d212a43ed87e31c2a254a074c65300c6382c048817b0a3a1e5a048cf1500c7193c2ca85fb094e018c39380911cde189c6d9828a812336dc2fd86290c9e165425380631d32118426f84b90dde24243fd40638c9e165474c8db7071a17f439e83550bf6129c31485970ca639bc0c6809109b603641458063041e08240da802f031603a226dc4db0a2e258e25c88bc92a7194c1988e6f11c3212c4138825007e20c2443c419107121a6434815702aa2d02407c80f17da221c637480f901e221c0ab8b46901f203c5fe40ab9ac602ac1c98d608627141438742a386260c5c456429f853e0a8a45fc563117921463f187da8fcb214462a47e38f7a05a43a847c18bce17b468e47b78bfa10a21e0c7c102dd069e03882e68347068c0d387b70fc905e60bc817302c231aa1b4c3eb0b6e18041f783c106d11f7e3f187df02be33142f38cbe9177339c2f38ce28a5314a472842a589ba0a923abc7db0d1622ec0aa87568fa3290c4ff8a2d0dae2842152c01111790a7e1528c0f053e30123c0c7810dde056c0b88b3a8f9b30fc2f68c168d5705dc0bc8b5883b307643e6424b84961aaa387c7d113d5136e38785fb075e136c470455d92a62122208c4110bda157445f495b804e131a3f7c5ed0fdd1f9e0ac815518651ef63f385e90f7921462f48c648fa7214466847518fa617a43a849538cca212a470c4ad117b242447048518bda32b21eac43d07aa21422aec8bd0aba2ff24a8c24d086d24262f68908917b22f445f4943978a17a45ed49098bce34da470cd2f0bd236323abc7d30bd61d42377c7570ddd22fe64d8c3f02aa334245ec16d02b62fb245dc68b0fb622ec0aa85e918851a7634e85e9082122ee63e8c1502aa32aa45ccc3f173e057464d47db9b961f6a0b9c16d02e6056c5f4488f8a4202ba0b7c8b9111e2cfc0b78c10917332a45b2817517e90d461f58f23077e0eac6ea8351081522c648e8927122a0b7449a48a782360022447c16902d62dda041cd77192635d40418bce87f32f3c1fc8d68910b05ac649486f910a05c40b68b3e8d3f11c434f484f909e223c5f9452990de14a40ab8b3e911f05a45b1488782aa05a45ae488596fe05a460b47fb908a20fc41c82b310791f2e53f8a1a813f027c6b5460f82be31c22aec16118dd0afe306860f0c16264202bc55d00ae1f2a152c2a3054a0a8466f40ab979635b46b18c5b015630aa004c2bf001109be137828a8f8f010c3e347b783461fec0d3406580f21eda030c06500c2122a43fc07300de122a43ac3af0aee1ede03a848a8eff1e1c769848a83d706c40f547578f022fbc0ab8b4884c71dfc13187b70eae2f8a437c52917c921a65ab816917cd11c62388b9b02d230ca432c16b02de2d1a427c15502ae2d32069c21701a50c36412882b10860c34422481f96da05dc668481b968e05c461f409f813e2066187831d1371027e2ab83171239027604e809f00a51cce6988c15178a2df4695873318a91fd602980a289ef30ac0aa8c8a89eb163c4a8417b89ee1fd427a8b3d02f62ffa27bc4f702de05ac0b98b4889ef13dc0b68171168513d60bc84f516dd1fd65b484f517f11eee1a1819c8d3f3314601817516e51a7634e869f19420554623469f82da056c5f9469d8fea31d40b08cda824b04943dd441d8d3a1a7c20e884e9027300c5b9815d18e920464428886871b0e9c1c6480f82ba2db210fc21f11bd20262e08aa48547338468382a31821201645f88bd11720acc45d480391ce29344dc8dc514aa0c36110830c8d7f164435f459d8b3e167452647fb873a0e5c6bd40458ff6011461582a319d91ffe6698bbb080233323fdc04505420a7c60345618b3e168c45845579286258c4ad82b312a501166748c21054a34f2020c047008a01045e0450d8ac21432035c55700d61f966c383931b051f1e02387c68f771eec5ee811b17ed1af635e8a471495158606487e48a1b1f9406680c516d9141e2838d8f09fa3632283c5070a1a364218dc40d074e0c6a02bc55d083225d45018a09124a015c4d3455d91a627d44b989a51246015c4f74395883a10844f1406b872a01aa2abc55d0ac2155c57f46bd8ab63db205bc0cf010e02da33cc0430cf10c6e2ec840f081a0f1c1c541a38196068c35d86bd0cfa0c6c03547f98192032c69941d9819207623fac7f917f91f363e681d8824b047c09247cd819a1f321ccc7f507320e8469447f997ea17ac60147f7925e) (ReplayFast.packedGroup 6 0x7445e8173083a083a036ce2f00d904ee09d82b3091d0d461aa8196854b3f1c22f404591720fec022415382a6064c32982a50bf60c6a152c153032607d6329827482a70d44329864f10e20c042ca8153011200ec02b86010bf610a466587f482a70d443298191030e36dc74c87791cde03dc1ac86e50c0205e431588bd02a61ef40bd845f03ea1714152435986a2194c2fd81451c150d5622b840c86a30acc18dcb27061b29046fa852a856f17ec02b42b38bf609d2152c825108213f43674255874e0e2210ac5c50435084e0e586a30d4e38cc3498791050201f2101c2030426219c273886084271394275887a8407220c43184f110ed07e6789835083ef12ac41d41af8f9a22e42f6848883470efc029417b9a721a1c6c741798c020eac1b4873c82e71d443d987bc82cf197c39d41538ea205dc3de411d9a6a17b46c54113874a044c27884ef1525044e54c84f315a503ae07581a481e719741ec83db1a9503a666e8caf0bd6334a060c0c101d203cc5ff815917dd03ce0b9816717c503a6060817902d6183a060c0c117f205cc61740c182f233040aa8c8e8157306462485eb1881028e68d8d770bd635b204fc09f014631cc0b08c0081471b2c0b68bf0813f327c622815519b1020e1df841307d101ae1ca870e80cb1bbc3c0806516a605dc5f1406582ca058459e406180c2207c5fe4063909a198c4204061903605a40b68b9e808b2eac59c815d176901060b086aa805700940d9878e804739bc3c5401d917a1ef40b2868a8003378c6db8e6f00461dfc0228063003a000473781c100c2194c0c88e9902623cc4011887503b21a2c3a887db0dc60a6c08f803300560954014838d0ef201940f882e90c0201040fb806b1c310196031800100c2194c3bc80451cde07040ec802303221a2c3a887db00ca21ac3714065800239bc03181c11d320e3409880610ca63cc4014877903e20104022801d03b2008c01582550ea21f6c0fb8033023e068c27c86e4808b008c00080610ca6064474c88750ead008e031800100c2194c316814502623cc431481910052008c2fe83311cde3a643bc834300ca09fc0508213015601142f380a280cb0004737806303823a641c6813100c2194c79880290ef207c4020862d0c520074015825503221d440ec87db0eae07dc019811f034613e424383911c3101860008063003a04c406a8e1a803b39bc00e877f00c2018c00e80d700ca000200ec01d01060004098809e81070074030c0010262194c3278f31005617f42148434803b018400e82b280cb04c43bc8f690225018600086530c9e06442ca85fb094618a44b140458fbe1f9c44287f0800339bc000877f0002020c032804501d23a6443a855d00c203043ab406181060004032804501d215740318e9910ea39bc1c681c101e60f940ec87db00c21d42079c0e90a3a1b92022c08300c60114032800100ae39e414440e99c060a22060cf5f0bb20efc0c9840e808b39bc1a1817b0f75000604180650ef239bc0318e9908c2194c6db864f06620d0c0e08595032e0504044800104fe03cc06b811d0516085410b85fb0bfa189c722803b085202ac3fa84a9008902ae1868830808b0adc05580450aae20142cf8e6303f102ae2f185e7056e03a405588b7126e398c48e40ab87a603b460540018c5217ec032806301820f940418e6f1b6e07040cb87db0ea2047c01981d901123a641c687c70ca60d0c3bc81af09f2134c0a980290c5a07c40fb81450346382c000816b0bda02aa0d7c0650ca60d0c0418e6f00c636dc0e080c107ca1d443ed81d91d320e3402b80610f2d0306041864f0b2a17ec28e849f0549020e031835902760194041809f89160eac21a864e8107018c1aa80d5027601947378e990c8e194c32785fb030e165400b84350756027c08e82850516013410a8217049a05142fe82350ac6020c6c680a3808a1fda041c5e70106354c6778c471a0a06bc650409f8c52194c3278595002e17ec45f40918bda34e43f48d2d18ae03043da406580c63edc00e87791cde018c74c87bb032e3bec43f8db30636187432784f9071a00d42fd81971df601c406b81ef017201cc1b386290cf21d443ed811f00ae03bc316820303ee068c030c16b0f8202aa02bc14506550076031835900c60d5406a813b1cde3a6400e806100ca21d42458f590efe0ae41d588bd0ea23bec0518091004a16fc25c8601102202f41ea843d10be361a00ec6290ef239bc74c806301aa007478685bb0bf6193c2ca8653030e128c25c8db706860cc423085fd117a14944a887eb00ae2382041c5e70106311c0af8ca080af015c04f40e992ee03a4401436d9df6065a1acc5171e190d56737818d02f73d7c0e040918ea222f40b0868a80c739bc031877f0122018c74c817b10ea0d54428835909b215721acc0631d3205ec43a809110a215742db8e2907dd02460bd80911e26193a1aac06305110ace28e8288841f02f42f48d2483eb179c2f68d39017a1a3c5e340c59a661ccc1cb8d2a8177031405d417b9d3239bc3bc806300ca07bc43a877f03ea07dc0bd87bd0ea214343ed88510062047c2ae86010e7a204405e87b1106e210c1ac8e1882f739bc031877f1d3221d443f806500c20a2409d851700f61ef43a888bd075605dc3d980bd102218042ae40bd9a5217b46c1409180c6145c2464063828a)) (q (ReplayFast.packedGroup 6 0xacc08c87791cde194c1988a4304ba00fc4d7425d9586133c12e403f8b3e00fa1cbc39715b50e561ca8a2087cf186c05743db876e37f439b43d985220f0a159c2b3035d0f5671a8a72878710cc1d7877687830a441d7c6391b9d0eb60a184ae874b14842d280ae87430a441cec4cf1b7100fe508892d11ba133c01f4399868619421a7c869069d0e5e57684ed15410e5651684ed13fd0e4e1c9815902be300a1c9cbf302d631d21c8cc930fce33121b4c3a10aca1ca4216405b866e016c3be427783ba09da1acc3170b3e18f2189c3130a610c06180834c86ab1ba43638b6b02aa2d121a8c5fb01c90d3e5fb8b6702ba31a218fc42907d10c6e5d08c4102d2334a16fc2df0d2d0c4e6cf8618857b17b415e42df8bf22dc40b58b4a8577142c03d42b7838e098a157c0bf114d09ce0ef8fa684df35e42f68d208427084c687426b991230a40ae8b9084bf2e1460e815d1905011e3a880470f79097656c8afd13ae26643648ac28107020c4ad81a284b716442ca83c308b902ee37280ba80d701ac502841713e108fe1d48f9b0d1100ce35e8a4908562962018c03300622d0a107c23f0a26083a11fc51319ae141466742138be233ac3e48b9081bb2c9c06e420f8a1e140466942078f4214c2102c56b06fa3a4a101c65f157907e64b28829111a0c4441a41f780e60b7a0f6c63904b5075677282731129072e1878924834327942a989ec82f711ac2318a18827b290c420831f114904ee5218841063a24b2098c25f109622b418c8936823f38dc70b89848233290c4d78311125902360e380a5011a103a08bc11714b103860708a5880132f646988d4f1a0600246314117906a1ebc4174101936a050c51940ff94b2260416b893281d71cec4d6897b0dce28d2064cdfb019203aa07bc0f718022dc40ae8c7281ef03dc5f88157169503de0b4815516c103865918a1681bb109c52c40d1827a3882065c97505ae2492062c23f161502ee3988a5a8173285c524835b13e102462188946810f050c25a407d866a2602030c2b71c2a0182036c5810f4101862fd801d00c1018e4da833711c501867638a4480b7367c29740518522155200ec01d00a2016c737831a80a317ec028405b9da61e1c2474039807226ba028c06300b20144270801d1e1e25443cb8de306960c4c03040599cde09d2028c01d00a213741e18e1300ad014613a864f1cde2b3c789401d803a01441d7812300ea15dc74c831a80a318a400e404381fe37fc29b403991ba28f4135897c803f072c08080e117c5007600f801d0c82138200fc01f0086007401c8641199604c43c683e701ca39a429c83dc8073010c00f817b0256332c71f80390fb5011e0ae868a8087010c0bd801f008e3c343ed40478a1206ba021c01f02f6332c71f87bd0fb6143403680f7007321442848666803f00740238de30ea2007c028803908ae103478687bd02f6062c0c186530d163d0c0ae82028073007c7868039003e01441e88de3088a1ef409d875100b203142f380908073007c01c8f0d0f7900e6222801f1bc61d44028813b02f6045c02183d1061602ec6ca80590fd20e640e586a30d4e38cc34987911f7a01f42d1821d0b860fec1ff8b1d163e34cc33b80390d9a00f202cc5ed0426250a028c0d11c7d007e3ed801d1bc601440bd845708fe11f4222805b010e007c023c5fb09c1007e0bd850907a20f940238d330ff234b400f80bc808f0f440bd85090bce34ac6928047069e01640ec818f032a1d5c3298d1f0c96220a02cc751023e00cc02c81a4810f14246f18751023e00cc06485e90bda06946c386b70d761c3404380bd07ca17f439e4087808e07541c984010cfa2f6c0f981ec80b721440bd85091081007e1fb801e80a301443ed4059873a1ae435d87050cfa157c1af4051803a378c3a8813b0232010c043844503961aa435186a70d421b0c38281f701ba022402d80b901961fe402c8efb1cd23f44028405b9bc61d4401986b700b634cc28a81a480b7179c0fc805b073206843e141f98bce19b401c81fb040a22ec67b8d09055e093c7a940dd827611146f1875103961a8435b80dc83ef04ec2228de30ea2072c35086b7023203240d2850902f506861f28fc681bb04643de88511bc1021e3ed8de3003a111409d87570ea2072c35486a30d861c1406e80b90192032c3fc850d03b23edc0e380871fa2371c028c3d1046a349402888ba81bb04ec22280dc82771fbc3f240dd81ba047c09d406d8fb61114345815700da1f9408c80e102770684080406d8fde046409d80e10202108403641eb9c8210320d7cabf148106b62668e1e824f144409341678c3a059a0b9c20904dd054e31b871c8277030c15d40f18c5e0972073c20703d5037e0ce83ad01ce00ba031cdb704e90076031801d0dc9018e00e81530942004431488bc803b378c300801d02a6018c74c8db7016e17ec665862b1c7e22f434587510fb6076401180df0212123c09d83ab017a141c0784063803a3c340a9841100c504ee34e8810803b378c00e411d9092019632f884c803b00746db831b003a04ec05881f902a6128423f85fd035a118403281f7117a153c08e886d10ee215443e8431111104763e98509023904ee00e8db702a610341a883a70275007600e8153094205cc25681af0f2d05ce00e8f130c9e09d200ec1530c0205e41f585fb0c56) (q (ReplayFast.packedGroup 6 0x196c5128145050d006600c81ed1455006608585d50d820c5c13d806314ba23a451c859f097a050c7318331143a00641da89f70a1639c4241837d05ca01ec0ef82ca80c70c5c32d88e3020228cc03185830c3109ee08583170bfe0a1c52e88e9143a133c1ac87931b5e09ea143c3170cb6285c03183a11265042e3ea810a84fb184c30b8a5684f736640a28141129a24e2123c1d307aa1d7a115ca290286047a0ffc52107b507462f985ef0bea0ebc24d41bd943e236450683b709e210c43844153823236a449540fd8c2627f477988d481c716ac31e87990e5e1e6c38d8e47085e0ecc1ad82b50b123adc21f83e1082a07fc0de84690d8609ea036c3370625014614880fc802f00fc028801700da038c4e789c113b6274c00081531cde23420a9ce990ef226cc4b881d314e604563b187470e6e12a428c40e380da038c5538ae315e207443a78e25022a39bc4864115828604cc3bc899e81c739bc08a8e990ef2038c5738ad511f62b74111899281c7054c115824704fa2f0c3b1874703a22054071427d95de26740a181d10df604ca123c81d15e6016c582422b95522a6c551898d0447050c570415391fe23c43e7805b1215045630e8e99006a28a4071ca3714aa016c504406d80da26e2054c7cb14bd01b65148a5b0ca6193c2de85950ef23a64737800101c6134c31c8a551412239c4c289f50a4608840e985a107661a043b28a72802f00fc028801700da26ac7378e990ef2289418b859f143e288c4fd88d912f2050c1db829705dd01b64d5864f1cde194c2ca8a2506620c5c00080e30952134c1a989fb13ce0b0c46c4017807e014400b80a91cde1de474c89b312d6269c465806d03a6172a054c9b51d3226cc30b85230ca6193c2ca87791cde00042cf80e30952134c4b589a7119626a44d281d3085e106453980af0ec6247438b85890c0a26c200bc03f00a2005c054877901c102a600b83171d3202a430d8e6f0b3e18cc3328a0711ca294c11083331a2e1d7a054c7790cca260a00bc6530ef20cc400b80a9140a260414b8287146502a632983310c3a3a6401a80a9022a016c4bd8ab7141d005e32785950ca60cc43bc8e6f062e054c5028a17099e2adc1a988c70586262426980171d35054e32785bd0b2a194c19887791cde0c5c000859f0152038c25484d306a6054c1ac8ab70f2623142e8897282a7235c4bb89e504421d7c19f86f6822b285455b897e81c7005c28d40a993f22adc4ba405180a228ac0288a2900a207b202dc3730b92185c291843309da0edc0e8874b0e921c843b38735080e100c1ba822b08a611542f0841b0ab204542bd81530d22088c054405180b6298c028805b14ba038c4dd41fb8c66133c755835881c7295c50e84cf06b21e643818291028a24e203ecd671aca112462c405b80b6296c01f805100b61f6403e89b8810b0cd417f407d9012282403e830f028a24da03eca5506e613cc03e8985143610bc07182e1010a1dec13e40e394360cac49b8d6701da091c7b88c3080fb0dcc2798613066a14c43d287a101c636746fb405b899607e4028831703f6016c32d8a33097a01f43a64265866a231a02dc65b140a1734279805b068a28cc219846d0e92285c528870306e60a44042893280b70c5c5198a510866016a0fdc65b03f6081e4c08207142d091e1c6851e840f0cd455b41fb862e29445028a170b8e0dcc279842f00b60d14042832b1266359c076838f18623dbc253405b89e60dcc309806311c614c402d82b10ef501460288a2b145207b632d8a2480a300fc0288a6313762b1c4458a5d1416167c0f68a3909da1b5c50e41ed9416287426783590f361c6c72289f70832162403fc5fd149d014601f805100fe079e3ec8a5a80ff26e41038ef10c2628246298563146e07ec08f87190e920cc419b88e700fe079c526824703d9081e30986351436296c504842f0b82099429882070f461e842fe859d149a14843c282f505d639141d989f484cb282471b833711ce01fc7838e45149a153c4fa8cd506b60ecc20c8e0c840f14c43d287a10e36367410389f519aa10642c4825d8bfa2932103cf4d028218646c288e7177222b20f6c1ed126d07ee50481d1146d014602881f98cb626d2036c9a708da26b2028c4cb007e051418b861300da196c5198933142e13bc028406d865601b418b86130c6a196c4c08a051266285c279829100b6133c0768b2b11c60c246b9807f09a602e20e8c4ed075901b62fe806c827b1e4c24287990c6610cc25e8574827710cc0a184ed07820eb208cc30f00b503f60768a6a80db186c32d8ea503f203f4219842f15762a2c4e38e450b9a13cc19a8a6d0c9a134403640fd9d4a186c07e89c7123e276426783a481fb186c19a839d0e02081c54540858c2e091c1c386ea807f21040d785fb056600fc24c83430caa021456c8afd15d62b0c54f842f09da1bfc3a587490cea1d9c39a879d0432194445a8af9097e185c1b9870314e6257c22a828f03a203f41688998810b0acc01f84990022195408c813b15b6205c5768ac51de20e5c5508afb0b86389c1db861706e61d2c3a487610b0a1c843b3873508ca100c1ba8a73045611542f081fb022a054c348808504ca02a209dc03f0566126432a83430b3e04ec25f813d0fa2195424c83948277167c15984990caa04ec1ca87d082330e64159403f828a) (ReplayFast.packedGroup 6 0x1ff4455898300b6376c52941038cbe286207ec5fb00dd036e542893f1526021454840c5839627e449289fd05fa27ea04cc5fb0cbe13541ae8a710c02128449a89f314320dac5258f6f1a9901b64fc8925113a278c1228a0080af197c513404d80da013447488d711b6015c0a288b680af23543d385fb086212dc0a1829b061e0a441d7860901b501360368057143a02642fd86031c060c2c041804d14c1020e54b80831539026650e82210ace27dc51c8143025e0a44388408395562514306832880af01b402b8083140a180c701830b0131021e25b8086813306f430984f302a502163048328810701b402b80830c02021404c84b7099a29d204cc0990976279204cc33714d22ab455c89190a6102164fc84b7099a2992041c05700da020c1878601010a285c04c86031251026619b8613085e14c438c87a513d21d7451740858c062492041c099037a0cdc30984f30e9a04644ac406d94e2015c036890f00da13541ae860106d6235446b88d3099a236446f84f3077101b602b8a5d010a13542508141140a01b45124057810603142fd805701fa23f4488890111ee18341948603118503f62fd801881b723e4460861307b1015e06d81030bf6015c53040db8bf6036c08f8143096e040c07e411f8bf6044e32f8a3481b717ec1bd820301b6040e1858e0281b7197c0898da8818b020c2fd80c5003223cc47e88ed1222240447b860d09da0ca470088c30c0a241a062c3f10442036c06289f70b420c3c31c860112ba12ec08184750d0a180c4b04103951e2ad40ff8ac881b7036c18781030b420c3c19b86010256047c0a184fe823f13342d08337023e0ecc20c816f0cbe14c4569416f866e1e943d0871b120636741ef85f502c6370a095c3370256050c1da84bb05aa0f3c2908aae8257180c4a44103866e040c4f489e313ce344c21885da8207180c49d40fd8cbe040a06dc3370442036c2d080fd0406047c32f811315a60bdc3098531085e17d457a411f8cbe2a6207ec143076a12ec0e882d481b7036c07e81430cbe12dc081c33704420f3c25a8a9281fb197c53b40db8cbe29ba062c22113ee168451c8a1d02860dc204cc0fd13f5020e538808307e217ec47484d5044218e453089f71456203450e85a10b7e133404c80290c0a24e407c805101da2c4a04cc9f71416287452784cd0832148406d408387e229c426a85fb01060062042c30b05b1020e301822100de197c31c8a1913e624d4513842f099a16841d982910c2613cc5988f3a80df197c50340579416180c026ca2b147224e4016c60d0275006632f88e48007006400189b8802f184c27787948007000c6db80168007006400b803f0006013401640538bba1b04029402d8d32031421c80b5081a1a6426f8379078e0be428e802d00a7177410281dd0c0d013601f80170006042c21c80b506f21a6420683c709be00b626385188007000c00c81e6800700fc00b801900a600b403781ab1c76015c1a680030a32162c25481fb052e021478d809903a633fc67a804d1c0d000e71d81ab0a2e12041038003016606240c281a31b6228dc0a18c971932313c64a84b71565015e04180570a31020e03781ab05f2014c28b848105ca081c001818d03120b32001c0030105026656e8b0705fe2bba00dc40d0036065a037c51d00af12a4531804d9c76314c51488e7079e28da016c017007e0064029802d035606a471d804d069a015c28c84d301323c6c0378d99030a3bec7aa8103081a165c6da8256813318c46cc851909a606ac0c28efb1eaa040c78d859700de13d436e825680df312c19682a31a1d015e28b869b06ba0614263840c809b38ec0d481ab0792014c02685191e36134c02b85ff06563dc4037858d05c608341678183094d01be205840d0b1e165c0c681851f6e096462584fa80af013428c84d30356051419586310bfa36640c38183030a3bec1688f55081a0f8c0d884f51b620a8c109404d8a2e3682016c017007e006471d802d069a01342418e9b04f63bf47db8057093901360cd8199025602641aa402d80a6147c6f18145065600b403882e30c52147c2408e9b0906366477d8d11009a214452d402d8a3e3a6c17c85bb00e601bc05883631cce3d54081838b0b2e17f4013802d039a3e1c6258285014a05ba029c2650baa1b0408f80530416181a139c5d50d8208ac303826586fa15ac3834053823e06ac13285d50d82145c2dd856d0a8e365410383bf1cbe02cc029411f8a3e09941398c5314c628a408f8a3684f706743df819a84e71754360822b0b76142c393420b8ada3e9c105863084cb0f242ea86c108160e0c1be827304f6181c2ea8f5501620f2420586c1070609cc132827b8ada076c7d342738292129a132c5bb0a3d08ae2b68272818b0314115826483bb07742b6854884cb2bcc36f8af6810b0a5c48988fb010a23fa0fdc993134623244cb833703f5081e6298a631452239c51b89f5066e12ec1e741fb82860f3a00cc0171b6e00620fcc5ab027b134431e401983f229740fc89bb03f2006400b89871456287414b861b099e0d6455b813d066628e434c88e883f3006432d81f9040e2892080c33704c9006600c81f91375006600c806389962b1a00cc017007e00640318a2b14ae185c2918a5d028a287449c842f052207ea031c3170cb6018c21c89f1144a38e434c8a3280c7)))) (q (q (ReplayFast.packedGroup 6 0xf670a8002801b000c70a800c805b28cc3328a34801b01fc531814500fe28a403f802d007a00b403f8003001a0d04033832f1cf9019e309843309222a5414e863714120edc2e687370e961d2449b81e70e421d9c52d880700ce27d406185d71e221bcc0f182da8187295472d8c3c80cf296c033836f1cb6364c2fe89850fae2932006c07f001a17fc0f3400d80fe298c03f800d1451026e076804c801b00b403f800d007b12dc50d400d805a01fc3b78637001a026c1db87370e96312c1428a5b065e1b4c4738131115a016c01e8b190471026e03f8a08801b184c016843300fe1dbc2488a95000608a45048719126e079c00683850103239c19c8984801b1cdc3a786b50e921cbc3a583b70c2610cc38c863702820cc411a88e714b60c0c18580e3143603b4767844102fe05f423484650186069435c8e330e0a026c00680810db20d7a071c7210832101413386d904b901fe0a2802d00fe28ac49c84bd141611b433a879d1d1e2b1c2fe8de48107173c19c828f1d5a2c6a03fc02d03da12f407d846d0cea196c265879d12663a3c2d285fd149100b6001803f00fe28dc3858f4506620cf40418a63029e3d14198870b064228a45048a1b13ea22b429887a50e3600b452d408394c618d45148a09126e286c4c286130a623354076842f051e1e8c75f872f149a14ec2fe8a5e80ff000c01f807f010628e43858a0b029e0c844fb8a1d115e08643cd871b005a2972041c07f000600fc041865b1465020e0a7870b1e8a0c84198865b010603ec07185311449038e3d0866f01c6335410c863d0b56226a071c7a10cde227c4f285ad0279020e185836080ff000c01f812b1472053c3858f45067a020c5158a0b0c6601fc49e894b0fba246c26885ab02a210bc7a7861b01c618f203fc63313ee28744c3873b190a10bc30d828f0f323afc03f40e38f2625a414c832f046a038c2fe89608257000c01f80830cb628cc32d86590e163d14198833d01f6289429887a30f4219bc09581f9124504ae3098633190a27cc4b9828f0bfa068207dc65b1409036e4fd83cf11a9020e185831d06c224aa026c4670121000e0058db7009a26ec02689ab007e000c005804d01b603ec21c8899134a26a434c89ad076a19cc3a5871b035a020a07dc03f0006002c02680db022a26a444c88cb043a173c4d285af0c6a26d4142828101f626b427783b50ce62c846fe40fb89aa1a6c1b380fa82332c446fe40fb850a26a444c88cb136a26941408ddd0ad1036e4d585fb1cd626b44dd85b90c0613bc4db89a9123a119c25b80ed01220ed44d284d90a5a39e407d8b5e80af11843ba8f391e3501360058db701b628ac06d803f0006002c08c856700ae180c25b863912720a44076804d13ee13642fd80b914c101361488433028611d4097804d0442186c13e88e90216261a08cca1d01b7036c01f80030016015c08c8603023e1824194865f129d047e2fd8a268233015c25b84310286184c3bb804d0c0624cc32f85fb1269036e07e80da822b180c1938e0281fb197c50b40db81b617ec00140db8206296202bc0571cd628ca062c21f11c9015e73585fb00ad02661228a2e80d321fc79c4057946a197c51c400b800600fc00580571cde3a643bc89b300d202644df89cd119a25b41b984ed0c2e10cc0e98a730ec61da43a387390e6e114c254885281331c544d640699d3226cc3bc8e6f0e2a00042fd89ad013212dc4d389ab0c2e0dcc27687370ec21d2c2338767119e01a44b74099938a26f44e481151785015e00589b50016000c2fd80991386277c4e889cb08ce015c4ea83b709da12dc04880ed0c06248202bc9d100ae272a04cc00b000617ec32f89b6810718044d8405b8b460a0410e82428017000c01f800b0ef2016c2fd80e080b71de474c8e6f0e2a17ec041805b0132050c362874f1c4a031416e813311c90316362874b0ece260c15f83290c0625fc5e18916813325ec16e8a3480b7283c0a18977142a026457088f50f8a016a04cc03500b62ac2041c5fb0ef23a647378715010625d416e8a06810723bc5438a8d1316088c544400b8006002c01f4057885e03f2005c603001500b62668dd88017015c2fd800b005a2a5c55a8ae915ae25546798329096e1b1407687490e5e1b84220861f0551002e02b85fb0016036c5068a1f028610c43628929009a1824513404d861e0f02005c04d00ae17ec00589271256050c27784b70eee03143a48735116224d442b836f06e6364c498400b8016015c18782910106026451940b988ce29ac5898edf165d02663098143096e0f0a041c30f0c2627e409d8a0e80af002c31c85fb14b2015c5658ae512ce29c4300842f0c1a119c1488a81160213342a04057944a24cc02b84f3142e13541ae80ed14e212843008f6f06d602e461c4057942e17ec4a086130c720a445388601085e278c5038a01099a119c2a0400b809a015c04c85fb005a2a5c55a8ae915ae25542e182dd0652050c36283b7132a182c0058adf1bb622ca016c02d010624e431c830f1472050c1db84b703a20144530402d92962b345608a8f061e00b204cc0570bf628ac50e842f013203f62338a710c022b444fb86ed149d026626a835d104222442df802914e2180407c8a8316060dac61b4057809a02642fd80fd00ae17ec2e081030226050c36283b7096e002c09683350cbe) (q (ReplayFast.packedGroup 6 0x3e00780af01b9049e77281d5123904666f88a32822713242588a3681f7206448e8317126d02be2fd800f013313e413a407f888e113c62e40759a320abc67e40558166015200dcb091bca27745848967121e108c4d04013802603ec0078003007e36b403180af0c0236b4185801b02823dbc2fd805701be01d425b805280eb17341db810b026e1d2c3a4874f0e5e1ad4029807f0cbe01d449a80931d8901fe4998a251c9e296203ac6350cbe24d452580ed03761b645a4817d039e08dc4374029813227a200dc6011b5a006c31a830b0bf60ddc142805701be17341db810b020e016c25b87a701261d2c3588f711cce03e403f8075005208f411d823703922c5c3aa410b9156197c454405b876e18d408387a70e961b4c02d8a490b52238a02dc05b0189041e34a8a17124e235c3688a1281bf01bc502404d809a344c4f2409b87a2026403689050976037c04d84a5086610c450640fb8c82004a026c9e51246279c4f489f301da241402640e3924e286416b897681bf22ac450889f01be013204cc8a312560264507409b926628945198a1714ce026c52c40df912a03b444f40db926628cc45489f10762285a061c9fd114624ac4f48a0f1bb2025c0768660816b225c19c8892815f282c49c8a2b147213b41db85fb143a298425b809a811b30945c781771aa102066128c8702c2354200dc01b09e213bc4fd407f80fe02040b8815b16a9020663f815716fd01fe6338cad02ca2d92034c06900fe05b40ad8be680ff17dc611406998d232dc0b08bf680cf019c6118cb702d22e32033c2a702da05c45a04063864a08a42dc8df9060e0b642fd876d044e1d6432283310682061c0a084a90e76019c03182de80cf3bec43f851e80c7006c27880da80a703f450c401b94fa27f2007c0130c0600fc009800f0005006604685d50035005e5c281b91965003e03f80b500d2030c007833d046602942fd8063050a006451c8a33114627a46f880971702192c5bc400f80fe01a406180b500a60a1400d80df001e23a444988e311b2234c2d1809709de10cc25d82bd1701003e31b828500ce08c400783b5002e289452888a909de10cc291821d0b5e0202007c61112e6226c4f389ef0106003c0e9821d09de1e7a00bc0af112e228419c8017113d037e06f88da80373b6c0e383670036147a033c63714ae24e44fb88af14ba148c18c806681bf24ac51c8a33114625ec51889e906320ce41344069864a08a42fd876d044e1d643008307030e01a42b780331df61a7a061c5b709b2107c2968db11b2d01fe2fd85d5016a008406f808d0186042c063801980fe23a400c88e280ff18dc142807f0b9e038c51288a913e213bc219821d076a025c2d781190929038e32f88ab015e27ca063c0571471030e02980c311c6059c47240c3850a0ba439d808d0186031c07f8a25115227c42778097171d031e39d80c702ce22aa061ca3302ce28d2010c5d5064a08a42dc82270eb218042cd8147029611340108de9078e030a03fc637127227dc4578a5d18260c6403f40df8baa16dc26c8e5f1bae071c79140c785d202bc14089731246279c4f982d709de342a061c02f1f4e15340e28364816b13540a7869a815f0a0431b8097161e2e0403384ef063224a2041c9f7067225ca009c013001a195400140819bfa1252031c22f04f217741608285053a09040f0806280ff025c5878067812e0ed4164406387960de202bc1131465004e0a2801280a70d0405a8279048215c4104828d04f5004e00981e70026296c01f8003001a004c5318053067a041c7a283051cb2377c03f8141126e28a451b843309de018c2b184970e921cbc50d80ed00ae1102031c33d1e8a28dc473806714aa09fc2f4806304c2075c3b187470ac61dda031c4ef04dd014e01f8003001a004c53185c1145224dc4c28613051e014c52a852300c60d0421c8f4513ea28dc18285a1076a12ec21984ef02820f5c0fe8a1a80c7295430989850c6a02047a08a37086613bc28180630f41014e49b8985051e184c31a80530102020c51b843309de19343d187d704b9020e2ea8937029e0f243858f4b06c2286c2cd89f5065e335407685b5149a148437a407f867a0c140a381be80c7295429183228027004c0314035925625ec16b8a34802700fc0068003002602bc03f84bd0cb618cc1fa81ed12662944309843309de0c7472589f10872238c2418a170106399c0768981188230c419e832f060a1dc40a080350eee18f43a7857f0d6a0244093817c815f01fc32d806703da24cc4c0861309de0c741478555142d01fe32d8f411465014e2ea86c100a5019e389807e802724e40098a5c806b1e643ce872f0d663b3c0bf835711d5004e01f8003001a019c06f84bd0c3a00d4061863307ea0bcc2cf8e8f14ae202c515827d0f321e4c3ce852308661cbc29f84850d6602bc14a8293130e0cf408383051bbe05042378579077a0eec0098a1d0dfa1c940768ecf067605fc2208c350736031c2124067807e0034001893901be124425e807f00ce2b944d084330c3617f46f2888f1601019e25e86330b3e28ac747843300ce1e6203fc5d50d82099419e810704560aec03f40678bfa019a06fcf41147101fe139872680cf261c30d807e80a70a741a080b50482014c0f180670335030e18e893880ff24e43eb8a4e80cf052c06f83830299) (ReplayFast.packedGroup 6 0x58c05440398362001c13f80fb04ea39bc74c87790cf600e2008c0411a8d003e65c816b1849001e0018445000e00440d481ab001e187423c8e2b00e6069c22c86310222060c0c4818b00f217f42b685731b2a194c3c480ad060a0cac07d806b007b010c01e406b89f2137c07283d1024202dc0218d0f179235646ab80bf07f601aa05bc0431ab9003e04f800e80bf1cec01a809b1c7a038a01ecc29191205846ad400f8022003c015c18b00bd003e054801101f6003c01580750256128400986210ef200f203ac073000500ae008812b000e00440078f7101f606ac25080510c4239bc74c864f1b6e1de405b803501c612dc03a80e70055003e0088003019a001a002c25f001e046c002412b830e017a083c7790c4103966838c83183a34fc69e8d3b0bda10ec17640cd8a2e116a018cdb70c410016100803109f2145c09e812b0c4a0e7c06688010009004600180070eb6004404fc0a9065501a62508069013d004600180070eb60044054ce150c41004600180070eb6001c28e84a90022017e3298620802300440a083311b7e1884737877901c202a4332859f1cc62392008c0fb000e002c04c8dbf0c4239bc6db87790ca61abc0b2809b025a00d41988221028631e458a82fb0bca15ec37b400b9dbe147a003c00301760044003832b02c6060c0c58304800f06c4008805f000e002c00180bb00e603ec13a8e6f1d32194c3bc81ef055a062c0c3818d098a03940988050802306cc0d881b9002203be0c881f4802307d405d800301f606e40a080730662064c13a8e6f1d32193c3bc80ef10e2041c00882ab03e201d2077c4a90bfa06ec07781b70cf6018a0ddc67b135e290c18a88a48373000c03980e5036b03040d9c32b0363385413a41ad82261cec27384eb006a366404d40bb8dca02ec51f4087861e0884043415182a2069e22c858d0c61032e065864b1969069606981748343188c00b416998562e4c0b48cbe82eb213c409416380c2116a004c5090a2a0022015c02b03e104c600781a1026205745a88b35055e2dd20afc15f02c605d45f3415f9682057c5ab417783661c8a020cc1f02ee2e1a01ec2e90082046401e8be9092600d2089ca41022624b20d1c2e905be028c00b41338c1218544c14017802e114409941a197c230345d482af182104be097816b0981032e0658c24826704cc659417f83e227840f7417d869e028c07b417b808609aa094c25b094d04860948121185902fe05f80cd1795046e090811b17c105c612482510b3500be1c0802e80272e5c0098c8e813b0fac2d3809c809f013c1bf81df0c0d05964628c7b11c9055e35880a30233102408c816502c22d0208ccb5702ee2f9a085c1c503b606d2034c069014705c401a405b8222042417340578e76037c08c80a30216015c499831900b5046639d80df02ae13c408c829e82e3026c278873a82df00d425b80e2826f08fc2a28252823f047c09b416d92da04044d0415b934e281c378897482b3037c02984f1175902ae06b827108b9028e05580a2825b0ba407f8933013204b409740e989e2015a03bc0770b2501ae1cf84250e7e01aa055c0ab02d603a20abc925127213c44954155925e24cc45b8915058e24c20a9c34512ad054623f847d00f505360e087a8827b32345ca815d185904ee08883450f1504de27b8cbe826714cc5fb4131989a2ecc1578c76825f2f9c0ac8bf6825b05ac15084c08257322c615815d172502d605a88ae823f047c0ac816b17d9047e637815f17f9044e16b897c80eb2f3403a8c5e820f3504659816d183904161c9839081f30ba403480e3006a03b425b8bef028602e2065ccb902d22e3a05cc9b705ae25aa04dc0cb140d02666418c1d02aa32ca048c197016e098a039ce6701f23b7c082406b873e11ca031ca3d12fa28ec51f82c711b9017e03986f880a335046418161183901366b8844b18c100f66488c3102ba2e62009c15d185d003e6088b7702ba31e2006cf1d0272069a005c05f0885000e0068003023e003c009800b1c2a000c512865f1455004e001866b1449000e001800d002617ec6f58934802700342fd803d0006004c0bd803f17160f343358a16807f28641e68a34807b000c009800d001e17ec27484f9051205ec538806b1b11004e001800f007e27f42718433096218dc0898a0708d62494009800d13f200f429e80ed134e1cb404884850b0e1eb43a181411d9225d201fc003001e044c009800d0932269c01ec9250522072c31c8a0708d613e44fc8289098603b405c80510c822ca2009c00f0006282c3318a04800700f404c810709da00340098601007e380c0018dad001e018c089809b0099044e2fd800c820f00340098601007e380c0018dad001e018c0144099801a004c300803f1c06000c007806300d9003604c8937001e003404c86691265026604c8a29001e00343348a248133003c006812d013204ac083881913721de47378e99130a239c1238a54820f13a41a184990ca2044c51b8e5b14aa185c083412b825a0264007800d099219a4095832b099219a409584e9063a285c3bc8653165610bc4c08331136a0f9c30d828f0af904ae1a184990ca213a432b8a3314a216f430b812a825b003c504800f001a19a450241078b92041a095c373020f0edc39b87610e96143c3b54099801e0264006400f9b6e003a057c107113d))) (q (ReplayFast.packedGroup 6 0x18046d5852d0a320eac0bf856f00f6371c126821a8017003c00480071cf2008400c80250282002c0118edf0bf639ac6db873b004e032c00b83410601009e071803501fe059c4f989350a4e22aa010c00b004a052c0a38003000e00240118edf08f611dc0078e790bf636dc27c82350b720c943b68229004218047c38dab068206442b781b70e76049401781c500a600cc0aa807b0d3e03b406b8c03184e1d440648c1a804b002c003800900463b7c0078e790bf6089c1d18019050a0d3c294880f0bda03fa005c0070012003c73c85fb1cd636dc00a81410015005607081670e7622c4075801d130628644db89f3051e10c419a87448017008c001800f1b6e08b40868f5d0012001c73c840d1f6e003c6db8007001217ec07081671cf239ac005834f01ee1cec07180350c96192421888b1130626dc4f9828f0a85003e00180070012003c26a84d700f2127c1ae8dab1e7e16640a480250356060c22f845b074e00540858e60804b135428e400f804a000c0078027030e194c0c18141000e00240d48e670bf600e4015876d0e7600ec28b86011b4e00a4185808d02de015a01dc003001e009c0c1845a8057000c0038009001e06a40138183004a00e40c386531cce17ec0708167005612a40b780410a3205e4046864b01e62a0a01cc4d907d605e422d40258006003c01381870ca6060c0038009035206ac2fd8a7b00ba022470187590142092422d845f007611dc00a838904ee0092013c009001e001c0d48e670bf600e470a81ab044e009c0ab851709b20ddc39d80df02ae12a4063804309e20112013cedb0b6e009a014c06d09e200a2022cb8f190e05746124043803a028c02f873b02ca02d419c80831306025c3128ba4804f3b6c6e084d9004e0f14300831f0a3100e60038009001e06a473385fb008600e4329818b031a014428b81190d62026c0b7804480a3116c00140398072055a021c00f0006001c00485fb008639bc74c864f0ca6163c0c5805108ee00fc3008327049e09342b78dab08be08547504051801e000c02186530097062c22d4043800e002400781a91cce17ec02185170e76056c45880eb09e22d7c07180808087001c00485fb0a3200e6254802b81c2059c39d815b116203ac00e8983143226dc2788e27051e10c419a81430a6900961a6873b02b603ac021804b09e23522007c003001e38543298e99001200940c8803b0fda116a012c003001e001c0398e151d3217ec01280f911610096003800300e617ec3208601023e15bc08285e714b2188c01c400f800e17ec0128f6f001e068c3208060801f002428e8007004a002402c80030bf6003c01d867f021a01441a6802308ee064c7b784d9011e1d041c4802a801f01642dc8f6f064a1db4322833109521cec09980df00be03a40078d4280c3019c051834a80af1cec06d810300de059c061843109e227cc25288aa804b000c00380090bf6008c23b8edf00d205f426c80931f6e065c0cd810d1eba01841138341014a029c21b802500e207a40e480630b1e16c432183f300ad018e05280a7000e17ec30081f70a96177c04540618012001c2fd806909b23edc0cd814d01c218fc05587570c0207dc2b785d708b900ae39d88b102b203aa011c51f00110076099873a8013001c2fd80090ef200aa004c0070bf600246db802a8013001c2fd801d0012061c011403f8c8a025422d4009800e17ec00e80070006002401f8e990ca638540c8864110e200ec22d825508bd00fe003801d00c203d4230830d19961ab439d803f09d637d45388efb13e6105c18d403f861a1ab439d8df5007e24d2004c007003a18047b7808719963a9c0158e6f1d32194c70a856f03de0a2c0c8819303b20494070803311621f6c1e9800900c5021e00e800308b606443298061841e0c3200ec0070bf60074001875308b6062c011c65300550076003801d1b6e021a00ec0030122008c030801d064e3854015401d8046001c11380030122018400e80e08047008c00180910ce2042400386010bf6048c082802b1d3200ca048c0070bf6083c0d74039825e0262011c0070006008c039834f04c603dc0b181ad0d5e00e2011c023010f17ec01540799b5a0c9c16c406b9faa3b6c01384d90b6e107c3008da280b339e41b34051833a033c7db81c11c0608941268f3f08be116c1d3801504ee0e22025c8b10136038c0b28087017100e601a811309ca026a015c0dd0619001e001800700a2012c01c802b08f2116431882170752181c3ad402b815200e400180510212012c003805901b200ac23c8f1902a100ae028802b00b300e4001875b0006001c028810d0ce200e419580fb022218847378e990c9e36dc32982850f0e36ec2ca8191032a129c04c82630182026c26f851f023e0f947ae824b00660fe201cc1b3000e000c02881091bce00e2028c00300a20cac70a809100b1014603580070006014470a8079012338ac31040799e92116a028c075000e01ac00180fb00b238ac3108e6f0c9e36dc32987790f0e16540c3818d08b6129c04a80510136038c01a84b71ae635ac1fd8bcc80b3001c03580591e1d01ae001806b1c56027c001806b1c5602a4001806b1c5601d400380fb0c4239bc14287871b6e38ac74c8dbb012201e4438803b0b6501e603c869f02d2179c0d08a5880f3035c38f824b07b901ae00180390656) (q (ReplayFast.packedGroup 6 0x147a001c0030011001e00180068027000c3cb40118006212a006c04b08f21de41a1800c80070074001829b0bf60042001c29b0006211c30e80048023000c424400f908e003c41b400d800a0382004c6531d3218c40a2818b08b60d0c78b883d10620cac00d8012800b05140028003002a20ec70a883105ba1de44154005800a005c4244005815218843bc801f0cca26dc2cf86330c42001451380091cde2392004cdb7140e002474c8a528013260c0e989b704420ccc30d826d00121d7a002c01f0cca260c2cf8633017618843278db70ca639bc00285bd0ba6281c19888e5001a294c1db82210021007e05d86210c9e39bc2e9801f1c2a1de452f8a5511ce36fc4c28c5315c1007e0a2801e801b00b451b4005800a116c006851710e200640028e2b0239003600680051c5639140a780230032003c41d882d00422162011c51d09aa00147158030801b128426a86af000a38ac3ec40059c8a008c24f8da1094221e42ca81910cae0064007800d10ba17ec00240239c8a008c0a78183031e0644012851f0ca607ac00c800c804713547228d990d5e006400780230cb6217200ec603003900360068027022d003608b800f0019009e007885c804736647a18022804b38ac0c1875a8047216c007888c803f1c5400f402185ba20ca00cc1450005003e0118007004615740078887107212a441d8e990766211401085fd1085003e011800f00461e5c00c8518804720e4443802500461e0c30088430e2a0ecc2ad883b107e12cc6be402580ca008e2fd8848804315446be40099092002452f401f8006212a00ec003104d006e4258311104d006623c8000802f180c00140118ee617a4008400b8ef220ec0058830801b00344194015909a211c32f88488017002c424401380fa01fc02640118a460884440400f8aba211a006c82d0dce2162005c2dd1055001e003884c80130c5c4db4007908e001632d884a8007002c2fd8003001601cc00280070272002400684790356116c088818b0306062474080770ca602b418280fb065605ea006c005000e00343bc82748013000c002800b00e61874003813901aa3c7423c845b0222062c0c1818900b63a047b0868300ee194c0f980ad0bfa116418281c301f60cac01e812909f212a426f83d100121f046b785e91a29002600485f11a1e355c6af80bf06d1002e00280070272000c0078fb305d23dcc7ba8e2105e21b543bc8593042204d400a800b064e1afc708849f0021002e0018007000a355409c8fb31ee60ba47ba85930016388409a87790daa003c16c8012802b000c00380051aaa0ba428b8da480273844008c187002d003e001800701aa001409c82e91c423dcc2c9800f025204d43bc86d51f6600543a8868b002203b449c865f1269004643980fd1439003e0c38e10800f003c00280070a3a004a007c003000a001c00c847905d21de436a800f09aa03c40688edf09b23dd4088801110a2005200cc007000a18b4002872b000d004e316872a80233edc1b6400f800a001c316800b800a041c1744009803605b419c801b02022332003c51f0006001c0028da505d217ec077845a800f147c002800300ea369417480070bf606d2003c35105d10016001800b0daa001c004800f022a001403c814102221de42fd82cd06620d1400e40058006002c36a800f064e04440398005056e065a002c003001600141a283fc800b000c00380090016044436a800f064e049c03981151db6180403c85fb088a0a1400280131a2602ba007c00b000600440108009000e000c0078e6b00161b540088e7902220b341988153003d004600780030012002c0398007021e004400c818d07f900660048003000e002c007811100e6043c00881ab1cd61de436a85fb00320094152860105f20d1c15c856f004500960018da50015008e71882090066005405e87511ed603b40818a1c802304442dc8e790332065c02480b101663edc0178e3102e605da007c00b000600440078021830e0ff2007c0070006002c004851f08ee003c26a8df31b5616fc0f28e30801f0044001800b02221b5416683450662001c0048073001e007e0a087790bf600763008015018a007432f89bb13ee28e427f8a1c803b26dc4f98a3509fe2862008c003000e0024005811100e616e43bc86d50bf6135c00881ab1b4a11dc01f845f07fa38c41a2813702e6013c2ef8e6102e2005e0238015802a24ca008c235022213e42228199032e049409d834f027e147c23b880f002e2964311817501a6004200bc5ed0bce0694294401594b2297451989b5010a285a008c5290a1a08040648283169e1b6c352801e801f044426c86011b56116c22f83fd1c6211dc0e181e5001e061c28e400f821e0272005c00b002e061c0038003001217ec0078db71cd606a40a08185003200543b68a7b0306399c39d8027019a023432580108033107c20686010385005e0038009001e002c0d4801700d60064733819f0bf639ac6db8021023205bc00e4021800e00242fd800f1b6e39ac00581a91cce005c0358019033e12a400e815f0c82097a00ec73b0c6a0074071803501fe10c40b3898313e624d4455828f012e03b418c8b0d006e060200cc4d90b6e14b200bc003000e002400581a9035617ec0078e6b1b6e089c0708167002e00547be80ea802f16e42fd8e0309b2107c02a8d9b0872) (ReplayFast.packedGroup 2 0x32000c00280011c2a001a002c013000a002400340038032211a000c83d000e194c2228847000236dc0078839001639bc412801110620d2441580130a3e3a640018187108a0b4c7a682c503a620fc31d800c8013194c23c8008801b172c39b4009801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22892 : (runProg 6 (evenMask 217) (s22892,get4 s22892 0) p22892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22892 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4459 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R (R Z5602 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1995,(R Z7079 u111 111),Z1995,Z1995⟩,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z181 1),(R Z4887 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1186,(R Z5704 u120 120),Z1186,Z1186⟩,⟨Z2285,Z7341,Z2285,Z2285⟩,Z3357⟩,⟨⟨(R Z515 u15 15),Z5291,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1476,(R Z5859 u120 120),Z1476,Z1476⟩,⟨(R u64 Z2460 64),Z7610,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3620⟩,⟨⟨Z678,(R (R (R Z5439 u32 32) u96 96) u120 120),Z678,Z678⟩,⟨Z1802,(R Z6826 u111 111),Z1802,Z1802⟩,⟨(R u53 Z2725 53),(R (R Z7805 u104 104) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4728,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R (R Z5618 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2044,(R Z7122 u104 104),Z2044,Z2044⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z275 u78 78),(R (R Z5118 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1300,Z5736,Z1300,Z1300⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z7393,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3422⟩,⟨⟨(R u4 Z560 4),Z5339,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1531,(R Z6481 u111 111),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7657 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3684⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5505 u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1837 4),(R (R Z6871 u104 104) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2756 53),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R Z5635 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z2159 u58 58),(R (R Z7160 u104 104) u111 111),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u122 Z3203 122)⟩,⟨⟨(R u4 Z341 4),Z5205,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1351,(R Z5767 u106 106),Z1351,Z1351⟩,⟨Z2360,Z7449,Z2360,Z2360⟩,Z3493⟩,⟨⟨Z599,(R Z5369 u120 120),Z599,Z599⟩,⟨(R u79 Z1593 79),Z6737,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2635,Z7693,Z2635,Z2635⟩,Z3729⟩,⟨⟨Z888,Z5540,Z888,Z888⟩,⟨(R u117 Z1903 117),Z6964,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2808 53),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4851 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R (R Z5651 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2242,(R Z7254 u111 111),Z2242,Z2242⟩,(R u64 Z3270 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5242 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1424,(R Z5811 u120 120),Z1424,Z1424⟩,⟨(R (R Z2400 u78 78) u106 106),Z7502,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3566⟩,⟨⟨Z659,Z5407,Z659,Z659⟩,⟨Z1736,(R Z6776 u111 111),Z1736,Z1736⟩,⟨Z2683,(R Z7742 u104 104),Z2683,Z2683⟩,Z3782⟩,⟨⟨Z954,Z5586,Z954,Z954⟩,⟨Z1949,Z7043,Z1949,Z1949⟩,Z2871,(R (R Z4421 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4466 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2022,Z7091,Z2022,Z2022⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z206 65),(R Z4895 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5712 u106 106),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2291 u106 106),Z7353,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3376⟩,⟨⟨(R u79 Z526 79),(R Z5303 u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5871 u120 120),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u64 Z2464 64),(R Z7637 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3637⟩,⟨⟨(R u79 Z736 79),(R Z5450 u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1814,Z6831,Z1814,Z1814⟩,⟨(R u53 Z2732 53),(R (R Z7834 u104 104) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4795 u78 78) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2054,Z7128,Z2054,Z2054⟩,(R u122 Z3092 122)⟩,⟨⟨(R Z302 u15 15),(R (R (R Z5123 u32 32) u96 96) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1311 u58 58),Z5750,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2348,Z7424,Z2348,Z2348⟩,Z3428⟩,⟨⟨(R u4 Z566 4),(R (R Z5343 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1548 u96 96),Z6549,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2576,Z7665,Z2576,Z2576⟩,Z3694⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1854 68),Z6891,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2760 53),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1110,Z1110⟩,⟨Z2196,(R Z7170 u111 111),Z2196,Z2196⟩,(R u64 Z3217 64)⟩,⟨⟨(R u4 Z351 4),Z5220,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1375,(R Z5778 u106 106),Z1375,Z1375⟩,⟨Z2364,(R Z7462 u104 104),Z2364,Z2364⟩,Z3503⟩,⟨⟨(R u79 Z638 79),(R Z5374 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1598 79),Z6744,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7702 u111 111),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3737⟩,⟨⟨Z911,(R Z5548 u106 106),Z911,Z911⟩,⟨(R u117 Z1911 117),Z6992,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2818 53),Z4222⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4859 u78 78) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,(R Z5664 u106 106),Z1146,Z1146⟩,⟨Z2246,Z7296,Z2246,Z2246⟩,(R u64 Z3278 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z5246 u32 32) u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1442 u96 96),Z5815,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2406,(R Z7516 u104 104),Z2406,Z2406⟩,Z3577⟩,⟨⟨Z663,Z5416,Z663,Z663⟩,⟨(R Z1762 u106 106),Z6783,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2696,Z7752,Z2696,Z2696⟩,Z3791⟩,⟨⟨Z964,(R (R Z5590 u32 32) u96 96),Z964,Z964⟩,⟨(R Z1971 u104 104),Z7058,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u64 Z2877 64),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4578 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7108,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨Z225,(R Z4902 u78 78),Z225,Z225⟩,⟨(R u57 Z1242 57),Z5717,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z7359 u111 111),Z2295,Z2295⟩,Z3385⟩,⟨⟨(R u79 Z538 79),Z5311,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1507,(R Z6017 u111 111),Z1507,Z1507⟩,⟨Z2472,Z7644,Z2472,Z2472⟩,Z3647⟩,⟨⟨(R u79 Z743 79),Z5476,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z6839,Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z7849 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5627 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2089 57),(R Z7134 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u79 Z316 79),Z5136,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u122 Z1329 122),(R Z5758 u106 106),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2352,Z7432,Z2352,Z2352⟩,Z3455⟩,⟨⟨(R u68 Z581 68),(R (R Z5347 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R Z6689 u111 111),Z1553,Z1553⟩,⟨(R u122 Z2600 122),(R (R Z7675 u104 104) u111 111),(R u122 Z2600 122),(R u122 Z2600 122)⟩,Z3712⟩,⟨⟨(R u65 Z840 65),(R (R Z5515 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u104 104),Z6910,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u117 Z2784 117),(R (R (R Z3999 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4839 u78 78) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1122,Z1122⟩,⟨Z2209,Z7191,Z2209,Z2209⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u68 Z365 68),Z5233,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1393 u89 89) u123 123),Z5790,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2368,(R Z7475 u104 104),Z2368,Z2368⟩,Z3530⟩,⟨⟨Z645,Z5387,Z645,Z645⟩,⟨(R u65 Z1689 65),Z6754,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z7727 u111 111),Z2667,Z2667⟩,Z3754⟩,⟨⟨Z917,Z5558,Z917,Z917⟩,⟨Z1924,Z7009,Z1924,Z1924⟩,(R u53 Z2822 53),Z4250⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1164,(R Z5670 u106 106),Z1164,Z1164⟩,⟨Z2266,Z7303,Z2266,Z2266⟩,Z3333⟩,⟨⟨Z462,Z5266,Z462,Z462⟩,⟨(R Z1446 u96 96),(R Z5833 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2415,Z7567,Z2415,Z2415⟩,Z3589⟩,⟨⟨Z667,Z5429,Z667,Z667⟩,⟨Z1770,(R Z6790 u111 111),Z1770,Z1770⟩,⟨(R Z2714 u120 120),(R Z7760 u111 111),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3801⟩,⟨⟨Z969,(R (R (R Z5594 u32 32) u96 96) u120 120),Z969,Z969⟩,⟨Z1975,(R Z7065 u111 111),Z1975,Z1975⟩,(R u57 Z2922 57),(R (R Z4442 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4694 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,(R Z7115 u111 111),Z2033,Z2033⟩,(R u57 Z3014 57)⟩,⟨⟨Z250,(R (R Z5102 u32 32) u96 96),Z250,Z250⟩,⟨(R u57 Z1250 57),Z5729,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2319,(R Z7367 u111 111),Z2319,Z2319⟩,Z3415⟩,⟨⟨(R u4 Z551 4),Z5322,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1517,Z6453,Z1517,Z1517⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7648,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3674⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z5490 u120 120),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u4 Z1831 4),(R Z6845 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2751 117),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R (R Z5631 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2149,(R Z7149 u111 111),Z2149,Z2149⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z334,Z5197,Z334,Z334⟩,⟨Z1341,(R Z5762 u106 106),Z1341,Z1341⟩,⟨Z2356,(R Z7441 u111 111),Z2356,Z2356⟩,Z3470⟩,⟨⟨(R u68 Z589 68),(R (R Z5351 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1571,Z6727,Z1571,Z1571⟩,⟨(R Z2609 u113 113),(R Z7685 u111 111),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3722⟩,⟨⟨Z879,(R (R Z5519 u32 32) u96 96),Z879,Z879⟩,⟨(R u53 Z1887 53),Z6934,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2788 117),Z4122⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4846 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1126,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1126,Z1126⟩,⟨(R (R (R Z2236 u105 105) u111 111) u123 123),Z7250,(R (R (R Z2236 u105 105) u111 111) u123 123),(R (R (R Z2236 u105 105) u111 111) u123 123)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z5238 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),(R Z5798 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2388,(R Z7483 u111 111),Z2388,Z2388⟩,Z3540⟩,⟨⟨Z655,(R Z5393 u120 120),Z655,Z655⟩,⟨Z1724,Z6769,Z1724,Z1724⟩,⟨Z2673,Z7736,Z2673,Z2673⟩,Z3775⟩,⟨⟨Z942,(R Z5573 u120 120),Z942,Z942⟩,⟨Z1939,(R (R Z7024 u104 104) u111 111),Z1939,Z1939⟩,(R u117 Z2846 117),(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4881 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,Z5685,Z1179,Z1179⟩,⟨Z2274,Z7333,Z2274,Z2274⟩,Z3351⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5282,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1470,(R Z5843 u120 120),Z1470,Z1470⟩,⟨Z2454,Z7576,Z2454,Z2454⟩,Z3595⟩,⟨⟨Z671,(R (R Z5434 u32 32) u96 96),Z671,Z671⟩,⟨Z1789,Z6820,Z1789,Z1789⟩,⟨(R Z2718 u120 120),(R (R Z7784 u104 104) u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3808⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,Z7072,Z1984,Z1984⟩,(R (R u57 Z2929 57) u58 58),(R (R (R Z4453 u32 32) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4461 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R (R Z5603 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1998,Z7080,Z1998,Z1998⟩,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u1 Z186 1),(R Z4888 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1208 u32 32),Z5706,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2287,Z7343,Z2287,Z2287⟩,Z3359⟩,⟨⟨Z517,(R Z5294 u120 120),Z517,Z517⟩,⟨(R (R Z1495 u89 89) u125 125),Z5861,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2461,(R (R Z7620 u104 104) u111 111),Z2461,Z2461⟩,Z3632⟩,⟨⟨(R u79 Z732 79),(R (R Z5440 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1803,Z6827,Z1803,Z1803⟩,⟨(R u53 Z2728 53),(R Z7806 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R Z5620 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2051,Z7124,Z2051,Z2051⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z5119 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1302,Z5745,Z1302,Z1302⟩,⟨(R (R Z2345 u111 111) u125 125),Z7412,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3424⟩,⟨⟨(R u4 Z561 4),(R (R Z5340 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1533,Z6493,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7658,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3689⟩,⟨⟨(R Z780 u15 15),Z5508,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1838 4),(R Z6872 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2757 53),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R (R Z5636 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z2161 u58 58),(R Z7161 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3204⟩,⟨⟨(R u4 Z345 4),Z5207,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1358,(R (R Z5770 u106 106) u120 120),Z1358,Z1358⟩,⟨Z2361,(R Z7450 u111 111),Z2361,Z2361⟩,Z3495⟩,⟨⟨Z609,Z5371,Z609,Z609⟩,⟨(R u79 Z1595 79),Z6738,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2639,(R Z7694 u111 111),Z2639,Z2639⟩,Z3732⟩,⟨⟨Z890,Z5541,Z890,Z890⟩,⟨(R u117 Z1905 117),Z6972,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2809 53),Z4206⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4852 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R Z5652 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2243,(R (R Z7280 u104 104) u111 111),Z2243,Z2243⟩,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1429,(R Z5812 u120 120),Z1429,Z1429⟩,⟨Z2402,(R Z7506 u104 104),Z2402,Z2402⟩,Z3568⟩,⟨⟨Z660,Z5410,Z660,Z660⟩,⟨Z1738,Z6777,Z1738,Z1738⟩,⟨Z2690,(R Z7748 u104 104),Z2690,Z2690⟩,Z3786⟩,⟨⟨Z956,(R (R Z5587 u32 32) u96 96),Z956,Z956⟩,⟨Z1959,Z7053,Z1959,Z1959⟩,(R u64 Z2873 64),(R (R Z4422 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4467 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7093,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z207 65),(R (R Z4898 u78 78) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5713 u106 106) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2292 u106 106),(R Z7356 u104 104),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3380⟩,⟨⟨(R u79 Z531 79),Z5305,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1500,Z5872,Z1500,Z1500⟩,⟨Z2465,(R Z7640 u111 111),Z2465,Z2465⟩,Z3641⟩,⟨⟨(R u79 Z737 79),(R Z5454 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1815,(R Z6833 u104 104),Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R (R Z7837 u104 104) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2055,(R Z7131 u104 104),Z2055,Z2055⟩,(R u122 Z3093 122)⟩,⟨⟨(R Z303 u15 15),(R (R Z5124 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1312 u58 58),Z5751,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2349,(R Z7428 u104 104),Z2349,Z2349⟩,Z3430⟩,⟨⟨(R u68 Z574 68),(R (R Z5344 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6557 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2581 u58 58),(R Z7667 u104 104),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3696⟩,⟨⟨(R u79 Z793 79),(R (R Z5512 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1859 68),Z6897,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2761 53),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R (R Z5640 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2198,Z7173,Z2198,Z2198⟩,(R u64 Z3221 64)⟩,⟨⟨(R u4 Z352 4),(R (R Z5222 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z5785 u106 106) u120 120),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2365,Z7466,Z2365,Z2365⟩,Z3505⟩,⟨⟨(R u79 Z639 79),(R Z5381 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1599 79),(R Z6745 u111 111),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2663 u113 113) u123 123),(R Z7706 u104 104),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3738⟩,⟨⟨Z913,(R Z5550 u106 106),Z913,Z913⟩,⟨(R u117 Z1913 117),(R Z6995 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2819 53),(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4860 u78 78) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,(R Z5665 u106 106),Z1151,Z1151⟩,⟨Z2248,Z7297,Z2248,Z2248⟩,(R u64 Z3281 64)⟩,⟨⟨Z453,(R Z5254 u120 120),Z453,Z453⟩,⟨(R Z1443 u96 96),(R Z5819 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2409,Z7522,Z2409,Z2409⟩,Z3579⟩,⟨⟨Z664,(R (R Z5418 u32 32) u96 96),Z664,Z664⟩,⟨(R Z1763 u106 106),Z6784,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,(R Z7755 u104 104),Z2700,Z2700⟩,Z3792⟩,⟨⟨Z966,(R (R Z5591 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1972 u104 104),Z7059,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2878,(R (R (R Z4430 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4638,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2029 u111 111),Z7109,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3011 57)⟩,⟨⟨Z228,(R (R Z5060 u32 32) u96 96),Z228,Z228⟩,⟨(R u57 Z1244 57),Z5722,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2299,Z7360,Z2299,Z2299⟩,Z3386⟩,⟨⟨Z543,Z5312,Z543,Z543⟩,⟨Z1508,Z6153,Z1508,Z1508⟩,⟨(R u64 Z2473 64),Z7645,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3651⟩,⟨⟨(R u79 Z745 79),Z5479,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1822 4),(R Z6842 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2741 117),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4814 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),Z7135,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z322 79),Z5164,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u122 Z1330 122),(R Z5759 u106 106),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2353,Z7434,Z2353,Z2353⟩,Z3456⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1564,Z6716,Z1564,Z1564⟩,⟨(R u122 Z2601 122),(R Z7676 u104 104),(R u122 Z2601 122),(R u122 Z2601 122)⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R (R Z5516 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),Z6922,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2785 117),(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4841 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,(R (R Z5644 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2210,Z7228,Z2210,Z2210⟩,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u68 Z366 68),(R (R Z5235 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z5793,Z1394,Z1394⟩,⟨Z2376,(R (R Z7476 u104 104) u111 111),Z2376,Z2376⟩,Z3531⟩,⟨⟨(R Z650 u78 78),Z5388,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1698 65),Z6764,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z7728,Z2668,Z2668⟩,Z3756⟩,⟨⟨Z935,Z5564,Z935,Z935⟩,⟨Z1928,(R Z7010 u104 104),Z1928,Z1928⟩,(R u117 Z2843 117),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4865 u78 78) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1172,Z5680,Z1172,Z1172⟩,⟨Z2267,(R Z7304 u111 111),Z2267,Z2267⟩,Z3335⟩,⟨⟨Z464,Z5267,Z464,Z464⟩,⟨Z1447,Z5835,Z1447,Z1447⟩,⟨Z2418,Z7568,Z2418,Z2418⟩,Z3591⟩,⟨⟨Z668,(R (R Z5431 u32 32) u96 96),Z668,Z668⟩,⟨Z1782,Z6791,Z1782,Z1782⟩,⟨(R Z2715 u120 120),(R Z7763 u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3803⟩,⟨⟨Z970,(R (R Z5595 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1976 u104 104),Z7066,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z2926 57),(R (R Z4445 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4714 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1018,Z1018⟩,⟨Z2036,Z7116,Z2036,Z2036⟩,(R u57 Z3015 57)⟩,⟨⟨Z251,(R (R Z5115 u32 32) u96 96),Z251,Z251⟩,⟨Z1288,Z5730,Z1288,Z1288⟩,⟨Z2320,(R Z7384 u104 104),Z2320,Z2320⟩,Z3417⟩,⟨⟨(R u4 Z554 4),Z5326,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1518,Z6455,Z1518,Z1518⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7649 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3675⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5494,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1833 4),Z6846,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z5632 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2151,Z7150,Z2151,Z2151⟩,(R u64 Z3174 64)⟩,⟨⟨(R u4 Z335 4),Z5199,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1344,(R (R Z5764 u106 106) u120 120),Z1344,Z1344⟩,⟨Z2357,Z7442,Z2357,Z2357⟩,Z3471⟩,⟨⟨(R u68 Z590 68),(R Z5353 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1576 u15 15) u32 32),Z6732,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2613,Z7689,Z2613,Z2613⟩,Z3725⟩,⟨⟨Z882,(R (R Z5520 u32 32) u96 96),Z882,Z882⟩,⟨(R u53 Z1888 53),(R Z6940 u104 104),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2789 117),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4847 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1127,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1127,Z1127⟩,⟨(R (R (R Z2238 u105 105) u111 111) u123 123),(R Z7251 u104 104),(R (R (R Z2238 u105 105) u111 111) u123 123),(R (R (R Z2238 u105 105) u111 111) u123 123)⟩,(R u64 Z3266 64)⟩,⟨⟨Z387,(R (R Z5239 u32 32) u96 96),Z387,Z387⟩,⟨Z1418,Z5800,Z1418,Z1418⟩,⟨(R Z2395 u106 106),Z7484,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3547⟩,⟨⟨Z656,Z5395,Z656,Z656⟩,⟨Z1729,Z6770,Z1729,Z1729⟩,⟨Z2677,Z7737,Z2677,Z2677⟩,Z3776⟩,⟨⟨Z947,(R Z5582 u120 120),Z947,Z947⟩,⟨Z1942,(R Z7025 u104 104),Z1942,Z1942⟩,(R u117 Z2847 117),Z4302⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4882 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,Z5691,Z1180,Z1180⟩,⟨Z2275,Z7334,Z2275,Z2275⟩,Z3352⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5283,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1471,Z5845,Z1471,Z1471⟩,⟨Z2456,Z7586,Z2456,Z2456⟩,Z3596⟩,⟨⟨Z672,(R (R Z5435 u32 32) u96 96),Z672,Z672⟩,⟨Z1790,Z6821,Z1790,Z1790⟩,⟨(R u53 Z2722 53),(R Z7797 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3809⟩,⟨⟨(R u4 Z980 4),(R (R Z5599 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1986,Z7073,Z1986,Z1986⟩,(R u122 (R u121 Z2973 121) 122),(R (R (R Z4454 u32 32) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4462 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2001,Z7083,Z2001,Z2001⟩,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u1 Z187 1),(R Z4889 u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5708 u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2289 u106 106),Z7349,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3373⟩,⟨⟨Z523,Z5296,Z523,Z523⟩,⟨(R (R Z1496 u89 89) u125 125),Z5866,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u64 Z2462 64),Z7628,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3633⟩,⟨⟨(R u79 Z733 79),(R (R Z5441 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1808,Z6829,Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R Z7812 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2052,(R Z7125 u111 111),Z2052,Z2052⟩,(R u64 Z3071 64)⟩,⟨⟨(R Z279 u78 78),(R (R Z5120 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1305,Z5746,Z1305,Z1305⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7417 u104 104),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3425⟩,⟨⟨(R u4 Z563 4),(R (R Z5341 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1535,Z6517,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7661 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3691⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5509 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),(R Z6875 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2758 53),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R (R Z5637 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2189,(R Z7167 u111 111),Z2189,Z2189⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u4 Z346 4),(R (R Z5209 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1363,(R Z5772 u106 106),Z1363,Z1363⟩,⟨Z2362,Z7451,Z2362,Z2362⟩,Z3498⟩,⟨⟨(R Z621 u15 15),Z5372,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1596 79),Z6739,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2649,Z7695,Z2649,Z2649⟩,Z3733⟩,⟨⟨Z891,(R Z5542 u106 106),Z891,Z891⟩,⟨(R u117 Z1907 117),(R Z6976 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2810 53),(R Z4213 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4855 u78 78) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1141,Z5655,Z1141,Z1141⟩,⟨Z2244,(R Z7281 u104 104),Z2244,Z2244⟩,(R u64 Z3275 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5244 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1430,(R Z5813 u120 120),Z1430,Z1430⟩,⟨Z2403,Z7508,Z2403,Z2403⟩,Z3569⟩,⟨⟨Z661,(R Z5413 u120 120),Z661,Z661⟩,⟨Z1750,Z6781,Z1750,Z1750⟩,⟨Z2692,Z7749,Z2692,Z2692⟩,Z3787⟩,⟨⟨Z958,(R (R (R Z5588 u32 32) u96 96) u106 106),Z958,Z958⟩,⟨Z1968,Z7056,Z1968,Z1968⟩,(R u64 Z2874 64),(R (R Z4425 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4468 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7097,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z208 65),(R (R Z4899 u78 78) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5714 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2293,Z7357,Z2293,Z2293⟩,Z3382⟩,⟨⟨(R u79 Z532 79),(R Z5308 u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1505,Z5957,Z1505,Z1505⟩,⟨Z2469,Z7641,Z2469,Z2469⟩,Z3642⟩,⟨⟨(R u79 Z739 79),Z5462,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1816,Z6835,Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z7838 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4801 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z5625 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2056,Z7132,Z2056,Z2056⟩,(R u122 Z3094 122)⟩,⟨⟨Z304,(R (R Z5125 u32 32) u96 96),Z304,Z304⟩,⟨(R Z1313 u58 58),(R Z5753 u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2350,Z7430,Z2350,Z2350⟩,Z3445⟩,⟨⟨(R u68 Z577 68),(R (R Z5345 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6623,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2582 u58 58),Z7671,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3707⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5513 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1860 68),(R Z6898 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2762 53),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,(R (R Z5641 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2204,Z7178,Z2204,Z2204⟩,Z3237⟩,⟨⟨(R u4 Z353 4),(R Z5231 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z5787 u106 106),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2366,(R Z7468 u104 104),Z2366,Z2366⟩,Z3527⟩,⟨⟨(R u79 Z640 79),Z5384,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1601 u96 96),Z6746,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7708,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3739⟩,⟨⟨Z914,(R Z5555 u120 120),Z914,Z914⟩,⟨(R u117 Z1914 117),Z6997,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2820 53),Z4242⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4861 u78 78) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R (R Z5668 u106 106) u120 120),Z1155,Z1155⟩,⟨Z2254,Z7298,Z2254,Z2254⟩,Z3321⟩,⟨⟨Z459,Z5257,Z459,Z459⟩,⟨Z1444,Z5821,Z1444,Z1444⟩,⟨Z2412,(R Z7525 u104 104),Z2412,Z2412⟩,Z3586⟩,⟨⟨Z665,(R Z5427 u120 120),Z665,Z665⟩,⟨(R Z1764 u106 106),(R Z6787 u104 104),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2701,(R (R Z7756 u104 104) u111 111),Z2701,Z2701⟩,Z3799⟩,⟨⟨Z967,(R (R Z5592 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1973 u104 104),(R Z7062 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u64 Z2879 64),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2031,(R Z7112 u104 104),Z2031,Z2031⟩,(R u57 Z3012 57)⟩,⟨⟨Z242,(R (R Z5075 u32 32) u96 96),Z242,Z242⟩,⟨(R u57 Z1245 57),Z5723,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2316,Z7363,Z2316,Z2316⟩,Z3412⟩,⟨⟨Z546,(R (R Z5314 u32 32) u96 96),Z546,Z546⟩,⟨Z1509,Z6253,Z1509,Z1509⟩,⟨(R u64 Z2474 64),(R Z7646 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3671⟩,⟨⟨(R u79 Z748 79),Z5480,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1825 4),Z6843,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2744 117),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4822 u78 78) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R Z5629 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2140,(R Z7139 u104 104),Z2140,Z2140⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z327 79),(R Z5174 u120 120),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u122 Z1334 122),(R Z5760 u106 106),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2354,Z7435,Z2354,Z2354⟩,Z3458⟩,⟨⟨(R u68 Z586 68),(R (R Z5349 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1566,Z6721,Z1566,Z1566⟩,⟨Z2602,(R Z7682 u111 111),Z2602,Z2602⟩,Z3719⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5517 u32 32) u96 96) u120 120),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u53 Z1879 53),Z6928,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2786 117),(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4842 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,(R (R Z5645 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2215,(R Z7232 u104 104),Z2215,Z2215⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u68 Z371 68),(R (R Z5236 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1396,Z5794,Z1396,Z1396⟩,⟨Z2377,(R Z7477 u104 104),Z2377,Z2377⟩,Z3538⟩,⟨⟨Z653,Z5389,Z653,Z653⟩,⟨(R (R Z1706 u105 105) u113 113),Z6767,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2671,Z7733,Z2671,Z2671⟩,Z3757⟩,⟨⟨Z938,Z5565,Z938,Z938⟩,⟨Z1935,(R Z7013 u111 111),Z1935,Z1935⟩,(R u117 Z2844 117),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4866 u78 78) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1176,(R Z5683 u120 120),Z1176,Z1176⟩,⟨Z2268,Z7305,Z2268,Z2268⟩,Z3337⟩,⟨⟨(R Z487 u78 78),(R Z5268 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1452,Z5836,Z1452,Z1452⟩,⟨(R Z2423 u15 15),Z7569,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3593⟩,⟨⟨Z669,(R (R Z5432 u32 32) u96 96),Z669,Z669⟩,⟨Z1787,Z6808,Z1787,Z1787⟩,⟨Z2716,Z7764,Z2716,Z2716⟩,Z3805⟩,⟨⟨(R u4 Z973 4),(R (R Z5596 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,Z7070,Z1977,Z1977⟩,(R u57 Z2927 57),(R (R Z4446 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2038,Z7118,Z2038,Z2038⟩,Z3052⟩,⟨⟨Z264,(R (R Z5116 u32 32) u96 96),Z264,Z264⟩,⟨Z1291,Z5731,Z1291,Z1291⟩,⟨Z2321,(R Z7386 u104 104),Z2321,Z2321⟩,Z3418⟩,⟨⟨(R u4 Z555 4),(R (R Z5327 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1519,(R Z6469 u104 104),Z1519,Z1519⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7650,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3677⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5501,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u4 Z1834 4),Z6861,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2754 53),Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1092,(R (R Z5633 u32 32) u96 96),Z1092,Z1092⟩,⟨Z2154,(R Z7155 u111 111),Z2154,Z2154⟩,(R Z3183 u58 58)⟩,⟨⟨(R u4 Z339 4),Z5200,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1347,(R Z5765 u106 106),Z1347,Z1347⟩,⟨Z2358,Z7444,Z2358,Z2358⟩,Z3472⟩,⟨⟨(R u68 Z592 68),Z5362,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u79 Z1591 79),Z6733,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2623,(R Z7691 u104 104),Z2623,Z2623⟩,Z3726⟩,⟨⟨Z885,(R Z5532 u106 106),Z885,Z885⟩,⟨(R u53 Z1891 53),Z6944,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2806,Z4178⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4848 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1128,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1128,Z1128⟩,⟨(R (R Z2240 u111 111) u123 123),Z7252,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z5240 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),Z5809,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7486 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3548⟩,⟨⟨Z657,Z5396,Z657,Z657⟩,⟨Z1734,(R Z6773 u104 104),Z1734,Z1734⟩,⟨Z2678,(R Z7738 u111 111),Z2678,Z2678⟩,Z3778⟩,⟨⟨Z950,(R Z5583 u120 120),Z950,Z950⟩,⟨Z1945,Z7038,Z1945,Z1945⟩,(R u117 Z2848 117),Z4311⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4883 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z5696,Z1181,Z1181⟩,⟨Z2276,(R Z7337 u104 104),Z2276,Z2276⟩,Z3353⟩,⟨⟨Z493,Z5284,Z493,Z493⟩,⟨Z1472,(R Z5848 u120 120),Z1472,Z1472⟩,⟨Z2458,Z7593,Z2458,Z2458⟩,Z3609⟩,⟨⟨Z675,(R (R Z5436 u32 32) u96 96),Z675,Z675⟩,⟨Z1797,(R Z6823 u104 104),Z1797,Z1797⟩,⟨(R u53 Z2723 53),(R Z7800 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3823⟩,⟨⟨(R u4 Z984 4),(R (R Z5600 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,(R Z7076 u104 104),Z1990,Z1990⟩,(R u122 (R u121 Z2974 121) 122),(R (R Z4457 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4464 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R (R Z5605 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,(R Z7089 u104 104),Z2003,Z2003⟩,(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨(R u65 Z202 65),(R Z4891 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1231 u120 120),(R Z5709 u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2290 u106 106),(R Z7350 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3375⟩,⟨⟨(R u79 Z525 79),Z5302,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5868,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2463,Z7633,Z2463,Z2463⟩,Z3635⟩,⟨⟨(R u79 Z734 79),(R (R Z5442 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1813,Z6830,Z1813,Z1813⟩,⟨(R u53 Z2731 53),(R Z7821 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2053,Z7126,Z2053,Z2053⟩,Z3072⟩,⟨⟨(R Z280 u78 78),(R (R Z5121 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1310 u58 58),(R Z5748 u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z7421,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3427⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6519,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2560,Z7663,Z2560,Z2560⟩,Z3692⟩,⟨⟨(R Z784 u32 32),(R (R Z5510 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1853 68),(R Z6878 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2759 53),Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R (R Z5638 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2194,Z7168,Z2194,Z2194⟩,Z3211⟩,⟨⟨(R u4 Z347 4),(R Z5218 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1367,(R Z5773 u106 106),Z1367,Z1367⟩,⟨Z2363,Z7461,Z2363,Z2363⟩,Z3501⟩,⟨⟨(R u79 Z637 79),(R Z5373 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1597,(R Z6742 u104 104),Z1597,Z1597⟩,⟨(R (R Z2660 u113 113) u123 123),Z7701,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3735⟩,⟨⟨Z901,(R (R Z5547 u106 106) u120 120),Z901,Z901⟩,⟨(R u117 Z1909 117),Z6980,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2817 53),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4858 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1143,(R Z5659 u120 120),Z1143,Z1143⟩,⟨Z2245,Z7295,Z2245,Z2245⟩,(R u64 Z3276 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5245 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1441 u96 96),Z5814,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2404,Z7510,Z2404,Z2404⟩,Z3575⟩,⟨⟨Z662,(R Z5414 u120 120),Z662,Z662⟩,⟨(R Z1760 u106 106),Z6782,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2694,(R Z7751 u111 111),Z2694,Z2694⟩,Z3789⟩,⟨⟨Z961,(R (R Z5589 u32 32) u96 96),Z961,Z961⟩,⟨Z1970,Z7057,Z1970,Z1970⟩,(R u64 Z2876 64),(R (R Z4426 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4502,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7107,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z219 65),(R (R Z4900 u78 78) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R Z5716 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2294 u106 106),Z7358,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3384⟩,⟨⟨Z535,(R Z5309 u120 120),Z535,Z535⟩,⟨Z1506,Z5981,Z1506,Z1506⟩,⟨(R u64 Z2471 64),Z7643,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3645⟩,⟨⟨(R u79 Z742 79),(R Z5468 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z6836 u111 111),Z1817,Z1817⟩,⟨(R u117 Z2737 117),(R (R Z7840 u104 104) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4809 u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R Z5626 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2086 57),Z7133,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3098⟩,⟨⟨(R Z306 u15 15),(R (R Z5126 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1325,(R Z5755 u106 106),Z1325,Z1325⟩,⟨Z2351,(R Z7431 u111 111),Z2351,Z2351⟩,Z3451⟩,⟨⟨(R u68 Z580 68),(R (R Z5346 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6673,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2585 u58 58),(R Z7674 u104 104),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3710⟩,⟨⟨(R u1 Z814 1),(R (R Z5514 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),Z6904,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2763 53),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4838 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,(R (R Z5642 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2207,Z7179,Z2207,Z2207⟩,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u68 Z361 68),Z5232,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z5788 u106 106),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2367,(R Z7474 u104 104),Z2367,Z2367⟩,Z3528⟩,⟨⟨(R u79 Z641 79),(R Z5386 u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1663 1),Z6749,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R (R Z7720 u104 104) u111 111),Z2666,Z2666⟩,Z3741⟩,⟨⟨Z916,Z5557,Z916,Z916⟩,⟨Z1919,Z6999,Z1919,Z1919⟩,(R u53 Z2821 53),Z4245⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4863 u78 78) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R Z5669 u106 106),Z1160,Z1160⟩,⟨Z2264,(R Z7301 u104 104),Z2264,Z2264⟩,Z3331⟩,⟨⟨Z461,(R Z5258 u106 106),Z461,Z461⟩,⟨(R Z1445 u96 96),Z5830,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2413,Z7562,Z2413,Z2413⟩,Z3587⟩,⟨⟨Z666,Z5428,Z666,Z666⟩,⟨Z1765,Z6789,Z1765,Z1765⟩,⟨(R Z2713 u120 120),(R Z7757 u104 104),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3800⟩,⟨⟨Z968,(R (R Z5593 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1974 u104 104),Z7064,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z2920 57),(R (R Z4437 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,Z7114,Z2032,Z2032⟩,(R u57 Z3013 57)⟩,⟨⟨Z248,(R (R Z5089 u32 32) u96 96),Z248,Z248⟩,⟨(R u57 Z1248 57),Z5724,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z7366,Z2318,Z2318⟩,Z3413⟩,⟨⟨(R u4 Z548 4),Z5318,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1510,Z6385,Z1510,Z1510⟩,⟨Z2493,Z7647,Z2493,Z2493⟩,Z3672⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5486,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1828 4),Z6844,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2745 117),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1079,(R (R Z5630 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2147,Z7148,Z2147,Z2147⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z330,(R (R Z5195 u32 32) u96 96),Z330,Z330⟩,⟨(R Z1335 u89 89),(R Z5761 u106 106),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2355,Z7440,Z2355,Z2355⟩,Z3469⟩,⟨⟨(R u68 Z587 68),(R (R Z5350 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1568,(R Z6725 u104 104),Z1568,Z1568⟩,⟨(R u122 Z2606 122),Z7683,(R u122 Z2606 122),(R u122 Z2606 122)⟩,Z3721⟩,⟨⟨Z864,(R (R Z5518 u32 32) u96 96),Z864,Z864⟩,⟨(R u53 Z1885 53),Z6933,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2787 117),(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4845 u78 78) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R (R Z5646 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2224,Z7236,Z2224,Z2224⟩,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1398,Z5795,Z1398,Z1398⟩,⟨Z2382,(R Z7480 u111 111),Z2382,Z2382⟩,Z3539⟩,⟨⟨Z654,Z5391,Z654,Z654⟩,⟨Z1712,Z6768,Z1712,Z1712⟩,⟨Z2672,(R Z7735 u104 104),Z2672,Z2672⟩,Z3763⟩,⟨⟨Z941,(R Z5568 u120 120),Z941,Z941⟩,⟨Z1937,Z7014,Z1937,Z1937⟩,(R u117 Z2845 117),Z4294⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4876 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1177,Z5684,Z1177,Z1177⟩,⟨Z2273,Z7322,Z2273,Z2273⟩,Z3341⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5276 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1469,Z5837,Z1469,Z1469⟩,⟨(R Z2425 u15 15),(R Z7572 u104 104),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3594⟩,⟨⟨Z670,(R (R (R Z5433 u32 32) u96 96) u106 106),Z670,Z670⟩,⟨Z1788,Z6819,Z1788,Z1788⟩,⟨(R Z2717 u120 120),(R Z7766 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3806⟩,⟨⟨(R u4 Z976 4),(R (R Z5597 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1982,Z7071,Z1982,Z1982⟩,(R u57 Z2928 57),(R (R Z4450 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2040,Z7119,Z2040,Z2040⟩,Z3062⟩,⟨⟨Z270,(R (R (R Z5117 u32 32) u96 96) u106 106),Z270,Z270⟩,⟨Z1299,(R Z5734 u120 120),Z1299,Z1299⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z7392 u111 111),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3420⟩,⟨⟨(R u4 Z557 4),(R Z5336 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1520,(R Z6471 u104 104),Z1520,Z1520⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z7654 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3683⟩,⟨⟨Z758,(R Z5504 u120 120),Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z6870 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2755 53),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1095,Z1095⟩,⟨(R Z2157 u58 58),(R Z7159 u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u122 Z3201 122)⟩,⟨⟨(R u4 Z340 4),Z5203,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1349,(R Z5766 u106 106),Z1349,Z1349⟩,⟨Z2359,(R Z7447 u104 104),Z2359,Z2359⟩,Z3475⟩,⟨⟨Z595,Z5364,Z595,Z595⟩,⟨Z1592,Z6736,Z1592,Z1592⟩,⟨Z2634,Z7692,Z2634,Z2634⟩,Z3727⟩,⟨⟨Z887,(R Z5538 u120 120),Z887,Z887⟩,⟨(R u117 Z1900 117),(R Z6953 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2807 53),Z4190⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4849 u78 78) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,(R (R Z5650 u32 32) u96 96),Z1129,Z1129⟩,⟨(R (R (R Z2241 u105 105) u111 111) u123 123),Z7253,(R (R (R Z2241 u105 105) u111 111) u123 123),(R (R (R Z2241 u105 105) u111 111) u123 123)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z5241 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1420 u32 32),Z5810,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7501,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3563⟩,⟨⟨Z658,(R Z5399 u120 120),Z658,Z658⟩,⟨Z1735,Z6775,Z1735,Z1735⟩,⟨Z2679,Z7739,Z2679,Z2679⟩,Z3780⟩,⟨⟨Z952,Z5585,Z952,Z952⟩,⟨Z1948,Z7042,Z1948,Z1948⟩,(R Z2857 u120 120),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4885 u78 78) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,(R Z5698 u120 120),Z1182,Z1182⟩,⟨Z2278,Z7339,Z2278,Z2278⟩,Z3355⟩,⟨⟨(R Z514 u15 15),Z5290,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1473,Z5854,Z1473,Z1473⟩,⟨Z2459,(R Z7599 u104 104),Z2459,Z2459⟩,Z3613⟩,⟨⟨Z677,(R (R Z5438 u32 32) u96 96),Z677,Z677⟩,⟨Z1799,Z6825,Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z7801,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3830⟩,⟨⟨(R u4 Z986 4),(R (R Z5601 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1992,Z7078,Z1992,Z1992⟩,(R u122 (R u121 Z2976 121) 122),(R (R Z4458 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22892 ok22892)
