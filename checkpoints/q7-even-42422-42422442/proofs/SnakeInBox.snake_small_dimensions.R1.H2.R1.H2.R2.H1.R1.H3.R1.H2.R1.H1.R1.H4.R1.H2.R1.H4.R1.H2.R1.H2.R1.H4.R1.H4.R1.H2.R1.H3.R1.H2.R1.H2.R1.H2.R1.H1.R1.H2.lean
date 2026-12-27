import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s35668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846315707) (lf 114362363281476) (lf 57349)) (node (lf 88255274414894044026257412) (lf 13087637548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819341489) (lf 113260301500446) (lf 12819341489) (lf 12819341489)) (node (lf 1728715) (lf 1062972119552196658) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3522847) (lf 9002857875967457067046) (lf 110511187435657)) (node (lf 103915460059301) (lf 1144046259834699888) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 8855355984270085161004) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 8707709954294892953608) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3391829) (lf 8560226106682844512324) (lf 44531361898509)) (node (lf 16174686381) (lf 9372026932528314974224) (lf 16174686381) (lf 16174686381)) (node (lf 44535523156041) (lf 9371954898024021098554) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429734148749317144620) (lf 9002857861673805905932) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12282175639) (lf 900827137522073616) (lf 12282175639) (lf 12282175639)) (node (lf 16711606425) (lf 837768490630152220) (lf 16711606425) (lf 16711606425)) (node (lf 9003002017000365523092) (lf 1004396184519131144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 9002812830075578630164) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597587) (lf 8523817073) (lf 9002758795676143108132) (lf 1597587)) (node (lf 15503646887) (lf 13087703092) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 918833285130780712) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 1098994320306765886) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3211569) (lf 8707709972986590625834) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 1080943082922541072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 7822320306140008218676) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577798375) (lf 6272559594774731063308) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 3318163) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538661834789) (lf 1116976278524985368) (lf 33538661834789) (lf 33538661834789)) (node (lf 62128917192777) (lf 9150666034429723279432) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994217999302828) (lf 6493992582353198022670) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14563877001) (lf 927848735823216664) (lf 14563877001) (lf 14563877001)) (node (lf 138001394393259) (lf 1117002666804314140) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728711) (lf 950362884863918092) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 107763145932836) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 6936777502612443775012) (lf 10000375941)) (node (lf 10994736873683535806474) (lf 12483584058) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13490512007) (lf 954873077803057192) (lf 13490512007) (lf 13490512007)) (node (lf 123709958062288) (lf 90169080578056) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 95117487743109) (lf 3506491) (lf 8707709976285125509168) (lf 95117487743109)) (node (lf 16040419495) (lf 94567664025616) (lf 16040419495) (lf 16040419495)) (node (lf 121510062301325) (lf 131953475846196) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205353373736) (lf 130851279847436) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (node (lf 16443154611) (lf 7822257240352062128152) (lf 16443154611) (lf 16443154611)) (node (lf 132505178579145) (lf 116562057658446) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 97866467393556) (lf 16175194319) (lf 16175194319))) (node (node (lf 10478164980977407000588) (lf 116559171977244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685107381) (lf 16643981340) (lf 12685107381) (lf 12685107381)) (node (lf 8120967257) (lf 12751364158) (lf 8120967257) (lf 8120967257)) (node (lf 1117027414004367540) (lf 107763548586026) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 9003074047650059616292) (lf 11208351879)) (node (lf 33538124898317) (lf 13825761358) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147973) (lf 1117015860944044072) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 6936723444023752441864) (lf 1925283) (lf 1925283))) (node (node (lf 9961593089371192508422) (lf 3424585) (lf 8560172059089269456956) (lf 9961593089371192508422)) (node (lf 62125695672361) (lf 9371846788543219826704) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523106831) (lf 123157516910646) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315742763) (lf 8707628891700623392780) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (node (lf 65425170161703) (lf 131951596797976) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745107) (lf 139652204838996) (lf 1745107) (lf 1745107)) (node (lf 7584194665) (lf 8707601874500905631764) (lf 7584194665) (lf 7584194665))) (node (node (lf 303139) (lf 1008913529518686238) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 98966650126366) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 1062972118612672548) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 127555295051826) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1138821) (lf 8523833407) (lf 127557308317776) (lf 1138821)) (node (lf 125906229436549) (lf 900827139937992756) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 9150593953745941037086) (lf 565315) (lf 565315)) (node (lf 1663131) (lf 950373883201585212) (lf 1663131) (lf 1663131))) (node (node (lf 900803497552822404) (lf 3309861) (lf 6936768498711723900970) (lf 900803497552822404)) (node (lf 130304812884139) (lf 16644595832) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214411) (lf 123156845821996) (lf 13893214411) (lf 13893214411)) (node (lf 16443613413) (lf 9002866866674037407752) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 3539285) (lf 9003074085033454960744) (lf 26939175837705)) (node (lf 32439284441139) (lf 837753097467166744) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412361) (lf 136351925076026) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 8560172032700990390284) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6715326495144419672198) (lf 1080971122617221136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2039961) (lf 12080021532) (lf 2039961) (lf 2039961)) (node (lf 729111) (lf 1004407179635572744) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 8781496937186935144468) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2483101701) (lf 211114689232992) (lf 7674611236765148987428) (lf 2483101701)) (node (lf 22542605918217) (lf 1008906383028650038) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 1116991671687872552) (lf 125908377247941) (lf 125908377247941)) (node (lf 1040479) (lf 6124949611188743929864) (lf 1040479) (lf 1040479))) (node (node (lf 13624500363) (lf 3227955) (lf 8707908131370195288106) (lf 13624500363)) (node (lf 8707709976289488437388) (lf 9150296708473952649232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827885064449117683724) (lf 8265060178308352278580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 8707529812508821061644) (lf 16040911015) (lf 16040911015))) (node (node (lf 792713258540826760) (lf 3473761) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412517) (lf 94568200896536) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901283135817486237712) (lf 139651399532616) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503584177088541573222) (lf 6936777490517815869454) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3959660571) (lf 10939990040) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1008918473160097820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023647) (lf 950362885400789012) (lf 2023647) (lf 2023647)) (node (lf 66528305913909) (lf 130852890460196) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 7010609514903689986084) (lf 13221666949)) (node (lf 15772000427) (lf 954873085252239432) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 13422362664) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 103363220307976) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 774698310208405636) (lf 3326269) (lf 9002866888664269963312) (lf 774698310208405636)) (node (lf 12819161231) (lf 8264961079325340647440) (lf 12819161231) (lf 12819161231)) (node (lf 130305886822541) (lf 139650057355316) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 6567779557548658819084) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944596496403) (lf 3244399) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685058197) (lf 9150485864056349065240) (lf 12685058197) (lf 12685058197)) (node (lf 132505178579089) (lf 131955220676686) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718439) (lf 114359142055956) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038557708) (lf 136350381572124) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564735) (lf 1008893184392364062) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 15571083368) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 134151828045866) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 7010555472807673069606) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 14228414548) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 1144046255204073512) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 7674611221371986198536) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956871) (lf 3375437) (lf 8560226102284798001212) (lf 9731956871)) (node (lf 1369155862660481064) (lf 9150503874056812068880) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 100948774286038799349235726) (lf 139650191573046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 7010555458514021908492) (lf 16846266603) (lf 16846266603))) (node (node (lf 954846693886673028) (lf 3383707) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292339) (lf 819741997224149020) (lf 12819292339) (lf 12819292339)) (node (lf 1744981) (lf 9372063005305799114848) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 8560036929110215540756) (lf 7584194609) (lf 7584194609))) (node (node (lf 1351843) (lf 13087522846) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 1007699) (lf 1004406082137194534) (lf 1007699) (lf 1007699)) (node (lf 136905775554793) (lf 107764756545596) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1138823) (lf 140204578889967) (lf 134155988795496) (lf 1138823)) (node (lf 1026919682161262724) (lf 954870335466537012) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 9372026940224896368670) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 1062952873400885308) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3227943) (lf 8560081977201117233194) (lf 1006739467)) (node (lf 130304007577765) (lf 7526956208386795044880) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 139649520484396) (lf 13893197963) (lf 13893197963)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389073414974177288) (lf 3473751) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213615283) (lf 7822131139562495524888) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412305) (lf 8855355999663247949896) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823917) (lf 8781713105571002810380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261056275853262868) (lf 107212584484888) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638710399019) (lf 12214255644) (lf 34638710399019) (lf 34638710399019)) (node (lf 581655) (lf 1004417075240370184) (lf 581655) (lf 581655)) (node (lf 8255348851) (lf 9002893894868871446548) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 6567833613938326896676) (lf 4630618117)) (node (lf 57727112241161) (lf 13087719478) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 900822184887795752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2089183) (lf 8559919828922833928200) (lf 2089183) (lf 2089183))) (node (node (lf 24740957921293) (lf 3522869) (lf 7674647272159237783600) (lf 24740957921293)) (node (lf 16040468651) (lf 954842291477217296) (lf 16040468651) (lf 16040468651)) (node (lf 130306155323595) (lf 8855392017465150701620) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841))) (node (node (lf 936845489248239752) (lf 3162467) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325524299797) (lf 9371756720948718764056) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858316945) (lf 9150539935839179931724) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735787) (lf 8707709957593427836942) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550660251) (lf 13086556188) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 1080977167783411740) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 14966636582) (lf 2023575) (lf 2023575)) (node (lf 136905641320661) (lf 103365233573926) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1006706695) (lf 3375377) (lf 8707709969688055742500) (lf 1006706695)) (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 13690830888) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163))) (node (node (lf 918828891447050372) (lf 3178821) (lf 9003056039848619868208) (lf 918828891447050372)) (node (lf 855780697633505422) (lf 8264979093723850162192) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707800064226900869260) (lf 8265060179407863906358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 9002749775282748817420) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46731190509573) (lf 3178869) (lf 46731190509573) (lf 46731190509573)) (node (lf 16443154581) (lf 112160387203096) (lf 16443154581) (lf 16443154581)) (node (lf 132506252353681) (lf 9150593983432754987092) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946281) (lf 134150351650836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 810737553727979550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216672799) (lf 7527046288075924013086) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368537) (lf 1004396186398179364) (lf 14564368537) (lf 14564368537)) (node (lf 16712130803) (lf 127555160834096) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 40134926016521) (lf 3473693) (lf 6936777503711955402790) (lf 40134926016521)) (node (lf 59926672416781) (lf 1080987068958376032) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 7527082324569524437036) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258181) (lf 7674638242969750470664) (lf 7047258181) (lf 7047258181))) (node (node (lf 13892722831) (lf 3539277) (lf 8781695117560772362300) (lf 13892722831)) (node (lf 11216124826914660876304) (lf 113259361976336) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131405532717199) (lf 112162668904506) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 9002803818478277361676) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3244417) (lf 1237015) (lf 1237015)) (node (lf 12819292327) (lf 10603446300) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632852) (lf 139654083887216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7583965233) (lf 8707628896098669903892) (lf 7583965233) (lf 7583965233))) (node (node (lf 1351717) (lf 123156241842216) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 102265185058846) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 1004399485335765034) (lf 1827037) (lf 1827037)) (node (lf 16712114393) (lf 130854501072956) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 1204363) (lf 1148555360443547838) (lf 6494001601647080685604) (lf 1204363)) (node (lf 10847144904496058220550) (lf 1116991674574110772) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 918828887084204072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820701) (lf 1098994320172548156) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033517067) (lf 3195179) (lf 7010609518202224869418) (lf 5033517067)) (node (lf 130304812884133) (lf 79167521783824) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 8855274923874838855732) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 78074720927756) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724190736521) (lf 3391835) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 9371657641756916432920) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 116561655005256) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080994218402152620) (lf 103363622961166) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84122774184073) (lf 878301993096364056) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 1116994970222805020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827033) (lf 14966423564) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 96768029491236) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9463472261) (lf 3260675) (lf 7674638258362913259556) (lf 9463472261)) (node (lf 57727649128457) (lf 954870335869190202) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 1080966172666970152) (lf 5302198343) (lf 5302198343)) (node (lf 1013431976714764496) (lf 81372987424776) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017446539126980612) (lf 3506487) (lf 7010609521500759752752) (lf 81000834017446539126980612)) (node (lf 12819243151) (lf 9664004112) (lf 12819243151) (lf 12819243151)) (node (lf 130305886871693) (lf 9150593965840568942644) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500509225) (lf 107761535320076) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3422724115) (lf 3342697) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950764670996) (lf 9371765728147973521432) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132506252353743) (lf 131955086458956) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 90169885884436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 15944730714125) (lf 107214597963804) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538661785629) (lf 1117015860944044060) (lf 33538661785629) (lf 33538661785629)) (node (lf 5973385289) (lf 14966718512) (lf 5973385289) (lf 5973385289)) (node (lf 136905641074869) (lf 96768432144426) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 9002866882067200196644) (lf 9597689991)) (node (lf 59926672416811) (lf 1080976073842098252) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 1008922871206674472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 6936714436824497684488) (lf 1892547) (lf 1892547))) (node (node (lf 43431850270727) (lf 3293509) (lf 9002857882564526833714) (lf 43431850270727)) (node (lf 1071961176731336846) (lf 7822320286348798918672) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1695823) (lf 116560447045686) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465800) (lf 6494019602851450667020) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 116558433779736) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609906966672) (lf 131955623329876) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211049) (lf 6567779561946705330196) (lf 7584211049) (lf 7584211049))) (node (node (lf 999903581552459926) (lf 900827138461597726) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564859) (lf 7527082316872943042590) (lf 1564859) (lf 1564859)) (node (lf 16711885001) (lf 1004406082002976804) (lf 16711885001) (lf 16711885001)) (node (lf 17114783987) (lf 103366038880306) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 110510650499207) (lf 3408159) (lf 7674692302657953431590) (lf 110510650499207)) (node (lf 59927477723149) (lf 15033720928) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560226109437932765320) (lf 8855337969871575646252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693605) (lf 8707664918298619166728) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 9002893917958615629886) (lf 7600770206283894702214)) (node (lf 1450129) (lf 123154966773776) (lf 1450129) (lf 1450129)) (node (lf 8781650092566125297806) (lf 116560715481146) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 7674692288364302270476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 107212047712272) (lf 3691241495) (lf 3691241495)) (node (lf 1499317) (lf 131948911853596) (lf 1499317) (lf 1499317)) (node (lf 9003002018649834406084) (lf 14966390792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 8707655917696434176020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 55528894341157) (lf 136350381572136) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 109961766567966) (lf 17114325175) (lf 17114325175)) (node (lf 1810587) (lf 1044957720908464176) (lf 1810587) (lf 1810587)) (node (lf 8523833403) (lf 127556100358206) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 90119) (lf 16846250171) (lf 129755526299716) (lf 90119)) (node (lf 99517413499013) (lf 819754099167117364) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564849) (lf 8265096195010743402526) (lf 1564849) (lf 1564849)) (node (lf 2056403) (lf 1099000916571226162) (lf 2056403) (lf 2056403))) (node (node (lf 684626317392527492) (lf 3178789) (lf 9002866883166711824422) (lf 684626317392527492)) (node (lf 95119232770189) (lf 16643981347) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 112161729380396) (lf 5302231115) (lf 5302231115)) (node (lf 16443580645) (lf 8781496930589865377800) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3424597) (lf 8707800059272789360708) (lf 26939175854089)) (node (lf 132503030833297) (lf 136349106503696) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 9150666026733141884986) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 8707718963693170966540) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546515) (lf 918841536031588368) (lf 10671546515) (lf 10671546515)) (node (lf 1482905) (lf 918833285130780700) (lf 1482905) (lf 1482905)) (node (lf 729171) (lf 1004399483054063624) (lf 729171) (lf 729171)) (node (lf 132506789224625) (lf 7231970434992514236436) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 7158066364012550996100) (lf 8523817057) (lf 6494019616045590200356) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 1144013272338382900) (lf 15503515783) (lf 15503515783)) (node (lf 112713432342661) (lf 954862082686615592) (lf 112713432342661) (lf 112713432342661)) (node (lf 123160135106764) (lf 1099000917376532542) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 11476787339) (lf 3244337) (lf 9002857878166480322602) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1116971880478375952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 8855337974269622157364) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 6493920523659648335884) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3375457) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834773) (lf 10200875032) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750363153) (lf 131954818023496) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 6936714440123032567822) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 954870333587488792) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001260109995) (lf 13422362652) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023635) (lf 1004406080392364044) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 114360215797796) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 8560090981101837107236) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 13087752250) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503843527) (lf 1008916274136809512) (lf 15503843527) (lf 15503843527)) (node (lf 843877) (lf 93467615510536) (lf 843877) (lf 843877))) (node (node (lf 112709673787525) (lf 3522875) (lf 8781496952580097933360) (lf 112709673787525)) (node (lf 12819193999) (lf 8264952072126085890064) (lf 12819193999) (lf 12819193999)) (node (lf 130306155323533) (lf 9372026952319524274228) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 134149814779916) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3342701) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 8855274908481676066840) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 9150593980134220103758) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485263) (lf 103364025614356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10478164998020038606868) (lf 116561319460892) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685107373) (lf 1144050653250650140) (lf 12685107373) (lf 12685107373)) (node (lf 6510288921) (lf 14161526846) (lf 6510288921) (lf 6510288921)) (node (lf 9150688575524852891828) (lf 114360618450986) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 6494019617145101828134) (lf 13355835527)) (node (lf 59927477723179) (lf 13826023502) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035271) (lf 15033172008) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 7674593206973476683784) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 3457353) (lf 8707746011679214305340) (lf 87420906365067)) (node (lf 62125695672337) (lf 7600977371862391160848) (lf 62125695672337) (lf 62125695672337)) (node (lf 61028331806735) (lf 9371954895824997842998) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 9002776796880513089548) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503578646) (lf 9372026936926361485336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 9150666047623862812768) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 9002749779680795328532) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 319523) (lf 1080971123556745246) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9371756724247253647390) (lf 17114325175) (lf 17114325175)) (node (lf 1007709) (lf 1004396186532397094) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 129754318340146) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204357) (lf 8523800639) (lf 129756331606096) (lf 1204357)) (node (lf 810742502000967812) (lf 918833290969448500) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 123155906297886) (lf 1614019) (lf 1614019)) (node (lf 2056347) (lf 1004417078730031164) (lf 2056347) (lf 2056347))) (node (node (lf 900803498022609030) (lf 3326245) (lf 7010555475006696325162) (lf 900803498022609030)) (node (lf 130303739125901) (lf 17046986878) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 9150666019036560490540) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 7674728314962298044424) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 3359063) (lf 9003083092232709718120) (lf 44531361882121)) (node (lf 32439150206995) (lf 954846689523630104) (lf 32439150206995) (lf 32439150206995)) (node (lf 62127843434569) (lf 9372062984415078187066) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 8707745985290935238668) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 10939924496) (lf 1253401) (lf 1253401)) (node (lf 136351657132184) (lf 1144013269854748700) (lf 136351657132184) (lf 136351657132184)) (node (lf 680007) (lf 936823494854443016) (lf 680007) (lf 680007)) (node (lf 1085498367919390896) (lf 9002857866071852417044) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4630585349) (lf 211114689167456) (lf 8560054952304818077732) (lf 4630585349)) (node (lf 57727112241189) (lf 1008913531129298998) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 12080021544) (lf 117111747289221) (lf 117111747289221)) (node (lf 778271) (lf 6493884492663606050824) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 9003074050948594499626) (lf 7453250302387237781643)) (node (lf 11879669927) (lf 86871082516496) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114947084) (lf 112162266251316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 90169349013516) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638247921714299016) (lf 3490145) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412501) (lf 6862999526919656341528) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858317001) (lf 8855365009061525962828) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 7231970431693979353102) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3959676955) (lf 13087473688) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150619963546) (lf 1080976068271767580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826967) (lf 1004406080929234964) (lf 1826967) (lf 1826967)) (node (lf 112434528969722038816768052) (lf 134151425392676) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 7231970443788607258660) (lf 13221798021)) (node (lf 12550758539) (lf 1008916280780783688) (lf 12550758539) (lf 12550758539)) (node (lf 44535120453701) (lf 1144024264971190312) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 104462731952136) (lf 1892581) (lf 1892581))) (node (node (lf 918813498284261508) (lf 3277119) (lf 8707746005082144538672) (lf 918813498284261508)) (node (lf 16040583335) (lf 100065222246416) (lf 16040583335) (lf 16040583335)) (node (lf 130306960629901) (lf 8264979114614571089974) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 6936714439023520940044) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443220149) (lf 109961363914776) (lf 16443220149) (lf 16443220149)) (node (lf 132506252353737) (lf 136353267253326) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 127553281785876) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302559) (lf 1335324) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 1080950779504033822) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272277) (lf 15839518828) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 97868346441776) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1122313) (lf 3375389) (lf 7674638259462424887334) (lf 1122313)) (node (lf 59926672416805) (lf 14227767363) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906181) (lf 16643981352) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 8560054936911655288840) (lf 1876069) (lf 1876069))) (node (node (lf 113809185431687) (lf 3391821) (lf 8707800054874742849596) (lf 113809185431687)) (node (lf 11216124826914660876304) (lf 112159850332176) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100949364644900102929465358) (lf 8855337977568157040698) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 7231916387398939181068) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087250813074) (lf 3408255) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282388647) (lf 918821190502694940) (lf 12282388647) (lf 12282388647)) (node (lf 64327135043605) (lf 139653010145376) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 8707610881700160389140) (lf 7584161873) (lf 7584161873))) (node (node (lf 1368227) (lf 1144021518340046878) (lf 1368227) (lf 1368227)) (node (lf 12819325111) (lf 7822257243650597011486) (lf 12819325111) (lf 12819325111)) (node (lf 614427) (lf 1004407181648838694) (lf 614427) (lf 614427)) (node (lf 16712130805) (lf 114361826410556) (lf 16712130805) (lf 16712130805))))) (node (node (node (node (lf 1204359) (lf 140204578889919) (lf 130857722298476) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 136350046027806) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 1062952873400983612) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885787659) (lf 3260711) (lf 8707655929791062081578) (lf 2885787659)) (node (lf 103915728511117) (lf 7822104113566684741648) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634004080183119200394) (lf 7822239241346715402292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369543845) (lf 8781587002582412951560) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750796) (lf 3490135) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213631667) (lf 8855148807692109463576) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434513) (lf 112163608428616) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057627309) (lf 9003074034455920082956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573011789929414664) (lf 878288798956634136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 1144014369366392860) (lf 33539064487979) (lf 33539064487979)) (node (lf 974871) (lf 1044951121154342920) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 8707908119275567382548) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 6936768495413189017636) (lf 2483200005)) (node (lf 26940786647049) (lf 1144021519950659638) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 918836583665713192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826975) (lf 78074452492296) (lf 1826975) (lf 1826975))) (node (node (lf 42333143965709) (lf 3359031) (lf 8560090987698906873904) (lf 42333143965709)) (node (lf 12819243175) (lf 1008885487810969616) (lf 12819243175) (lf 12819243175)) (node (lf 114912724082829) (lf 116560312827956) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 97865930522636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 8264961083723387158552) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573321) (lf 116561923440716) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 8781496933888400261134) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12550627475) (lf 98966985670684) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 13825064988) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002143725928598) (lf 14161362986) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320629) (lf 104464745218086) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 8781496945983028166692) (lf 2617319431)) (node (lf 26941055131685) (lf 1144024269602144328) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 1008919572671741992) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 134149546344456) (lf 1876131) (lf 1876131))) (node (node (lf 918828891648401540) (lf 3195205) (lf 8781713125362212110384) (lf 918828891648401540)) (node (lf 1071961176731369638) (lf 102264245534736) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707854109071898132620) (lf 112162400469046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621465828) (lf 6494001588452941152268) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 46732801187861) (lf 3228021) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 7822347312344609701912) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906966728) (lf 123159530176596) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584211053) (lf 6125057704176870785044) (lf 7584211053) (lf 7584211053))) (node (node (lf 10551960982613777367054) (lf 878300893987373086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1432213954964701238) (lf 9150359766565317345310) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15101272265) (lf 950356289404665892) (lf 15101272265) (lf 15101272265)) (node (lf 17114800375) (lf 129754184122416) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 40134926082057) (lf 3490077) (lf 8560090982201348735014) (lf 40134926082057)) (node (lf 33538124849165) (lf 1117015860944044067) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906121) (lf 98967589650476) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258149) (lf 8560081958509419560968) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 3359055) (lf 9003056046445689634876) (lf 10671480971)) (node (lf 1450157) (lf 116557896908816) (lf 1450157) (lf 1450157)) (node (lf 131405532684431) (lf 8265069188806141919290) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 8707664920497642422284) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 3277185) (lf 2080579607) (lf 2080579607)) (node (lf 12282290327) (lf 100059182333980) (lf 12282290327) (lf 12282290327)) (node (lf 134704738771093) (lf 139654620758136) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 9002776801278559600660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29140078370853) (lf 123158389325864) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 9371783745845017919518) (lf 17114325179) (lf 17114325179)) (node (lf 1810643) (lf 1004406082405629994) (lf 1810643) (lf 1810643)) (node (lf 16712016089) (lf 134153036005436) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1335435) (lf 1148555359906676926) (lf 6567788577942053109796) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1116999922052169780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1116987273641295912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241755165) (lf 1099000917242314812) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3244331) (lf 7231970447087142141994) (lf 9597722763)) (node (lf 130303739076749) (lf 837748699420655632) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 102266661453876) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 6936615359831718608908) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059469) (lf 3440987) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061900174174208146) (lf 837753097467265048) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192781) (lf 8855446071655795523656) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 104463134605326) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893333) (lf 878304192119652376) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 12482723868) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777863) (lf 1004392886252634124) (lf 1777863) (lf 1777863)) (node (lf 16846348531) (lf 97867541135396) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8560081973902582349860) (lf 10000343173)) (node (lf 1400875) (lf 1008908582051905594) (lf 1400875) (lf 1400875)) (node (lf 6912860231) (lf 1116994970222805032) (lf 6912860231) (lf 6912860231)) (node (lf 1013431976714764496) (lf 6936642379230459625480) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017453136196747268) (lf 3522871) (lf 7231970450385677025328) (lf 81000834017453136196747268)) (node (lf 16040468623) (lf 1143993478645350416) (lf 16040468623) (lf 16040468623)) (node (lf 130306155323589) (lf 123157382692916) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487820840) (lf 114358605185036) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (node (lf 12685058227) (lf 7379535382582227583000) (lf 12685058227) (lf 12685058227)) (node (lf 123709085573265) (lf 136353133035596) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 91269397528596) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537050976269) (lf 107214866432028) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658617006051033448476) (lf 15033171996) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 8120901717) (lf 14966734898) (lf 8120901717) (lf 8120901717)) (node (lf 134705544077493) (lf 97867943788586) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 8707908128071660404772) (lf 10134560903)) (node (lf 33538124898341) (lf 13691543628) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135164195684672269221896) (lf 1117009263874179112) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 8560027915313891016712) (lf 1892515) (lf 1892515))) (node (node (lf 43432789811215) (lf 3342661) (lf 8707718984583891894322) (lf 43432789811215)) (node (lf 1071961176328683662) (lf 8855337954478412857360) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523139655) (lf 9371900852629469298742) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621449416) (lf 6936741460621285212172) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 83418980840616371656237060) (lf 3408249) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 9371900836136794882072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609906933904) (lf 9372026969911710318676) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 6936714443421567451156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 999903581552459918) (lf 918841536971112478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325087) (lf 7822230222052832739358) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 1004407181514620964) (lf 14564270233) (lf 14564270233)) (node (lf 16577880247) (lf 104465550524466) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 110511187370119) (lf 3440927) (lf 8560136018197622521894) (lf 110511187370119)) (node (lf 97318390292645) (lf 15033983072) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 9150485875051465343020) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564549) (lf 7231970428395444469768) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3539279) (lf 9003056047545201262654) (lf 1187857)) (node (lf 1974449) (lf 9371954874934276915216) (lf 1974449) (lf 1974449)) (node (lf 8781650092566125265038) (lf 8855446063959214129210) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 8560136003903971360780) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 878300893047848976) (lf 10268893331) (lf 10268893331)) (node (lf 12282405017) (lf 136347495235612) (lf 12282405017) (lf 12282405017)) (node (lf 8117540287063797563540) (lf 950349690455752712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507191877809) (lf 9002803822876323872788) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88255274414894044227608610) (lf 1335336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140200551833759) (lf 8265060166213724373022) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827019) (lf 1062972119417978928) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 129755123646526) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052310303654074) (lf 130855037943876) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 878301994975412276) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548465) (lf 116558836432926) (lf 1548465) (lf 1548465)) (node (lf 1728667) (lf 950367286131720252) (lf 1728667) (lf 1728667))) (node (node (lf 7379382255801213173892) (lf 3195173) (lf 9003056034351061729318) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 16644333688) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 113261241024556) (lf 7181295691) (lf 7181295691)) (node (lf 15638241477) (lf 9002857859474782650376) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3473749) (lf 8707908145663846449220) (lf 44531361898505)) (node (lf 16174686353) (lf 9372062961325334003728) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434573) (lf 131953878499386) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429720636300764741676) (lf 9002866868873060663308) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546503) (lf 954870333050617872) (lf 10671546503) (lf 10671546503)) (node (lf 2039989) (lf 1008905279020367900) (lf 2039989) (lf 2039989)) (node (lf 729159) (lf 1004400582565707784) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 8560136008302017871892) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1089541) (lf 8523751521) (lf 6567806592340562624548) (lf 1089541)) (node (lf 1035927981061849222) (lf 1144021519816441908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 1008905279020367912) (lf 125908377215173) (lf 125908377215173)) (node (lf 794719) (lf 1044957723055947856) (lf 794719) (lf 794719))) (node (node (lf 13624270987) (lf 3326257) (lf 8707718980185845383210) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 9663905808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 9150485879449511854132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 6936642381429482881036) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559501) (lf 3408225) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325524299827) (lf 1143997876691861528) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843385361) (lf 136352864600136) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574799) (lf 6936723447322287325198) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 927853678659469340) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728663) (lf 1004406080526581774) (lf 1728663) (lf 1728663)) (node (lf 66528306159701) (lf 127554355527716) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 8707664933691781955620) (lf 13221601413)) (node (lf 12550774955) (lf 918844288233209928) (lf 12550774955) (lf 12550774955)) (node (lf 13893165191) (lf 1080973869248479272) (lf 13893165191) (lf 13893165191)) (node (lf 876647) (lf 96766150443016) (lf 876647) (lf 876647))) (node (node (lf 112711552868493) (lf 3178813) (lf 9002857881465015205936) (lf 112711552868493)) (node (lf 16040583339) (lf 98965710602256) (lf 16040583339) (lf 16040583339)) (node (lf 130306960629957) (lf 136351522422836) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 6272631652368769122316) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 102264782405656) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 123159127523406) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 104463537258516) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164998020038606860) (lf 123158389325852) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 17046683676) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 14966882372) (lf 8120901705) (lf 8120901705)) (node (lf 1103514964915290292) (lf 127554758180906) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 6936741474914936373286) (lf 11208417415)) (node (lf 59926403964941) (lf 1080980471888609364) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 1117024657037197352) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 8560036922513145774088) (lf 1990819) (lf 1990819))) (node (node (lf 9731956875) (lf 3539273) (lf 8781532987974186729532) (lf 9731956875)) (node (lf 62125695639569) (lf 8265060158517142978576) (lf 62125695639569) (lf 62125695639569)) (node (lf 61028197556295) (lf 131953610063926) (lf 61028197556295) (lf 61028197556295)) (node (lf 7181262891) (lf 6567833600744187363340) (lf 7181262891) (lf 7181262891))) (node (node (lf 117110136283269) (lf 3416479) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 136349643374616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1990867) (lf 131956428636256) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 6567788569145960087572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 352291) (lf 1116982328389730334) (lf 352291) (lf 352291)) (node (lf 1564831) (lf 9150404802561591132190) (lf 1564831) (lf 1564831)) (node (lf 761883) (lf 1004399485067329574) (lf 761883) (lf 761883)) (node (lf 8121131113) (lf 134152364916786) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1335429) (lf 8523735103) (lf 130855843250256) (lf 1335429)) (node (lf 1026919682631049378) (lf 918841538447507508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 9150666011339979096094) (lf 1630403) (lf 1630403)) (node (lf 9224371956932425629850) (lf 1044951124644003900) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900803498022609028) (lf 3162407) (lf 7231916403891613597738) (lf 900803498022609028)) (node (lf 103915728511141) (lf 17047249022) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 131952938975276) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 8560172030501967134728) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398541) (lf 3408215) (lf 9003083094431732973676) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 1116976278524887064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523123217) (lf 139650460008506) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307900154029) (lf 9002893890470824935436) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1261021641035644936) (lf 13087408144) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1531963) (lf 837769590141796380) (lf 1531963) (lf 1531963)) (node (lf 679959) (lf 950373879711924232) (lf 679959) (lf 679959)) (node (lf 1085498367650955440) (lf 7674728321559367811092) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1409392645) (lf 211114286514272) (lf 8707628904894762926116) (lf 1409392645)) (node (lf 26940786663433) (lf 1116992774085738550) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 1008906378532012072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 6936606350433440595976) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3424565) (lf 6936777509209513541680) (lf 1155085)) (node (lf 12819243179) (lf 837748699420753936) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939107644646129676) (lf 8265069185507607035956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 91268860657676) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845489248256140) (lf 3514795) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538661720085) (lf 8855247886883911794712) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573325) (lf 113263388508236) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541573198) (lf 7674692289463813898254) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10671579283) (lf 1144021517937393688) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 1117004865827602460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023623) (lf 14161313828) (lf 2023623) (lf 2023623)) (node (lf 13724904574675183108148) (lf 93469628776486) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 7674692301558441803812) (lf 7231862348606289805445)) (node (lf 15772115115) (lf 1080973874818842696) (lf 15772115115) (lf 15772115115)) (node (lf 40136939708425) (lf 1008918473160097832) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 107761266884616) (lf 1925349) (lf 1925349))) (node (node (lf 7527046280383705464964) (lf 3350935) (lf 8707908134668730171440) (lf 7527046280383705464964)) (node (lf 16040386703) (lf 7379535378184181071888) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132676) (lf 102266795671606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 8560027917512914272268) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46731190542357) (lf 3342703) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 9371846792941266337816) (lf 12148056213) (lf 12148056213)) (node (lf 123709085524113) (lf 9372062995410194464846) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762366017742) (lf 129752305074196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10551960965571011592206) (lf 1597468) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705591) (lf 1116979577059868702) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564368585) (lf 16376389748) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 103365904662576) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 22541666230281) (lf 3391773) (lf 8560081975002093977638) (lf 22541666230281)) (node (lf 33538393350157) (lf 14228676692) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595131529) (lf 1144050653250650152) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 6936768480020026228744) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671497359) (lf 3440973) (lf 8781587031169715273788) (lf 10671497359)) (node (lf 1369155862660481040) (lf 9371864802941729341456) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 100949364644900102929432590) (lf 109963645616186) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 8560081960708442816524) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087049461892) (lf 3441023) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388631) (lf 1080950779503951900) (lf 12282388631) (lf 12282388631)) (node (lf 102762974726248130400632900) (lf 136355548954736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 6494019607249497178132) (lf 7584161841) (lf 7584161841))) (node (node (lf 1400995) (lf 107214463729704) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 8855274911780210950174) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 1044957720237375526) (lf 1007643) (lf 1007643)) (node (lf 16712130793) (lf 127555966140476) (lf 16712130793) (lf 16712130793))))) (node (node (node (node (lf 1335431) (lf 140204578824383) (lf 134156257230956) (lf 1335431)) (node (lf 1368103) (lf 1008913530995081268) (lf 1368103) (lf 1368103)) (node (lf 42336097181701) (lf 9372062969021915398174) (lf 42336097181701) (lf 42336097181701)) (node (lf 6510321693) (lf 1062972120223285308) (lf 6510321693) (lf 6510321693))) (node (node (lf 5033271307) (lf 3326247) (lf 9002803834970951778346) (lf 5033271307)) (node (lf 130304007577741) (lf 9150269686876188377104) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 100067638165556) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 9002947931467330224136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605750792) (lf 3539287) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 6863008549520194945170) (lf 9150296712871999160344) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 8855365006862502707272) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 6936642382528994508814) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1261056275853262856) (lf 107212584583192) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638576115755) (lf 900822184887795740) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 1044957718224109576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 7010555471708161441828) (lf 4630683653)) (node (lf 57727649128485) (lf 900827140340645946) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 927843783054671912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 6936615357632695353352) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3408183) (lf 8707664940288851722288) (lf 42334217707533)) (node (lf 11879637135) (lf 1080943082922639376) (lf 11879637135) (lf 11879637135)) (node (lf 130305886871749) (lf 9371900851529957670964) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642281) (lf 103363488743436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1543675923) (lf 3211625) (lf 1543675923) (lf 1543675923)) (node (lf 11363464594523139899412) (lf 9150404799263056248856) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 132505178595529) (lf 9150593979034708475980) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 9002857862773317533710) (lf 16175194347) (lf 16175194347))) (node (node (lf 12550627467) (lf 107214463729692) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 1008922871206674460) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777753) (lf 14966669354) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 114360350015526) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2617368583) (lf 3440913) (lf 9002857874867945439268) (lf 2617368583)) (node (lf 33538393350187) (lf 927853686511222860) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259970569) (lf 1080977167783411752) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 6125057697579801018376) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3227973) (lf 9003074054247129382960) (lf 1171471)) (node (lf 1071953479747289230) (lf 7527172381168909221904) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854107422429315212) (lf 113261912113206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461640) (lf 6936723446222775697420) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980732527781374738436) (lf 3277173) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460773) (lf 113259898847256) (lf 134702859460773) (lf 134702859460773)) (node (lf 8265082710607389065360) (lf 9371954912317672259668) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946257) (lf 6272631656766815633428) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86441664369572064459407374) (lf 819744752982736926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1432213954964701214) (lf 94568603549726) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 16711950553) (lf 1004399484933111844) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 130853695766576) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 8707664934791293583398) (lf 79791760605864921497911300)) (node (lf 59927477723173) (lf 1117015863829921888) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 100067101294636) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852630117) (lf 8707655911099364409352) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480967) (lf 3408207) (lf 8781713131959281877052) (lf 10671480967)) (node (lf 11879686289) (lf 8855446040869469945872) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 113262180548666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 7010609501709550452748) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 878285499884830736) (lf 3691192343) (lf 3691192343)) (node (lf 16577388711) (lf 109955994943516) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206549) (lf 1004379691844468744) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107217) (lf 6567833605142233874452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139809902597) (lf 131952334995496) (lf 29139809902597) (lf 29139809902597)) (node (lf 140200551866527) (lf 8855337962174994251806) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 950362887279837232) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933528) (lf 107764890763326) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1597579) (lf 1148553160883421374) (lf 6936723459416915230756) (lf 1597579)) (node (lf 10847144912192639614982) (lf 12080021539) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 11543085096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305045) (lf 1044939574134595646) (lf 15101305045) (lf 15101305045))) (node (node (lf 10403029131) (lf 3309867) (lf 7674692304856976687146) (lf 10403029131)) (node (lf 130304812884109) (lf 918813493921284112) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 9371783757939645825076) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 81373255860236) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015049) (lf 3473755) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061901273685835922) (lf 900803493189976088) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395921) (lf 9150593976835685220424) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218401956012) (lf 127552879132686) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10268893321) (lf 900827138058944536) (lf 10268893321) (lf 10268893321)) (node (lf 103916399648939) (lf 918844280247222300) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023641) (lf 1004396184787566604) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 103365099356196) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 8707655926492527198244) (lf 11074084997)) (node (lf 10994520700901422022666) (lf 1008913531397734458) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893181639) (lf 12482723880) (lf 13893181639) (lf 13893181639)) (node (lf 123709958095064) (lf 7674512142180183867400) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95117487743115) (lf 3359035) (lf 7674692308155511570480) (lf 95117487743115)) (node (lf 12819194023) (lf 7379472327789397770256) (lf 12819194023) (lf 12819194023)) (node (lf 114912724033677) (lf 9371954894725486215220) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807456308923179341512744) (lf 127552744914956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403094675) (lf 3195245) (lf 10403094675) (lf 10403094675)) (node (lf 12148170917) (lf 7527109335172172431384) (lf 12148170917) (lf 12148170917)) (node (lf 132505178595473) (lf 9372062994310682837068) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735759) (lf 93468420816916) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 51131384569877) (lf 109964249595932) (lf 51131384569877) (lf 51131384569877)) (node (lf 1423171021246464044) (lf 1117024657037197340) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 5973385241) (lf 14161510460) (lf 5973385241) (lf 5973385241)) (node (lf 1117027414004498644) (lf 103365502009386) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 11208302727) (lf 3227925) (lf 9003056033251550101540) (lf 11208302727)) (node (lf 24741897609229) (lf 13691805772) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 14227767336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 8707601867903835865096) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794827) (lf 3375433) (lf 8707718990081450033212) (lf 43432789794827)) (node (lf 1450033) (lf 9150485859658302554128) (lf 1450033) (lf 1450033)) (node (lf 61028331806795) (lf 8855446061760190873654) (lf 61028331806795) (lf 61028331806795)) (node (lf 1925227) (lf 7010528436916257636364) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 3424633) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 123155503644696) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 136353669906516) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211025) (lf 7010501419716539875348) (lf 7584211025) (lf 7584211025))) (node (node (lf 999903581552427150) (lf 954870333990141982) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 8855247890182446678046) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 1044951123033391140) (lf 16711884953) (lf 16711884953)) (node (lf 17114783975) (lf 107764085456946) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 84122371432581) (lf 3473695) (lf 8707709970787567370278) (lf 84122371432581)) (node (lf 97318390292621) (lf 1144037463741677664) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769480) (lf 109962706092076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564517) (lf 7674692286165279014920) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3211601) (lf 9003074061943710777406) (lf 9346855575561)) (node (lf 16174686353) (lf 9150666003643397701648) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 9150593969139103825978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722466349) (lf 8707709956493916209164) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671562903) (lf 878301992559493136) (lf 10671562903) (lf 10671562903)) (node (lf 1499289) (lf 327708) (lf 1499289) (lf 1499289)) (node (lf 9003002018649834406036) (lf 1004392885984198664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 6936777493816350752788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88255274378863047984037892) (lf 1597480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9150503881753393463326) (lf 17114325151) (lf 17114325151)) (node (lf 2056415) (lf 855781791305809970) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 130854635290686) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 1106053) (lf 2089087) (lf 134153572876356) (lf 1106053)) (node (lf 125905692565637) (lf 878304193998700596) (lf 125905692565637) (lf 125905692565637)) (node (lf 12752224432) (lf 8855446048566051340318) (lf 12752224432) (lf 12752224432)) (node (lf 2056395) (lf 1004410481660166204) (lf 2056395) (lf 2056395))) (node (node (lf 900799099506311300) (lf 3227941) (lf 6567833617236861780010) (lf 900799099506311300)) (node (lf 103915460059277) (lf 16643981379) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291179273090748661770) (lf 116559775957036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241445) (lf 7674701293364533772296) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 3490133) (lf 8707908152260916215888) (lf 44533509398543)) (node (lf 1466419) (lf 139647641436176) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 9372026955618059157562) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148748914294828) (lf 7674728317161321299980) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 12282224791) (lf 1008913528579162128) (lf 12282224791) (lf 12282224791)) (node (lf 16711590041) (lf 1080962874132037660) (lf 16711590041) (lf 16711590041)) (node (lf 974937) (lf 1004406080123928584) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 8707709960891962720276) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 872488965) (lf 8121098337) (lf 6936741473815424745508) (lf 872488965)) (node (lf 26940786663461) (lf 918841538581725238) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 1080962874132037672) (lf 117111478853765) (lf 117111478853765)) (node (lf 778319) (lf 76974940848136) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3162419) (lf 8707746001783609655338) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 1143993478645252112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 109963242962996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 7231790286609372577804) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559497) (lf 3440993) (lf 114910844559497) (lf 114910844559497)) (node (lf 29140480991253) (lf 7527046284777389129752) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 9372062992111659581512) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324303) (lf 6936768483318561112078) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080612379) (lf 1080971123154092056) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029098) (lf 954875276826345500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827015) (lf 14966489108) (lf 1827015) (lf 1827015)) (node (lf 66528306045013) (lf 129753378816036) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 9002812838871671652388) (lf 11074183301)) (node (lf 11611234443) (lf 927851487487967304) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 1117002666804314152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 97865662087176) (lf 942187) (lf 942187))) (node (node (lf 112711552835717) (lf 3244349) (lf 8707718983484380266544) (lf 112711552835717)) (node (lf 16040419471) (lf 7527091316375616405520) (lf 16040419471) (lf 16040419471)) (node (lf 121509793800333) (lf 9372062981116543303732) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 6493992581253686394892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (node (lf 12685058213) (lf 7822320290746845429784) (lf 12685058213) (lf 12685058213)) (node (lf 123709085556881) (lf 9150666037728258162766) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452495) (lf 107762072190996) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 85837127663780156267462668) (lf 131954482479132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916332548268) (lf 900806791724859422) (lf 103916332548268) (lf 103916332548268)) (node (lf 5973286937) (lf 13959323728) (lf 5973286937) (lf 5973286937)) (node (lf 1117027413064843444) (lf 129753781469226) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 13356032135) (lf 3473689) (lf 6936768496512700645414) (lf 13356032135)) (node (lf 33538393350181) (lf 14227767331) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035269) (lf 16107044904) (lf 128107132035269) (lf 128107132035269)) (node (lf 1597603) (lf 6936741458422261956616) (lf 1597603) (lf 1597603))) (node (node (lf 87420906365063) (lf 3342667) (lf 9002893916859104002108) (lf 87420906365063)) (node (lf 1369121227708629008) (lf 8855355968876922372112) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 100949364644900102929465414) (lf 136351656640566) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 6936768482219049484300) (lf 16040960235) (lf 16040960235))) (node (node (lf 810731505810817156) (lf 3359103) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 139648178307096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728659) (lf 136354475212896) (lf 1728659) (lf 1728659)) (node (lf 7584194641) (lf 6936723450620822208532) (lf 7584194641) (lf 7584194641))) (node (node (lf 417827) (lf 10940039198) (lf 417827) (lf 417827)) (node (lf 2089151) (lf 100066161770526) (lf 2089151) (lf 2089151)) (node (lf 680011) (lf 1004400584578973734) (lf 680011) (lf 680011)) (node (lf 13872496543863466164312) (lf 104466221613116) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 134154378182736) (lf 1597573)) (node (lf 1026915284114751620) (lf 927840490224205876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 131951999451166) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 1044957721713770556) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3211559) (lf 7674638261661448142890) (lf 1138699)) (node (lf 97318390243469) (lf 6862873421732043227152) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772278987) (lf 136350985551916) (lf 15772278987) (lf 15772278987)) (node (lf 16443547845) (lf 8560226073697495678984) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 3424599) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319405306755432466) (lf 10200776728) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192783) (lf 7600977402648716738632) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 8707908114877520871436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573011789929414664) (lf 1144021517400522768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399027) (lf 1116992771199516700) (lf 34638710399027) (lf 34638710399027)) (node (lf 778311) (lf 936823495659749384) (lf 778311) (lf 778311)) (node (lf 1085497268139327664) (lf 8707745989688981749780) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 9002776810074652622884) (lf 2483134469)) (node (lf 57727649128487) (lf 12215148598) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 12214255656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827023) (lf 7674476113383164837896) (lf 1827023) (lf 1827023))) (node (node (lf 15944059559941) (lf 3506485) (lf 7231925414389403238448) (lf 15944059559941)) (node (lf 11879669903) (lf 918813493921382416) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114897932) (lf 113261777895476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 93467883945996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 936845489248256136) (lf 3539297) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325524299813) (lf 98966247473176) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595533) (lf 8265096220299510841420) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541540430) (lf 8560136005003482988558) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10671579275) (lf 107212987154460) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 13690830876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1630359) (lf 14966620196) (lf 1630359) (lf 1630359)) (node (lf 13724918087123332661300) (lf 97867675353126) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 1105927) (lf 3293455) (lf 8560136017098110894116) (lf 1105927)) (node (lf 8633913990596238000266) (lf 13423108168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 1080976068271767592) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 114358336749576) (lf 1990885) (lf 1990885))) (node (node (lf 918828891648401546) (lf 3547567) (lf 8781695110963702595632) (lf 918828891648401546)) (node (lf 16040583311) (lf 7527109330774125920272) (lf 16040583311) (lf 16040583311)) (node (lf 8117504253868195217548) (lf 109963377180726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803273) (lf 8707601870102859120652) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154597) (lf 8855355973274968883224) (lf 16443154597) (lf 16443154597)) (node (lf 132505178546321) (lf 139651802185806) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 130851816718356) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 139651063988252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 10603528222) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885013) (lf 1004393987374891044) (lf 16711885013) (lf 16711885013)) (node (lf 8523800631) (lf 104465416306736) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 40133852274697) (lf 3440925) (lf 8707655927592038826022) (lf 40133852274697)) (node (lf 59927477755949) (lf 1144030866671910996) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668971721) (lf 17046683688) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 7010555456314998652936) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124972175) (lf 3457357) (lf 8707908141265799938108) (lf 113810124972175)) (node (lf 1369155862660448272) (lf 8855364976076177129488) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 131405666967695) (lf 8265060181606887161914) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 8707655913298387664908) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087250813060) (lf 3506559) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577388723) (lf 1116979577059786780) (lf 16577388723) (lf 16577388723)) (node (lf 102762089264516544363790356) (lf 9372063014101892137072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 6936741465019331723284) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1466531) (lf 116561319460904) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 9150422816960100646942) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 1062972118746890278) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114409) (lf 129754989428796) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1597575) (lf 1148555360443678942) (lf 6272640672762163413028) (lf 1597575)) (node (lf 10847144912192706764834) (lf 1080971125033140276) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 46734143692805) (lf 139648580960286) (lf 46734143692805) (lf 46734143692805)) (node (lf 6241820749) (lf 1071979319478042684) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885804043) (lf 3162411) (lf 8707664936990316838954) (lf 2885804043)) (node (lf 103915460010125) (lf 83572547584016) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 8264979113515059462196) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605734408) (lf 3359067) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061901273753084066) (lf 86871619387416) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843418185) (lf 113263120072776) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 96766553096206) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1261056275853246472) (lf 878300893584719896) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 94905178124558541550665754) (lf 918836583665713180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777875) (lf 1062972116733624328) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 93469494558756) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 7231916400593078714404) (lf 4630814725)) (node (lf 57727112224777) (lf 918841538850160698) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 1008908577555300392) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 7674485120582419595272) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217805837) (lf 3424567) (lf 9002812845468741419056) (lf 42334217805837)) (node (lf 16040468647) (lf 1116971880478474256) (lf 16040468647) (lf 16040468647)) (node (lf 112713566560397) (lf 8855446060660679245876) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129453998121) (lf 104463000387596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1812111379) (lf 3228009) (lf 1812111379) (lf 1812111379)) (node (lf 11363716799950764785684) (lf 100065759117336) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858284177) (lf 123158993305676) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 8781587005880947834894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 837756402512576650) (lf 100066497314844) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064438813) (lf 14227767324) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288981) (lf 11811840048) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205941) (lf 134151559610406) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4764852231) (lf 3457297) (lf 8707718976887310499876) (lf 4764852231)) (node (lf 26941055131661) (lf 954875284275494988) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 13825065000) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 6493992579054663139336) (lf 1990887) (lf 1990887))) (node (node (lf 43431850270731) (lf 3260741) (lf 8707709977384637136946) (lf 43431850270731)) (node (lf 1071961176731369614) (lf 7600959357463881646096) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8707854109071898083468) (lf 8265096208204882935862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020816129425608) (lf 8560036924712169029644) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 83418980840614172431630340) (lf 3309941) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 8855392002071987912728) (lf 134702859460757) (lf 134702859460757)) (node (lf 8855378520966094717072) (lf 9150666041026793046100) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946225) (lf 6493992585651732906004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999886538786652302) (lf 878301993499017246) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325111) (lf 7379508364282998194206) (lf 12819325111) (lf 12819325111)) (node (lf 15101272217) (lf 950362886474530852) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 134152230699056) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 84122371432583) (lf 3359007) (lf 7231970444888118886438) (lf 84122371432583)) (node (lf 59926403915789) (lf 1117015860944044099) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 102266124582956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693637) (lf 7674647250169005228040) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892837519) (lf 3440975) (lf 9003074060844199149628) (lf 13892837519)) (node (lf 16174686381) (lf 9150593946049359642640) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 8265096210403906191418) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 7231970430594467725324) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080563207) (lf 107212047613968) (lf 2080563207) (lf 2080563207)) (node (lf 9076653868811560468630) (lf 123151745089564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 1004384089891045384) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 6936768486617095995412) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29140078338053) (lf 131954482479144) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 9150485867354883948574) (lf 12819292319) (lf 12819292319)) (node (lf 2056413) (lf 1004406082808283184) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 114361960628286) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 8560036937906308562980) (lf 1335443)) (node (lf 12282290311) (lf 12080930868) (lf 12282290311) (lf 12282290311)) (node (lf 117111747322053) (lf 900818886352863272) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305037) (lf 1044957721847988286) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3178801) (lf 8560136020396645777450) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 1008885487810871312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 7527172400960118521908) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 6051198665889813790732) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059465) (lf 3539291) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 954846689523728408) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 123158724870216) (lf 62127843418129) (lf 62127843418129)) (node (lf 1067481769849749676) (lf 130851414065166) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876937) (lf 918841536568459288) (lf 10268876937) (lf 10268876937)) (node (lf 103916399583387) (lf 1080973869248479260) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777815) (lf 1004399483322499084) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 104464611000356) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 9002803831672416895012) (lf 13221568645)) (node (lf 10994736881380184383522) (lf 1080971125435793466) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15503794375) (lf 918844280247222312) (lf 15503794375) (lf 15503794375)) (node (lf 123709958095056) (lf 8707529810309797806088) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112709673787531) (lf 3391803) (lf 8560136023695180660784) (lf 112709673787531)) (node (lf 11476983951) (lf 7527046280379342618640) (lf 11476983951) (lf 11476983951)) (node (lf 130306960662733) (lf 9150666023434607001652) (lf 130306960662733) (lf 130306960662733)) (node (lf 108807751488355205487591464) (lf 129751768203276) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013707411) (lf 3244397) (lf 12013707411) (lf 12013707411)) (node (lf 12148170901) (lf 7600896311467144855576) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556937) (lf 139651667968076) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 96766955749396) (lf 17114734831) (lf 17114734831))) (node (node (lf 10478020865789331144716) (lf 112163272884252) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1423171020843745308) (lf 16107044892) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 6510288969) (lf 14966816828) (lf 6510288969) (lf 6510288969)) (node (lf 1117027414004498612) (lf 104465013653546) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 13355786375) (lf 3293461) (lf 8781713118765142343716) (lf 13355786375)) (node (lf 59926403964965) (lf 954876383787122766) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 1080987063388209192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 6494001586253917896712) (lf 1925315) (lf 1925315))) (node (node (lf 43432789794823) (lf 3408201) (lf 7674728343549600366652) (lf 43432789794823)) (node (lf 26941055115281) (lf 109960827043856) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523139599) (lf 9150593966940080570422) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449976939) (lf 7231889365801174908940) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 9371954879332323426328) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 9372062998708729348180) (lf 696403) (lf 696403)) (node (lf 7584210993) (lf 8560027921910960783380) (lf 7584210993) (lf 7584210993))) (node (node (lf 8191210140077751713934) (lf 1008895937332641822) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564855) (lf 9150395795362336374814) (lf 1564855) (lf 1564855)) (node (lf 761939) (lf 1044957720103157796) (lf 761939) (lf 761939)) (node (lf 17114783927) (lf 114361155321906) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 110510650499205) (lf 3490079) (lf 8781496947082539794470) (lf 110510650499205)) (node (lf 130304007577771) (lf 16107724912) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 7600977387255553949740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 8560136001704948105224) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3375445) (lf 9003083069142965534782) (lf 26939175854093)) (node (lf 11879686289) (lf 131951059927056) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 123157785346106) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144652) (lf 8781496932788888633356) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268893319) (lf 878304191582781456) (lf 10268893319) (lf 10268893319)) (node (lf 2039991) (lf 11543085084) (lf 2039991) (lf 2039991)) (node (lf 9002984002601856041108) (lf 1004393985495842824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 7010564470111323176980) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88255274414891845003001860) (lf 11544059948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564861) (lf 112160789856286) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1044957721042681906) (lf 1826971) (lf 1826971)) (node (lf 17114816699) (lf 134153170223166) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p35668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39da60cc24304a21a344198e69041239c43438e8f1d221d944a0866b063e2d3c745884b15af024c25189438e0624ec41888970481090e18f82091ce207a4106820b0d1a010c748824315ad22661c6831f07223a1c1b48317062a1e6409f8e95066238f2446c707107f20fc4a1485f92c22232425c1e51cd20c7c0f4884b10661a34142820c9097079c73b81e51cd207a4128885f041520ce05d8ad710963a5210bc31f041239c40f4821704a20834105868d00863a44121c2711c5d085e18f8b4f1d16082473881e904861a34106821105320a6c142800b001e00940238e7d1c5e39a471e809306620c8c74a8e770f320c641ae836b0686398c44b8899106220cc44782170f7e08bc3f78e8e84870c7c5a78e8b081207a474880bb1d2a19d44a08ad7109639a460c8211004a010c0238e2f1c7a024c251910709ae090a60cc0bb1d2a2b5c4258e691d2219d41048e710d0e3a3c3b29121127620c444b8342969f07a4025869304212b5e748831f041239c40f49141041a082c745868700863a3c71784d10eca128c6408d2b18320b343c4494181763a54748831f041239c40f486df0dc23a4c734884b2282082c74580431c5e134416384a31a55212e18f81e9050239f419283311cee38f4023813f0422193c122831a81773a4418f820903d21a44106821100160094021804b008e38bc74584d11c7a20ec05d86e11cd20a0473e83231cee091410e483ba2aa3a4205dce910cee128c2048691063e08240f48703127e250441b883b11aa212c20e856902a6053c05d80931cd20a0473e83231cee1e6456b83190fde0e043c78b4ea2ab1da47385153906e22428a8c6e1047d0d0e1288209068639c28a7c2e9229b22344b0889e90bf010c7178009041239c40f4826d04e239f4748839d10bd452e0f486910f32084c0058318a293227c3b682e886870d0c11f8e2f0dc20a6c74843438126095c11e42178812085c32186970d3a441c3348e9309461b9c7484209868608228a3c88f228b258c44c43bb8376024c13083bb047a450e26b88c49c6f102c0258693086124c6205804b0d2610ca42fc6ed049d211641d885e89af258444b44d189ae17d4268434383d20a44146828f04f63a4473e8e2f1cd224c41a18e8b0d2608441a18e8b0d260a44748828d1cfa0a3c717827b1cd224c43708251063e0d3471e8845067a39da422c02d0376102c04981e5072604e412188971062211442d80bb02b212542b4843486870a3c717827b1cd2024c1488e910dc207941468e7d04a219dc2518e37068639dc1c98243112e20c449d8704868700c42048343068a38f474a81bb0ad602ec20e88492213256446a4e37851e38bc01882911d22128c33b8409051a39f413d8e691262024c37081e504a207a4108864f0d223a54382893b127e20c441b889711aa090c20e838d072615ac73b91091c7924c604986e103ca09440f4800b004a012c10180471d1638f42048677094606ec05d8845109220c441b889711aa090c20e838d072615ac73b8e95043b1e6418d420983d245047459145004a010c0238e2f1c7a0824106831f067a0d3c1a38e771d2a39f40f381390f2615ac0dd81592286216a104c0471c7a010c7178025001610240f4864f0cd61a1c346869104123a3c7488e95094615ac20e88d111aa20c441b888d112e24c4424821d1cd20794370809304ca090c05d838d03760f1c73e421d85620abc1558e931c6e398c36f869900aa078c324821d0f260d7418c8e76a28b450474581e90416083c18f834d067a0d3c1a3866b1c7a39dc74a8e7d027215ac0f387930f5a25448a1c831114e0c3c1c9838f1cd20ab4743514183d2012c349820ea21b24fc443c959110d080633c80330401442e37b80a9049d442609f831a983330647315107908a234405d8153083930661178c189a5738bc16e8e37025603fc55f47218c3a172c31d471d8e3a19343904d0f92d221da577c6850da12b6e2ca887b12be243a56bc799068a1f0a56acad71a562b5428b850115dd2b5e6878ad515b6141456b4d0f9a1e34442838d149a1f147c2898d0e97eb2fd48834d2b8a4a14642868d2a97eb2fd43a99108a20f2fd48854e8d8a2e1acc8834ae39d1a3a5c2518e3095ab2b8c573850b15a92f1e3f28bc698f7014c34d82189837306c35b8c7a97eb1d843ac910c978f1d846b646db8db62f1c5fb86b517e92f364a788e2979718b42e9854d0c751b6e36d8bcd0d662f2a36dc6b70d72303236cc6db0c961b6272dc22f044e396a89fc62d0baa18f289ec62f225144ee0f181e103ca405a89cc09f04fa0322235c46b08c216ca401c6ef0e991bc640188010cd111fe0d7802288f311fc2cd84788ddf1bc4377860c8d83259448046bf8d82190c35f51378c3215bc0e09135920644ce4af886ea26318540e08637225f21b44b28924a25b120c25348138c6216cc409860ca25718bc21e84890a5613da894c43d09f5449e3ff881a8a7f18b429f861f0c7144960ca912390ee25a4430496f90fe24b44b748fd83520ed41cb40a7873e029c12743a791a6258c47e43a5874e182c1d251218dc21c0288fc183035a077a88ec1b103b1286e18483629433286c50c8668a23707640d68166a23305e40e751179d263a443ab8e7081430274050860ca22b04fc18c511383c207f2888c0410195443e33b867f20bd) (ReplayFast.packedGroup 6 0x473e2eb863ca39b1d148e451cb8872242e4b4890b0b2947263ec87dd0cd1471e316854b0ba618e247cc94f11f147160378194a38705340c851c181663afa8dfc7cd143546f62a8863ea3770fa431987ff235620628dcc30911f946de31983f5223945c637883eb07520eac1899170a36b14f427d51b38c3e151431c51b180de063a8d7c687041946a631991a8a35b16fc2918636a35716a42d891a987b644728d3c0f12255469639182d6927f158449f4881919e220231dc61f0a8e18ea8d1c87b06c622de4af88b6a34306448cfc927233b257c432519b8faa1f4433451998b2a21844b4890a92a725644a951978e7a13d28bcc63107d20764305881890ef45e443b51958b8618940d5917d039d464e3fe87fb0cd146460208167231f0064068518d8aca1fec3d0518b8c621ffc1fa881e8afb1584310857ca31315842be4579883e15e28c3c6810e3146162b08578925724b44955183838646064368862a2ff069c0b98e95039d45f68918190811b18c41fe873f1039022e04580070119131634f868109891ede3a287490cd11ece3d987b70cd145362af914ca2f71cc439b8668a2f325a449151778c660f848bac18703b145ae316916aa2bb16f42af915c9177233c45d496792d2259a8b9c6cf0f1d45c61268668a2df0fb40c3911ca2db1b3c3c6516b8b9e187431e516987de3a1a8b3c43d08f94596059916380de389a22fc45f22c3240446fc96511bd240e4af8902a2bf25944b5515d8ae206448adc90112ca218a8acc7ff0fa6455e31883dd10314556480896510f145362b891439206257c43781c2a22f1a7c40b51078ac21ed4377866890ff24b443f486d92ca21b274ac1c31d2721dc4b4886a8e4318b43904e918b8618da0fec03703f93a3e310841f0af51ab635686ab0b653a1e3ff8e778fbe2062738c66f0fca1aea033c1eb0d5a019a734c65d0cc2050c18d4e638996034271ec04101a1364604f80c8896b1a3c25a4d8f8d021b4a6c6c6830da5362e0f6809f050e093a695c27f0dda1c624a4c2510e312246448880d12b225243944c818dda027c145824e87770eec44240d38d121c7a067c0cf0012034a638c5d90b65306634787be92a31b8c04b8240927f18742be44b78c1a028425b80d091b3248446c49378d021c5a463c85f1105229e327865d0e3d21a6068885d8972132c3064841827e20de020816690631104011482f881215ac20d4791910a0eec174467d83c219f419781fa8e0b17342d944c58ee61b5225ac5770f8d019e03382248943256449b44998dce1c620dac1b50366008a21ac82f00090efe346871884871a643ad86ba842f256449f415983d20562104d14d05dd056e0f4804706a6084a0acc347042504de26284b50c1900b61048e7103d200b41288137041e08340218e2f04da0d1c73e4137805a0824738868d1d2209c41378e2f1cfa02ee1a38846805b090c73e82171d2a00b401280431c5e012c7458047017638f209ac961114d02ee0dd80bb1b1e362c1df856b0cf61024463883710ba23544a9815902b6106c20e87ad026a04dc2e384a109321e442f7891f06870654187c84110d100b61218e7d042e3a5405d82091ce207a460c8e3d06863a4433a876912a20cf473b81e70f2604e43828831114e0c3c1c98e6918e2083c1418e2f037600b41df8461119220fc21a4c718d0e08143c78c8c92a307a41088cc10d0e1e3a454c60709a511863d68159108a255a21ac343183238f410b8e950ad215ac745840b086a12542304705842e3a541a18e910cea306471e80bb127625443d685690ad63a2c2058693086a125423087050dc239a21a1cc191c7a090c73e82171d2a02ec0f4868d041e0844142833d1cd239dc0f283930f2604e418783431152256444d4c19841207a41a682110d0e1a34747878f1d2208247388765069a02ec6604b83881610d2230c40b042e3a547488675041239c40f48d8d1b221c1438386dd0e9e1d9488b8e8f0d3e19a436986d50fa211843d086070ff61d3416384f695af1a7c36a49558d3e1b4a4a1c409083a1eb44a0c8d71133252c4aa4897a2860ef2425c70110770ba41dd893c84870d1c10b8e95017608247388b4f1d1619ec12186870d1a3a3c7488765108e38bc26884a318e20a0441d8e68908f07a40218297041520ee37081e515ad090e10b8e95169e3a2c33d840903d208341088281052e0a6401280471cd238bc7488e3d03ca024c37084a30ad6090420e889712c2234210bc1e90d22085c1218e7d06aa0a041064833908e0eee4b188a08487085c10e82830d220a140f482431c5e3a4405d804b0406011c74584d11c7a128c0dd8b82843b1a440f4821c842f1a440f48217043b0d3c10642178d2208240f48217043a0a940218243869e084210ece69042e3a443708209107607941aa8297169e38bc7458093094619dc4a142179cd21a440f482991cfa085c1c683931cee0d1410e800b0421085e1a7829b1c5e0a6473e8e6903ca1a4405d81e90422011c1dd8e3c817707a418f884b042e0e3412182511066084400588991d2a02ec10e8285053239dc73483931cf9226618f81e9106608440238e3d008638bc012824304a22d3c7458409109619ec1988e7d05020a647348e911282024c251824109ae441a419c24304a2212c10b81e90d1a20cc7348c191c5e0a5c73e83931132)) (q (ReplayFast.packedGroup 6 0x59a8b0d1610ad949b643d88f712bd1bbe8e4881689e31bbc2788492a4d710dc2765269891a133a933c1750329499621c84e8a4c700fc21752618d121c6292fc48b0c19497604d80d0a4b705cc0d381cca4b3248c68781cca4af3a4c0e65255882615bc252925391de2412917c617082648bc2b748df88b2237c25251eb887247aa3e3c48909e91f063e3864f0f8149462ea86408777444c1dd82f0a49f17ac274524da2c2116a925c88722250c3e30d814d061d49263ef8818a48b1a1421852238ea2139a8f6d15b031d216e04f80d0886b10d442d51b58de6093a8d6c04b0d26084a8cbc48309cd45fe30a836ca2a30124218430f882615bc484830f238512c6258860ca29b1c94273513782ea470a898c61906da249c88dd19d2385441e342842c9cc7187431e4e5b807600fc2bd4c7b80be16ca4b9c429230925a6344868b0fea16b423a4965808e15fa4b1c4a509ce23cc47449618f62441a4afc62724890456286811492bb18648a649598c5645fa4a1c67b1285253e2af9136929b1894898494b8c66446a4a2c535232d24f631791b4927318948d641fd8cfe07f2499c29d1cc524b61168e5a919f08c463d430d83ca4542100c1e10401074631581d083cf079c186421983c60862120c1e5048108f60f2823c847f079411f44198812106220dc40908351076204841c83f707840fd44e98c4e13a22b8c55f0ae115b62af856c83ab18ac0ea41cd8c5607320e9c62b03a5203e314880e89db189c27644e78c4e139a275c62709d507fe0f081fe9187233c46148b1919e22c2473c92d11cd21ce4968872906b256441a48d392c6234a442c963110924864b1893c91df253c4774857929e215a486c95f1219244e4af895c915b257c456491192ca2442475c96511d522ae4b288aa919b25a448948bd92d222f2243c8cd090d247e466894c923b233449c48db919a236a427c921109d210e49088429237252c4b948cb9296232a21ac961086924664b089448c9324cc32445ef923e17ba48bc91d0bdd245648d85ee9227245c2f74911923217ba2cac9110b29243e48a8594921b243c2ca48e79226165241ec90d0b29121e4738486800b20f400248399072001241ac8350009086e0f1821a8c6f05e40e7c62b039d0db62e183418c4a18da0a0c3410f3205041b683188af317343108578a22f18c488b463b8c5a18ea8a5c5db244544a629a912892a307944a85127868a452a888c631224d084e0f48212842307a4108442d881610b2219c40b08651e862b287a0814f07b405341458ace0512106c1e90419083e0f4820e841707a4105422583d6089231fc62d0c7d18f6316863c8c7318b431c45818ac216022bdc5610af515fe2b0857e8927103c249442f881610ba04ec09d222110c6205843089ef18bc27b46418c5a1902223c40d088d093e0f6824e89f318bc27c44f58c5e13d227dc62f09f513f631784fc903f18c440f48178c62205a40dc63110350c6e0f7831a863b07bc18e431983de0c6218ac1ef06290c5e0f78316a22b07bc88a41dd8c6607720ebc63303ad4476319911c83b318cc0ec41db8c66076a40cc63110312076318881c87db0fb48f6518d8fb24632640c1ed1901442e0f6910a8a7f174c29f511f8c66447a923c17b0345077e31981dea48b07342f584e8a48705d4748c5c30c4a06548cf8e90a4831224269519582e6465291fc03901050d9e0ba8366a22f1f7488b523d8d421b5a91dc62f087a16ca91cce2d1daa08c477d52378fa6023291ac4650b6548ce0ba915c91ab1c0c10bc21711a9238e471894f10ce0632480c90112ca218c0c651b38c5a46ca918c439225a116c46fc8df11d548be8b0845881cf477c3f340e381c6039c011522da3060632915c4892453187c29684cca44f18ac0b981cea35f07a48d752258a621332470c95f11c121d64678874957b01cc55e522382fa02040d151298e8244a2910c86f22bf46740c648bfa2be22fa90fc7f9079a46e290ec0b31d75045603881149cef18cc1fd8e76a43723cc46e51298c6644a290cc0c3004544a607b91288adf157c2b752178166071290ac173029618643d4915ca42705348ae521180e2045a08ad1f5022a23844af885498f31ad435c8c78a41f10e422e51e78c36479a8a6c153229948360a981c2a4171a04334520982e60642902c2fd2409481e04092058a9e04ba901c06d0329446631583d1223145a63189168a32f10f48cb52018bb60204098812f01360344022804108ee47fe2d781a2a3fb21b44294907925a241a42cc8cf10b147ee43088f392d223ca0cbc039019106360cb8589031947ce31891f28bdb17b42f181c2a3f3157c2dd81530f5218642b845798ac215e28fbc0b30a0e044a747c5611d1d47d635c85c500e210e4286845ca3e71cfc40d50698c621f4c40c4e6f9cde41a41149034a38716f48e1513d8a6a44f28f8c14d038544ce8c0819090cb186c0598865226607028f7c16502be008a8f6c633030e06c40ef51eb8d6611728f4c1a9076a052c0e151e7816607028f2c1530c321ea48a64e8787ae18b474351e38c3205340b9915ca3c317dc2fc83a8a2df18cc8b751cf8c5a473a8bac5f90be245d28dec62d2379477e360895aa3bb01f403b8022a3b706ac8ecc363072f0e5c8ebc8b523ab259445f51d38abe104c2b651d180720332459c9691165) (q (ReplayFast.packedGroup 6 0x165223fc3ab251a0e92071c0e3030b060c0ee81db030a11fa9f7d1c910394fb607280e900454dae021936aa7d7464c8e6c819239a206a9bac52326e94fa629a873d0f19455e3ff9156a7cf247444553e58c0e1332426c1b103b513862cf85af08f5015e0ba87cd0c22157c2e18625029a44dc0d3886110c64674687890b10da1b0449381cd038215bc98384e100ae0244018810108961274070841911a621329f1c44501d613da9ccd3e327320c9c1918f9ca7c73d047ec832d1f35060e0d6818303b14f861e48406a7bf0c941b153dd8a9e04c29edc3cb02f246fc0d588b910fe075245dd1f9117646fa9ecc5b70c2a21e4687886d0d82248c0e0856f093a0d02457c7a923f2054c1da8309115d4f5e59b83091689492e17886792496228a899c14b0c2a44cc8f453d58072032a9e9c48309d54f464138b60a79f2bd44108afaa73b46fc9ce929ea79b09141d253cb8c0e206a9a9c17526a549563cf8318a29b145c24184392299488e28b8483244649529e4c0ed03b54e8e30f93a2a78f02cc74e53c5829a16f40d3917c872f0c241e58397237d4f0e29d863ea78316ec2e28b46a77f05d40b98b6897271f343e58b92a77b0f949ddc0ed03b94ee69da863d276f16742cf9178a7674ecc58353b58bf217dc1f4928927614ece4108afea7630fa440c53af8e46205a9d6c3e503b9472e31391caa7571cfc3c353a991c21f9422c53478c3e4d1a9d3c5d3274b153432040e78b76039c2b852138c3205d490953a38a8e18fa9d0c5c900de499a9cfc0f703b546fe0bc91bea73b21fc45c531ba63607529cdc3091e814e667a183211e7146fe1e591bea2fb05e48be8636a51710e49455397904e33029cac571115f22bc19b53938bee20629c8c7cd0f9633a29c7c59f0c794e36686882319fd4e1e9c3938f271a42241398ed8a71f094c13482671db54e3612d825d1dcd4e1e9c390331d8e09848115387a70e3b141369026a717094c135826721414e2612d825f21814e1e12b82551d954e1609d8188a7074314778826121294e06023937f8d22084a5f9cbf310422fb29bec3cb1fb54dee0b9917d244d4de60248b82a6ef03c4097537580de3a4259ac7cf16694dce30b8483245e1d8492a528b80de4a2a9b8c6170ae111be23784630b654dbe35186a10b654d3e9a784f6a6db18442b853518a2e117a9a7c2cf09e932f665e8cc7104a32fa0f2c1e504a607f29a5d35126960c949a7536b8d1a4daa45dc8bb12114dae14d8212997b32f44138823198532f665b882119794da60ba8190a6a33fcc9a88fe4a6cf33649b38c04992732d41e88c92a6cf0f446b053659ae60f446095363882615ba9b0c7a915894d7e3e587cd16714d763e587cd19c54d6e06d8e32a6b32c1c4118af8a6af32ec9aac82319914d4e0b98be4a6a30c847d5534f865e3e6a9a5d34b1fb14d3629c863ea6970ca47ce534987b2241e12283aa915f241c45753478a8a18fa9a2c7a916b1475e0ba914586120f343e7921f23ae0d8a78bd145114138ce74c8e3302123c5a9a1c5c112994d0639f881ca67f052c0c8533782e64cdc948533d90e6230299dc877260d05be036818c82d705bc005816a957b01b455e53398a3a02cc4a65337a23621ea99ac5d90d9e11d2999c4210e1e1332998c54902554cbe891929ea65b1a248e45155839e45542b8532ba26e4ca689192e0a64f4c04435532580860322991c0a300454c8607b84fc877f1bb41df52f9a5f2322298fc3cb12b14c7629c87410f194c6e93984eca63317d431c53178a5e1e2a98ac7410a5e13e2989c05d247d4c468bd8816a61b4c34644530f8d221ef2986cc911046323a985c3dd0e7e4442984c52f0f194c1e3088340a60b1cf427a530387ce1d2c40e53019a1e4a7a97fc5b103bd4bf610f8022a5f7464c40b52f9904e323a97bc04304254bd63738668a5df01b474846498c92236420c47478fbe1d1c977529d81b64a7427552f381b60442978c0db03994bbe1f1919310314a460d59290a5db01b430885271d214bae036924291b7236c44547438e8e1d0c33452e98d1610c2973c7cd0fcd4b962098153129d4b8e0a9922ea5c3069c88c52df90d6070a96ec1a7039d4b6e22385b2a5b3036c93252d78c2e44b4929856ca5ab02cc2098eb8a5a7233447452d190d6343c47992a1a5420732967d1f70eae12aa966c6570f7d4b2e347842ca593123426a52c78f2e1efa962c09b0191207e3ff881ea58710f427a52c1834e070a95fc73d102d4af624188cca5771f443d052b98b3a16c40d152b78a921e3a95ac045085d4ace30484d2a563036c0e852af8872465a956c4330d16134a07ac0f301ea008a955c8770681121e3e9881686270c4c3d04005890e0012954c69317054a9e28e8340925323e449452a58ae21b04951c92506814a862c884e8a53f0f2c0d58636a53b17ac0e6529b887a1562731c5cb1cc54a662e9854b0c814a5e43681c0a52b187c89f519fa33e45fa949c5ad09f90fee1fd81d888bf104c30b845f0add4a461e79226a51f0114218528d8f3e4452945c17301b6063c936d19d24d94a262d881d888bb10e406d926d11c21172943c5d30c794a1630384d4a50717343da842523094a06255927f91de21c293ec14d031949ee02c8084a4f30fd493a52778026059a93ac7ff103149ce47c887ca4e30104064526f8032) (ReplayFast.packedGroup 6 0x1b4c00b86f90cd10ef6a478224811f16ac2ff8145070a17f41e2934904a20c7c6da83bd011e52dc70143bda96e3802047c675011e52bc1de408f8dc2231446484d7107e0c3412091210726023c3a78dff04461b4a6c0cd871b02365c6c288978726225a6c4cd7f05420af46e68233296236226e6d4b11bb536566e4838506f2525c2fe85a90be2166414d8d7f03d635f43528681044a1b4c003801729521c2c389866917061e8419f91889afb35f46ca82331bbd35f611a8d7c9af308e46bc4dc99b7252f41e285f10bfa37241c283790bfe4d24a4b85991b9a52ec6df94b5067a0d346dd91891b4e0e4ca308db51b8a0a0c2b58d9903762eda6e4d4bd1b9237ac1e285fd070a0de42ff9349292e52ec6df8db5296a0cf4a57c3931b7502ae0f585ff0bf616ac101833d0536051405582229bd717f41c294970b4e16a40f68249057a0b146f686af040a0cf43d094af0cd137266e4838306f2525c2ff85ab1c3e08bca608ddb1bd607a4101833d069a01740a28225297e091c11154c38d520892a60c3790bfa17fc1e29349296152fe02e822501061aa411180e505ad387e1bc85fd0bfe0f149a494b11c3d3726a4b83791b9152f61a78379292e36e4a5dcdaf1b93089c11a8db1294a3722a5cc471010d52de1c994b4953f2a8c5538823153d52d6318862d29674e3468454b18c6218cca588ccd1a1a0f445f854b18c6218cca588ce90796305aa58c3cf079a2f9aa57c6310c5a2a24a56ca8d104629ea37cc5fd0bf61cd437c4897912e0c326fccd79046636ba111c6590446008a6c1cdd51b0608dc6fc54ab8d4a0892a54c5a70b321a943be84770dad529e02e805905a94bf612392fc83cf1e4c09c81e6a94b1a94a51c05d044952863708240a93f06eca4ecbc1178a208c5dd4de5a6b22c0a6bec2391af9373e6bf8de51b0608a46ea4d7f9afe089c1168d7c9aff35fc1198dcea9371b7c38154999bb237dc1138de89e2f3c5c1764deda932526c6e782351bd9526e11782271bbd52666ea8df904563792a4bc385292718b4a49949598d6208c63154938c6231baa48c96f101d523e00b8668a91b014ca43548b80aa521aa44c69f0c5e18c437387730e99521e34e8218a90b208c6b25483834e18540e04c558a22149c62a548192464c1e2db9306a8ff1af4a3ec91d112951ee2ec85dd011151e612994778052444aa3ac67928e251ce8868702a8df024ca375471805e444aa37c6e305d63c5c120483385d620cc05c546d8c86191438153c987ca4f22a35c5d70c7551a621c850909d1519e07b83eca8cb1e6418c541580720464a0a47398dce1c5a0ccc05b0332512a221c739088613d2a31c621091214bc3878429099951862368685007e10ca979c50725e5517e34086890fe921de2c28591068221dc0e7545d8f9a1ae43f3545b8ba201f40b081a2a86f3b9c819827721812e7e01f868508da10c252fc283008603424c2c285284504564f789dd130a292408a8a5e934326544c989a1133a25d408ac0db022927d641389f496eb2e7c35a8b749cbf2de43598b74983f309c3598c1e9cab397c11a822f0472395272fd437046e08ac72f5437a86e395a848d03f04e63bc2645cc8b213e413c12990be9917322c12a82672055322e81d825b212131e663c904f1df609a485f4c7998f23bb41338ecc98f309cc136903a9837307463c8c1b1915512e01d8088a8435084a258edb04be3b2aa25c2652895508677e905104ba4282863d0c704c209cc81650c79dc2096c76750b9845608bc81950998ee6363a82bc01d001e034276ed0571dba42941308f029dbb098c13c8edca0af437484c82651de941263469421041d40d681a90b920ae09bc82450b984ce09ac86e5035a06a431c13a90b8a8b300f4a2bc68d041d4a962db92a4a8ab0bfc203545390b224ba99dc5b7267551461da895ca89f14b431c4acf8d22083254dca9b016e02c4567543b8f5250eaa26ceaf04b63aaa54dca9b016a2e5a563c0b701622b1aa25c277204d5126021820aa88f1bcc6c5544581fe0434a21d2ab039951060509270a87f218c43681bea87b44bc0e251338b8205cc89952a390da4a8aa1dd1f902a6418648488b1067140be817906104b240faa1cced120c209c481f543784624062a1ac615264e4b02a19c2e103e63e6265cccb919fa0c2466f543182ea50be2e19132a04b4094a1790b504a64112a17c25904be40c2843c01902d9409684b908704d64092a16c615029648b2a15c0a127e20322a14c5bb23c9509e35a80e6a84b1ea407354238d1a0832a10c00d001e47220e4c61b016e071a0dfc1bf0bca07229afc6a10fc12cd6403935f1669507e275941d8bc20d029abc3e926ad506e40d881d0fba464aa0cc3e901c5505e02294158136032aa09c0470b015046023804b0af5503e329800d0cca059c3df9188a81b32ac37e8c72a81714cc657540990fa23e443d862b01b610e448685e709d14a5e43c80b30c364a5aa03c799280b1a243df53ffa30a4ffc8c45403862e1e7c3ce88188d1f1efc347857aa80346248c2813f27ff01240b353fd8bee17e41d553fb848a0a829fcc73f103a206c2ce87dd0bee15ec8c4868f23254fde0598519022112462488022a7eb13ec27c85af0c12077a747c5cd1d1d3ba677481bb21714fce1f48406a7e30104022857a81c7060c071528d91f2)))) (q (q (ReplayFast.packedGroup 6 0x542e3768716aa131a0c96686d2aa0f195438b55058c9a19743df54f7a9ee5012a81c059010549261f1924895ab193432e87bc851f1a441478ad4aa030b8486654ff82e64bc2a7ec7df103953ee2cc860ca9f31a243458580a9ef193c32e8716a9eb01ac09754f38d1a084a075c0eb025d53c604f80cca9df22b419c54ed8d220842a75c6890f791bbe39e86eea9d321ec8ce94b4a65f4cbca5a54e78e8203c427c54e58a3210e486d54e3848a0b4aa70c0a305b14fa61ee84068ddf07f49f48607091e1b2c37754df87ba44427a0c3cb1e8153769a28b2ea9b71c2c33452fd85b24bf416b54d985f6101a4ebc53513ad4a6e23d929b08f1535e2ce9274a9ab01740435099a13224b2a69c4f909fa10f42ae53af9cb6068a86ec7c9275d436e24180db039a49cc27450d78dfa3412852d03d2712424a84bd097214a436c1c990dca12f435c850838f212d435e1ca839121ad397e20685630b652dd65ba86b91cbd534605e80c10045491e2e8815d248d533e6c78681049116962cb85a5034540be81794cf04d6094c85554cfa1aa097c84a5061a0c24dc2a66cef10ad63a8a853d4cd04e2095c85354cda196099484654cb8c9a195436b414582f60512034c17f00d1532617e853d26ed525e85d90c50ad63dda8ffc59b23fd4cd604094972669531e23e84770d0a2e0a8b0c0590072021a4e1c55f0c2e24424e0c9c11386008a4dbc9b9136e008a22cd16108b1275e3a092c293ab27544eb8022a98b279c4f48022a98305fc03d81a2a97f0fc4426538f83b607742fc938ea97b1f7c3ec831887ef061c1fb81dca977053c91744fb81e21d2c27d54b78a7618e42cd859f09ee18240eb53638c2e4d8a58ec6b50d662c72a3ac27728e90e5e0d58396a42f186c90b533f82ea4cfaa5ac5c924054d462dc935088bf16e422f522f8b7248ba4b4c68112d14a9630892a4a8f308cca3c538984a64e229a4c3c32691499e2e49266a583185496050998d3e4262a27c61f289d52c60be81d894bf027c52f53c1807a082a4a2c5c927810fee0c383fa83fb18c44a241e183c207f2a57c17d2351372e2e58dcaa7030d649c0449189f613e42228490a9531f743ec919322f6206a382c5610e0913c6284843909cd029630680a509e1258e2418962a8d3120ca34549f9402297437e8a7ea92f196432886d71cca1b4aa4ac549099d439e87390f709463c02a47c3e7080d48a6205840f245151be2e5861d2309515e205840f0c3e151c266539b8816103432c86510ba615343698474a677187c31e53018816198c32885d10af646140b187bea03f20143064e73801e19441074e658a9e4c02496ce551ce624b480f82331cc94cd6205840d0bb611ea989c77d0246395464541f183e2508413a90c6a56321d40e34def8c3237ba70ac6310ac610343ef8e1494ab0f3c9584a4794aa140c28a8a4694ab29542848a44a603102c20692238102176c23b51558a7a41b2784cf0d0fca3c22836c40f081a4c127b2c54f010539ce72a8e73207608a48364e038816103499a4de78cd2377c7018de69e8306ac6f94e03870a2a226f3cde70cd2377c7014e258b9e15ea70fc5dd0ac610343eb8e15830216ca701c825001e158c010840d1512288454689cd0fa6456431886150636290c1da81a91c2a173c2d98e03028e059c0e1818102fa21ac518930113d1380e3e9802122b20c6c52189cd1c2a173c510840b0af6380c0a58e1b871226aa70ac9cd1442003c010816d14da054c7a0830906fe28c2701c5f710320f8c9cd8a309c030ed40d481c29bff45fc89791e89bf705cca174df9829e052c4e14df3a676073a6f7c153034e45526f5cf4106523ce26f4c3851429379e53d86689bc70f642034de19eea3d641138f649bbf209c53d4ddb8e721c5c37488169b9b10e430d85c7082605342b7922f11fe23cc9114dcb8c3a15ea6c0cdcb1b0237cc1338dd09b0309546c04dcb9bee375412d8df09b930f6464040ab815637da6d8cc8105ad35e66bc8db104ce09d46fd4db19baa09bc6f04d978e761cd43344d959b56386c2b58e06919f525463741e383c6233a6c4c1212625360e02e80829afb35f46c14d87a7ce1aea6c2c1ed049e197c0114d8184a637626bfc00d01a135e670a8df704d637626bbc04328ad35d63438ad58086083a464cdaf1b9609ac6dc4897912e367c6d182671b35225e44b8dd504da3762462c23504d2307244bc26904e637da386c1ab244d154e34383bd807a083a124c6550e35091e12b946e811f0bcca4b8dc9011e0d3c6fc8db88157361c1198dd8811f36e46e483c5292e023c055829f1afe088e15e84068157023c6e4838506f20f14a4b85ff0bfa16a42d585f10b3207a41018205067a0d343d08145231202ac6c3822d047237a470782230d4a091c15240ab8bfe17c404783c5069a16648c485ab067a05142d485fd0f42081410181e91b920e141bc9497112e088c15282470d4a02ac1648d791c3d091e31785a70c5a1664112801700c219a4385870d1b1e2e0c23d81290aa62b5472782391c49088e124824704460ef244bc897045a36c244bc6310c5a35d4a4f8d768df3208c5e2408f9b920de42fe85ff078a4d24a4b8251063e36546c481e90406081419e834d0506360411c808f045a379c6f48de3112e37ba047c5a90bfa1e841c28379078a023c70786a5044a) (ReplayFast.packedGroup 6 0xc6432b8224ac43053c20d4027804e19b425184550831587e04b823cac3b054c1dc8ea4a8a306a4a28561b8aa24942b0cc14d26f5585e06791c08d9b05344ac46c78d9a1b1c8c955eb91e6343caf5541f90fa507c47c858509d94a7606d8d0f11e6074c1e4881d0e464a724b9c7b50b9e25caa2ec5c528b925a62ec8968a3e70f9c8f9536d8b6e4db22b6c5b70ad90c4e3ed8312a6c716e49b1516182324582a60c5db29814c4e0929312a8571584a15540f803e503a9b9c50b26e550262869408a5c716e4971430f8b7a0c3a972c5b925c948c628092309b9b14146e656159d1e1f1268ac5270a463452a0ec7d327b94a4e1f391f30e7e0bec9a087fd0f161c3c8e44a55a526207243bc3cf0356036c2888a5510ee50721a2c3450f321f12b09c06d186152062889611290123ee06d88fb09d5584628881d2ac1f1b1c21f8474ac1b348c4128d28ac171c3c3c7495f9d1e349240fc51101b616fc49c843912465074479895e87e70fcc40f5609854a543414f4c4184e23b2a558cab100de3102b03c0470425561e9bf958704250bd612282f50549311e55b806f188d58162b385650631580e3a58530ac0333244128cc0abff2d84afec82516cd14ae89582bb0a5557ee4128d58a49f35244128d4ea48735b44128d72a2e3173c2be43eb80e6490a0e9c8f31a1e036c0e981d10b22493a110c3eb044245c227dc53709f557de36595f6abf3167c1bb55f78d8a19a2ab4d5691a8157d626a84d10912156a298c0f10a62122427c55f399b21ea464a456d8c2215b2af8c4890a5e134a3e3c7410f8d10ae215857a93af12244eb531589124c52af7c82316cd088611082d8abdb234c49a55eb81b64a7694e859109d957a63a5852b891214ac961541d90fa343c47c8923283a13a2953c613254d579e3ef83e31039579624192a181b64a822f2c1cd253a1794479892306d9578e57585111a59507e43e8d0f11f2248ca0f44db89b62442982c4890a5e4c12af0c6cb08e9577e24481fcabbb14f498255db887a56c29fdc2f527f525be4b781d4abb34dbc36955d7a31a45ea2b8c14d0ae156f605695bcabab003400f8166aba7028406855d1876e5632ae7d1890b02173471b54a9a9522062ae6c68b1705572e12f8fbcab9304fc023816cab8f0b0c08c829eab8b09dc7e955c3923e2252ae0c0470415251e4908946a69b176c0b0934c87df04f409f83eeab7f07bc0f58376ab7b04a409880d509fe13a2addc1a702964deaadcc203053d56de116948cab6b035489544fb887a13eaad9c1ef03da0e92abfc5432afd56c6078874112794f8e38983030551110e317848928c6110c378860d27c606d21f7c7df07de207c1bb82c1075d116e21c850108b5554e2419552ab5f018411255ada48e008aad5c68b0d124612ad4c04102d123ee47d88810399569e8c09208ab4b3a3c1a88578ab47195438c444b8896242aad0c6ed014d567e3308718ab3b05cc89281ccab37150c20f84ceab33153c23b55978a9204c2acac17302f22cdaac9cbb71746104c5d7554799da551c678559195e62b7c2098aeaa55b4ab4267558f8bc20712ac6c61b016e0712ac5c54909a153d60ca80d529e956263dd958788521602ac2c5490259560e0d58a54ab0302c40e2553b882654ec688534d884e396c9f8941100994abe9a6873d0a7217d42fb84f50b5a205a688c501255d01e620f85cd106201e423b4c3f987e344435c8c4e987f1ad43598c3eaaff0314098557d8a9a1c82abdc42928dd55e604d8130aaef1f0430385f7258e10a434484cc983315ec60c9188aaeb0e747ed557382e60732ab8c54f0f1d4b4606d848325a20712ab7c5510c8155b60599281242d55a63d48caeaa271acca89553baa7655a2ab5c4132ad15546241955099d730c435a8ceaaad316ec30b856c888305fc2205567aaba32eaab2c28329e1440688095638d1610b2ab0c303163d557e21e8537298d55763d48d52aab714e43905559887248ba478c51f016a23c4aa255498dfa3afaaa1c5d32a8510c671b954908611bde37b8492aaaf141c8965555a1be128c77c55538872237aaa5c06b2a95554628384e8a5b3146424192d8aa9f168c40b554d8dfa2b0249fc5cb127d54c6a988cc0aa97174c21e853308ed20c62068830aa931a2c15048f1822621644785547882633e21fcc7df07f24d02aa2c51f016a1bf425550db8c56120c06d850721b607342c5891110f1550e2998638aa831a04368553f8906270a8bec17322fa18dc19191a2aa7b236420d553b91f22412a9cc48311e623342c59196aa6f194c33287beaa6b01cc0ca52cd8c964b32a99c6510cc61efaa98c7a91ab154be3568224aa5b194432c86d2aa0f192ca8347e18cb2198c3f08e5ea03f198c32f840f203d54ae32886590da154a603885190d72117aa93c6530cb61b4aa92c64b26f14f761f39340963f02049ee4a93963e01c454952a980964aa2a91c90d122954861bc8ce0aa3f193432a86d2aa3b0d34a8dc0470421546623886d8a6ef14dc9bb54f3808e53ca2ccc5992309545e9b78d8eaa2b1e543df864b0fc1340637e82e3016a3bba220c4410e09338e885860c895f1bb412744a9895217842574ccb99960f3c1e58ce2999734041e88ccaa9af0f74a6b863caa271ad462055118e9e1ad460f524588ce4912a87c13f067e0c62a86c68d0421)) (q (ReplayFast.packedGroup 6 0xe0c0b680130032159c09e822509264ef436286f92ae218d4311924318d618c4496860d169e1fdc23c84ff0b060ec4a4746f9aa1a1c44a8b8c6a8d8b020403485db03460e0c0eb830702da192c1be8013044a159c17f957f2abe051c41386c52a1a1c44a8b8c668d8b209c17f957f2ae234e46a48d592a62140c952430787060df404085db0346075c327864d0c960bfcabf80692abe051c99a86370d0e1b2c340868502da004c00c8567027a089424983070df2118c4098131015a04bc06a84930c6a188c306880528321b14a41937690270f0c9fd46c58fee50641f386c48df3176c0d1813d0ace051c1be863508ee13fc2d9935f0c46183440987f703061b1620383b10b06196eb2d8bc08b07185432d8c13034e4b046a5886b10da24941a093070b0658bc698465bacae594a183cdcf2925075e1c180810bb6068c03482ff2afe4de410881d7087e11ec35286c5060e159c0b64307a6de18c46e78c6913bd075e1c1821101020bfcabf85db034601a49bc814706fa05b40098567027a075c1d883ff0306196c2a79561240e531c23c80ad01aa16b435893410df218544f28c13060e339a4e4c1792289196e04082ff2afe01a431a862306fa08942ed81a326f2051c369865b125a11e423d84ff0b5a26cc4e480ad02520a8c163881d13be595c5e749dfaca231920ebc38304220bfc0eb82a1266a18dc04085db034601a40b6813d027e55fc9bc856706fa051c31a86230f82196c2a7870b08f219a4358918d13be1be637c8bc093bf18544ef89e590464d549c894251ac1277e3e0934b1989196e369871708f61bac37485a70c19075e1c1808105fe176c0d1806902da04f432d837d00260894108828b03ae153c903878b13a30b3c20341d7815a020417f957f0bb6068c0349379028e1b4c496847909fe046c0eb89c9936631acb2981a7268526ce5bd882716f1196e108808105fe55fcab082a92a16582231bc06901020bfcabf85db0ca6196c006801f17060e0c2c2816d0345161604085db0b5e1384acc86d280d318dc17f8585240e0354ab080ad010201a4abf838306fa26e44e489df13a2280c50589b302f2510c4118503144613ec50749df93ca277c51749e58cca07a432981ef0f7e4d2a4efc3c313ce4f6c52049c98cca19840f4865b0ca607bc5168a1913ca27240d381790c2a073492b8879028e21b49cc83b1038918de17f8585240e0354034957d14ea0e0c1be8a13145218dc4ef89b982fa4ef231bc1ed03de4f6c51d83c307b20e922c2c08105fe01a4abe858503d207ac32d865313e21b4c496458580d207a40f5865b0ca6020417f86d3125a27d44fc4069a66a01a21b2c9bb13720f2c4d7430782f2495a034c08105fe491ca8494d12982051c06080ad2afa161493f96552cc201a45dd40eb8c3634da034c2ff01025424056924729a253040a3858524fe030405e88312caa5984abe808105fe55fc69b81a701020bfc075837d2982051c056957d0c36070443588711a1e22cc4778ce10f9a05e494f8637039a0f2406a8069042a0d94183964f19e60f0c9e6564faafa02b404085db225a1044b27847b0d0646142fb85f9269233fab30c5c12cc2069c4a65661a7da481cb2d565581020bfc9239509018213fc9f6812ea907520c92b817919aa140c6695483975e140c5d95257834e495ca41527f8b0a020417f92472a125344060817f24fd4dde600850317fd03ae29b80eaa4ff02049de93ed025e481c2a696548b0b0204923950929a25304060817f028e0bfcabf93bd26ee4fb409784ff0a9a304c2c28d66a32f12ac93f81c68b0b2f0405681a72906253443585890b0a343c47981cf0792101c14382d70e46352c8cb8d3aaa13020492382ff2ac204a41c1950927d9597ea838d8f08f559765a782110d0e11eab2dc827177d542604085db084e516c0b0857f2a121382a21c1a70b821854a215659996e4f6c67d56578b82185495192c0acab302cb29c827181d59464128c6c98d3208c4138c68aa2f373ca8b892cac9f02042ed847708f6153c08d86d30d4a01a2a29d453022559361fa81b124ea44442d882c703bd5926a8682a504154d5e9dc93572c91592e0be87d322f159261c48cc4ac8f00f4b22c68704214d5e9ab8cbb272e4d540be81d90c1647caa88c3c7080d328e2b3856102d9307ea888c1f0d72328a9d7c5d102c24ebab21c0c3026159060d5817907960752a8dc3592a3519c633881e30832234c44756218cfe2214469962103fd4bfe97f82c3053d4bfe023950d05860a92620d1f902a6242443a81be9067310441940a5814a4bfaa70d4e1049d58fe37a824e9a2b144468a563d8a4e4a92b1dc3b3061207cc820468f8ba21884347857cac731f1471287beac6f00f410854ed869e53b2b1ac347041558ce02a8218a86f01740444c41988250dc13382691df950de6208eef04e650da620c27504ee09ac7734833906631047638279286d31061378c40906740f4767826d20a102460488271094620cab18cfab1e7215ac7d04435829625620aac43502a94a864798d0f254158be3138613257958b609e81668b1715842b287c489cb162c2728910a96f03bca5b85f50bf213dcb15c5af03ad58a634086d6ac4f1d0429852cf8906141c06d861b0166069c0e688fb10f221f44758857259d58963f78683259a1b5ab11c00b000e) (q (ReplayFast.packedGroup 6 0x214710c0110195377e30c814d038135a630d80b32aad35463e992789a87112420985191d764ad48004d3585be4842698c17d275934be0d380b30a0e4b4267dc33510d533de3a5881a99e709c47404cef81da52fa549c1731525337e34287f480f3108c30485f90a863a3cacd81f5027a58b405f807923dd337688d886e884718242fc85430846030c267443d891244ac21e84cf023211da66bc4bd282d334634395d899971a44a8d4cb98fa64e4c89f4c71904a318a634c1b10ffe0fd41d546c58d3a1b8c3624c65843251f435d4c61834e036cace4c598c42107c2664c3781fa063a616c5590af2156a612cc0317c12f5e5eb841317b530262b2831a980f1f340bc83cb0b8a036c0d581d5a8120752601cc130f5230125fdceb101fa39120bfc17f18f52f26112819d0d592ea65d48f98977309948114bb58c96568a5d4cfb904ba3ac25c1cad524c12dee581936115e52dde0f581ed05a924a6a988d6c8d4334442df8613125111ae2a4924488671a849b7846b0866173c36c4b478daa1b4c3eb8c7095b32b649c5938921112b66819905104b2409a558c5bd034e054c9bd4a9380da16f4892870c94ef01cc9a847338e664b0a53ac4390a1a036c98d4a738c32483251dc5132bd528b61f294d8925324a41a04a29a4be19a2511c70f0cd1118e0a784628c9310243244a1987b2093a509c7d31039283ea7c8581231213242e6928e8f5f19ec3d74a0b94162ac4039806d15b1282e5498b469407126c22884189367175c32042018cf200cc4d9820092831a044a447af8ad620bc4a087ae93f3197438c49f58ad620bc4a087aa88df1e0c23786d8872b0c9c1958faa871f27c47f3838f072a3ef2146c28d068e08324f8c38f07263efa4f2c4732469277e38984d09393019c11280650b6526ce444856b2a7908061998200923711b42d548bb91761d743b39012917740343a9900a913b00440048086909f0a142a9432f865e3cfc79c82271e750cbe1978f9d03763aaa197c32d03763ac41138eac865b3f341138fb08643213c1968839065e0c847c0484f909e227482a832b208122761918331208d213e7ac8f5b064a3d8a41cc32d1efa0ca47c5432d86660cb419390d8905357bc5b24813802200240414805a842431c13c82631d891fa63ab949a86eb0dd4a5246f9834211cc04541578272055a070c09712a20384427889c8d8b086400182408c6f182c0ef45ab8d0a1b5a2d2c5c7238901ee2ed8831004601ec23b45858c2614741b644e187ca4e7a249d33d038d118e4809362866b23cc68781a72bc90c1e29d94b683eb02042ed8621083e3a3c2a1934d08ee057441880bf24d1068e06e929b0ab9037e00e800f019903762ec85d50ab901a634187e90f7d012617f80490786378a026c007002605b4a6040498706013402493a71975013631b9335009a068c0cd93bd274e0df4024806901020bfcabf80dd1a6a33445d48bfb19de22ec69740dda74e0134060838300d218dc99a81a302da04cc0a382ff010255fc02480ad08c6176caaf837d060e302466f8a731a8629dc67e8cb91aa22ee424981ab0c2e0ed440381c710d621bc68788ad2c8220a419a80df01ba246c0fa8838860f4e9c0a380ad060e300c66b8bb519ee06ac8df861b076a071c43988b8860f4e9c2ed808105fe55fc060816d00260c1c0a387a90b7613849b884070d82211c4ad8e5525ce33820d1c0810bb653040d1817b29a113863d485bb26e223fc4598617274e02042ed816d00260c1c1f3935d01ce1ac435a8e5509c25434ab844e1980e33ec8df8cdc8927337c67e8d6913922ee2231c5db07064e9462c8c4d18c22ddc6128c370c2e054c8fc83b50352081e9588908809b020417f81310a6e153409480d52ac24cd41be8383009218dc034957f0bb6118c8a594c123fe068c2d292b90c4616ac0bd86c5009a2d3cb2e820709c200242c281b70caa195c34f84930c1a20141f3881c809b01344968225057e541c151404d88ce1be4026932305451b165e489df18c1118e0cd93bd08c6020417f838302524bfc2034307844a5494183446380920e0c1be82ff010204a406a81310a9a55846b3957f1816277c034956707fe066c3e085db01d21b1440980472cba118c67096590d6a26cc87d46c580ce089435586a90d89204e06a89df125a119c40949df985a30949ed8c369027559c3e086f905460b1c4098ce113670f2c67f4813a1fe43f48648e8921f2420c78290590ea61b7c11684a328e91b1640e8ccb1c42388c2d941d79bbe29c2024c63700d2020417f9335009205ec0bf94d12ac204a409884ff02e216c40be818101aa075c9218c1322ae34246738f411ab9075e4138c0f28862efa024c06901020bfcabf85db03460e0c1be814703ae001c00580c1008e0124ab083070d8a204c18a85831caa26cc41395311a72356467286130f9a039a4d9cd091ada339c6628d3b061226cc8228e79045241d24d9c7691dca128c85746c58102075c17f80c12ac255fc36286f9aa0e363a362c5db01020df40eb80070346012418382ff01825584023892d0b0731ac4138c66860f019c11286a508f5075e1be838300d2020417f957f0bb6075c18385830d8a5734a86871108f61684033951713651b162c1830705fe55c432d4583860e075c326864b01020bfcabf85db00d2557c0d1814706fa) (ReplayFast.packedGroup 6 0x21cc5394c1b88be3074039814d0b722af463a81750326218443186c1191e18642dc8f7d02ea157c3e68c890c4a112c8984abd96fe398c22f8c1d191e2af494c9347183631d463e8c8719061f342e284130c323eb4639838323fe2ca2903c6570dad306e94c8c1d0d7231f255ecc8f16fe398c22f8c1d18ea321c55e8c1b274e174c3208533240e1ad464652078f9a3eb46418c8d18e62b0464288210706324459493b902ea4b3c5ea4c1b991e117c63a87cd1cc6321c5bf8c1b240e0e0c906cc731f5b054c7d6520798fa306c55e8e63190e2dfc60e8c83165201cc0a6935119192af660e861f0a7e4e8c8e786d91836022c55e51ff82ea01cc0a691ed1ef92af65948abd1ca1476e28e92eaa29718540ba85c3240646744938585190645fc49c851118fa577c6424fc580da48b27d6c6192849327e89192908f5705ac71c445f991e0df43d58b2907be0de460e85c9193e32444108c8d05f63eb45ea914b190a117c560806d1f89452e17d87410a724c743c588db29961a049a3871e9f8b31845bf4c9f8f560df459485c9183a3a1c3ef93b926062f54642845f1582036c64f4fada2de544222fc3790f564e9c9d18e63183a31cc6438c7d1906053c03986b90a02117a611c06d1845327e560806d18ee308c5ea47ab86fa0de498687df22d20f8c40c860b0f55308e0d5959c98432b3c82c820a8f5732245948c7318ee0fec5ea81730f5527d62a287208d9b186436649578c3634ba468c06f08c5226618491da908b13fc3c644b7835612da3d7c1a726f51eaea178b7e8b0f161c8ec471b8c260d0225bd17d23b10dae34087730e310d7637387770e350a3e25e92448437011425b41358d0a4a3a013c135004e099412c826322961bec128821b21fa45047f4421b843602ec8a08eb8843710147cc41e78ba2461209ac135004e099412c914b03ce3e6405d8eb082af08c40ab41e7880a04d20abc69b08aa00ac33b867103c61bf4a3f41358df6452c87e911b0086009c13182591f9a19dc128820b1aea0a3c18f8fed1fe604d47a18035067a3f643c9815708921f944fa41578fca1e4c01a856b0cee079c3d5845512ae3924422812102ae062c04541e7806a1eba09ac2510086327a013d14b0df609447cb8027089247fc7e0813522363ef4021826f1f722264105834d1e7904d68ff8fc1004e452c7cb8251068e44947e483470cee11241058847041a001c0058047007a3abc325864f0d0e3cf472184a31f8a15ac41788d110be04d410d8fc9184208c47d6822506ba0dac0f38fba984330842bc8c22913300d444c482f806a20ba8ffd14b1f2e46361289140804f452c7cb86fb04a2009c7e291af1aea47fa013d14b1f2e09440138ca1808e327e1a6820a804f4634721914b1f2e09448a08fc108aa00ac90386fb1e7a226488d8eaf0946009c468885f2c6a002c1a38acf041a3f24327856b193e086e1958fbb06320d741b58fad00a61a6c118821a993f328464f88d78c42416244cd1411f8219dc021828f04163f2418f856b105e235c44c87ad0f260cf47dd5207a2963e5c37d825121063ee483a826f008658d47de518da2963e5c8c68fb904de3ef4128803d2c6946368a58f9704a200f437d93c1231a47fe1a3911aa31b04848c651ef80b6067404151c5802203228c6c89d01911bfe10b86fea2971bec86c826b04be10147dc512584a22b3a88dd11b1d6a3abc1318ebea1fb3e5c7d382631f39436686c82752b9543667e3825b1fdd319634d8c6495cf2b9c05b8aa0851b0a348a590c9a1923e5c1398fbca193098412e8f9c974f0e14a11428d84a24634864828d224a3f22146d0c9215e43648c6828d1f7a4aa47e0868d2a3a3cf40dd856b21fa2e9a146c68d05194326857918d0d1a43649548261238a43241468fe8a38b0944892c34f2845432612890af231a436489282610d1a43241468f42a193098434690c9051a3fca8c6d0af080a446a87ec0b515e5436685790d90d2243f48c6828d2235463634882510e3e0d3ca8250fd8d2209443dc820ca1b3094487e914b223646345d6d0d9016202d45d6518d8b9e44948a0857ea297101485750fda29643f405880b5175d452e1288353223644961a694f286a7011c1a9820aa1fb42bcae785f721f9446e88d8fc704c23fba88dc27904ca3ef287ec93f04a24d648a0857f0b3a100c40c50fb816e2baa86ccae9016e2a8a857d0c721f643fc87e825121b242ba87fd0ff1d5e094c75550ff84d2095c7cb50fda1fa09b412b8fbca1fb3ad412a8eaea1f7431c8578fb91d6209747cc82611f9a43e612890d9868e508a1aac355159d43262b58af3016202d45d350c784a2033a857c2512106033c83a446186aa4dfa09cc1390f260cac23049438ad600d43c9832b1285420e841827104ca3ee2841cfc704ae3f4a83aceb11d7e0964757485390a2214c950886d2b1d236e2e9853326324b0a20dc67f0836236c0f04f599eb24d8a82cc04b2825411e1fd860b1ced0fde07683f6a08301bc2868110a01b10e424195bd225907560bc87cf07a20752805c4390a1a13b27c0c7f919353df60a6856e9eb323fc4798d109e831f4c93a430f82e60c3a72dc0ed01c64fc472d81289e0b05c4a1745718c3215c275dc14b1d5b48840df4901920215c2744c74b14ab4f2c52a4e7981660cd442892f29cab1ee48b84e238072))))) (q (q (q (ReplayFast.packedGroup 6 0x26666ff83851449261e284850f14a64c64540497d92fa0e14510497d922a0e244c3897d14f5261e331865f0cce19643288de7283a269a4bec31f00420e240078167130e0dfc4c68df912fa00841c68663063e0c6c007801d0cb2194400b89b7061208944d8821105f237824c3c7d30c62102c2e7857b0bee20649d883e313fd25f65318915132e37fc287932c92f725ec4c393351c3625f40078021003a005c4cc89b586fe27524ccc00f0042007400b837f070a26dc6428a0492fb0dfc4be497b9c36261c99a899912ee475c4bd4999879a1f3c0ba87f9122a197c33186670cb219446f38a17133226bc9e48a2d070a06941d891d9061226d24ccc9150ca2196433386630cbe298c3fc85c30f9e0f344cb8de7142e05d431381a926460db4491892512ce203c272890b133237a61f28dc0942f271c8eb8385142d261e99a8e1b122a261c4f083f7138a28ac8eb8de8a66b386c48a8a7b079e06ac48a865f0cc6199c32c86510b86489c68789971bce248c9968340a03f089416c4cb99bce271a4f1c65f0cc6199c32c8651100b379c4f141f188be07c44024abd87960f344f54a6fa5564b724ccc00f0042007400b94c4932f29ec30a89cc922b0e2448a496b81b632e248acabd14da29bc0078021003a005ca628a6314de407c4cb89cd0baa4ee499a87d70c2e157c2418627035205344e1891512d6240c9b1899914fe2a345188725079a1f3c4074999a63a29424cbc483157a175431389a31322264c2af861703524ee43eb9335135a26642f783cd118646e41c28996a03f4a5452e4a6f94c64d0c4d58a6f0c5a407c0e585d50c5a4cf280fc01d0042072c1c681b70356158c99a901f0c1e436c4c64a6f957a072c89f961b274e17dc9a6933513564d2c537534d8baa18b43e9924913fd29be4e78a6f15023734529534b890606ac313929110f221f44e188f914ca453452450db82e6436a9a1c1cb071a297430f85d50c5a158c010801d036e407c99ec7d306fe27fa4bdc38512f529c66f38a70a66b1fe4546532d94fe4c8e531850909fe380c528531d8a96380a560c40b001e00842e786211582461238dc5030e354c6e2ea91b2a633153c70153158ab6393a480c06f12012af6205800f0042372c55e946ea307069c8c19208a61b17442bd52ff8c3a4c0287ec0b11d69436686c90fc8faf1f5c31981871cbd4a5e0d3929725b94be630185fd0b65443636f86790e024434a3b52f3a8a60d02968c3b72b011cbe1e2845e8e5b1cb4322872ea58718546ff52b187861c72950c71129b50d16348834488c30a04230416382c63a3a2f6c3b52372054c2f651ed8b7247b49b1529b81fe389a90dd4ed0fe9253e0a78e3a920310e4209848308b6486c274483d8352171c20980b3029a253a2cac6270a0210e42af8617082620f4485859511d6237447c8900a4ff1c4c3c551b59cb208b480e41af8c6603b467793c9277a0be48da8605035e167c2d889c90caa1aa412782d6a36b03b467793c905f20b4416c81af236949b607b9314a4d310e49714a1b82ea286a73cc5071cf112ae47484aaa31f01048c78168a49b14e4320490188b601ac80648e3829a18642e288e3241e1f944804f078c32171c9268f7c9c5f38bc9318f06a48b259c40741d581b60752909c53924a133ee0d38cfb23cd46c62e391b09d5b02cc756520d921623fcab54f0581b6143421c817324da169274cc61f239d32e60598e98992314ec4d9445d80de1172644c61923e1321e1e48bd488b316e4209850108721162641c0fb2c2d31f60d392c11d26073a45fc7cf0ff2487c45f880e98ef46040c74c75879e10d2639d10d03c12dfe9d488f696531b2cb054ac18af62af63dc816693ff005c01081891cbd18ee0e689230b120d0222fc63b13fe117c1c4837f070a32245948c75157a31ca31dc45f0c761f4c8ab8c7693ff117c31d83e719711eae20992308c77117c1c2837f13fe0e2456085d5183a31f45bf8b2918ea31cc03985c702ea052c0c988630d821eac31d8e6319064d8c64347ab96fe2ca4639814b18fa3074039808b1cc61eaa560c9ff08be0e241c2916b0a7e05ac9d380cf19062dfc5948c731582052c9e34bd5834e16f4b0c49ff88be0dfc63a845f07122ca46488c890b8627fc22f838517aa31cc1e88f05034e2dfa782d37b02962dfa25bc3d10f9e05d43fc8309096d27fe4ff8c88991f170c99f4c8d8b86306e0ba920293ff324422f838506fe0e2460e882513fe306a642cf052779306e63a8b2918e631dc55ed43116fd27fe1bf838903624f2463a8b29158232340ba85c300da06548ce8b7f124e18548bf893918fa14448948c8488bf2af46448abd261a28046478827191a117c5ea808d87d247cc046860b2511117e647845f18ea209c646930b18ee27fc60d87e50d620f2c1f391f30e7e0bec9a087fd0f0e4cb47ff4c1b98362dfa43fc87f253d306e55e8c1b261a4be46438a0113fe32341f382fb27f24c2c2038349078d076e0ee81db0b62182c9d84d318ba218cc0be8d31275e1f8407a514b85f6378a60dc45f157a31d497c930d183630746448c8f140227fc6468c7d241a0e0c5948175229644c49098ac109fe1e9c18280570dde2f5464294190a0601fcb218c829837306c594845f070631d4647920d8f9a4832910c7cd1f5948461da91e4a3ff487c0d483b51182) (ReplayFast.packedGroup 6 0x20161bf822489e32a24278898d15120e2440249158c76273240fc72514fd20164d58a89103e0dfc5318ac113de201451885c30a2218d44cb8341124e46744918627001e008400e801702ea24544e089bd0abe10e46a8890b0f9e273a48ac5c326d20534536481f951220142e18a630a2218d42ec8a170fae265c1a08927233a24546728175240627da402c4f10c6a298c32f86630cce196432889971582207c50b88050b86144431a89970682248c687865f0cc6199c32c865102e64bc40d38cb8903f170c28883411246343c007802102d2005c04289dd02e64bc440f81a7137927764ec89af13ba01bc50a49ef8c6a045432f86630cce196432889eb09e2045450b8a3513de26ea50bc5411c0527be4f7897e942b053471c49ef93de0e244cd49ef8c2a24e4493919d031601bc560927d147113c608a84f1148527b61f38a1293d7379c51f480b8d6e483a2f3c6211c4913c68ac86630cce194431a865f0cb2379c677838914fe298c3139319139a2a3499189e9135629440d381730b8645fc21c89231a1e23cc913880d1016179c27849e18816103c2a3861f099d26c62a889b2935b170c0a592088bcf179c48545e582e6036c288941f0bc918ee30a81a70a22036ca0f95eb0c75245632f86630cce196432886351bcd075e43689a0822b2454544811512f6075a4d0c61523e125ee31a89d483af045448a81d712f62734731800f004205a4331865113561ef4536814d1ea21f94a968f4a92f7175c7318a7f104227345368a8d1c2a28c44578975870628820ebc11503ad0d960628718822b04541b28a7a8fc3102c20789a086cb0d9453189cd0fc226ac30a81a90b82102c206897b06da1c6c41184ff0a1229745468a5113be25d44d681c3245a21bc035919d08ee48242ce859f22f227a24d6c147029a3a3c536497b8c2a06a4205840f12462494687886d23d2208c5108a8d12f60ec41e281c3038a117c0a680ad2b1a29b452e89a18c4252524bdc30506f228c494f93f313d125d61db8a008fc326344e6836514c6185428889ab1bfe28841bc89fd25d628c21b2c9cd0fc20d9448a8a6312ea25ec30a85c11cca0df441189eb14a628cc94f8509255525ee4dc836492eb0df44ba93b526020e0c9ab8a6d115e28c24bace65070628c44f486150b824a7c9ce8d0f1412248c28483408fc3045453d4365822a29ec1c68a63131a1f844bd89a112ea0fe41b249a192f614442e086150682248c4d089e907964a743ef8a30934325ec55e882306fa28ca4bdc5110b82273430a83411246074c4f449759046273a3f0c5c107ca02340be8633122a003c01086670cb2194400b94b10bf206941c1837d04221f8411282fb1a6228b42ed81a107621b5c49689b113de47944f648e392ea0b3e1f494b0822b003c00e811513664d1c2a880cb11c60b3a4bad177142d238e2eb862d122a0df447189e92772285a471ca63003a005c0e580f9139a25ac4c642cf9cc6295c4df837d144e22bc1c18a0c822b298c0078021022a4e9c2a88e6302d226ac50a8a6d14a2102c28084131f1a05344e64115822a298c31389e1099a0b3c4c88993133e26744ba81a90c364ee424189ad1cc61fe44d1855f082625ea167c9e1001e133400e80cb14c60b3c0078017010a102c010801d1cc605a447189bd138225dc209806f1c99238e4718af322ca2922471c40b029a3d1c74e841301662602167c9bf148a260c037850d1cc6238c52b41158356072c1c68a63001e197c010801d268e4a647318169059e292c16e83050602093c08a89a102e629d40a689bd137e53944bb4a759d3a0a3422f4a4b859e003c0108e6302d24a649a381cb14c6102c00e8017149603e4042935b12ee25d44c1898115e6104c538c14d1e8d292e1679299001e005c2a8808902610b3e0079299268e245400e86590ca2415c06583010aa20b3c14e86d70f1d0b3e1808915001e19643288017080e1b5c044878d059e04ba515d09d211e099c81449e18816003c20680170ba6152c4f04a2582fa0ff49dd4a1782fa1f8250ad3a314b92816037922c93ff186cab649f38906140430d958d016e4a024efc549018a277a4f8c621260127860418476934b15043898c58932b1724611497d9b964e04a37497ba5a635a2266c40b001e103c00e861f236614fc2a285cb255a133438980c8922b298c4bd89a50a2225f407d8389122a003c00b89f1010a265448a838912f625f44d289f101f6003c00b808514c614444cc89e0932b26744ca807113c127c64be87d30c62176472f897b01f627c448a89d58cbe198c33386590ca2379c53f49a592fa1f4c4bd80fb07122454531865f0cc6199c20686590ca227549d889a50bb24be453889f18bb2102c007840d0d9e47bc23d49a5922a25ec07d897d14c60e244d2800f002e0214525850d00de2786a0e931493ab26943e9863113c206ac06d8173039a21ec8ce89d50e46579c4ff85b5240627ca4eac37f134a27840b981ab145627fc1e585d914ea292a4bec38512f927160d4861522fe02c41db943c936f26ac4ccc06f14a1263e7f389f11fb525f65318915071225ec4be898f134a28544e291d706fe28aa4c7ca63122a0e244bd8511144226ac4cb8dff139925f64d68a7d0a2225f44e74987835653fa4bec615133125ee1c4891514c625ec4cb897d135a263c53e89cf130e)) (q (ReplayFast.packedGroup 6 0x329a120c1e11306438a049c6e3012652348a38240941353347754a07a1fe2ea2266c4cd219e1d84869442d885a4b2c66f411385c6044a2c7ccb703e6317a272c58f09c9280e4e992928ce300ac33849bd806658824bdc43913790a06140897a940317249b444598c2e11624bbc5c712ed22fe1e688be93ef184c8ed41db87d2076a20dc037083527be2de8f7c93d719dc50149a78cfe269a4c0c25913010efe14283be86d71b9c1b547338236335a2b8c5bd0ae1123e2478732905f19ec41749e1807a50da034c79500d103ae30a80ea93b700f4a7649d98512568237bc29b1aed02a605486f692e718844b949d3a0da04524e3d1550229270e914811484432ddc11049c196ee4bf21f7c13b07dd047608e95c691e30b8c47849bf8c4e54e24dec5b926e51d1e3a395e693771884ac349b5818a4f8a4d7c5c3241126b6310959a934f00dc20e49a39d26485a4cfc3df294926762a0917293371854537499981aa08ec8d24997966205345c5431390020c4a4c8c8331321264e7b6825d1d452646154845e931300e404f812301911c1e14380ce842f085c38349838cf2444a4c0c097294125fe13582711d5510ae310842a8ab7155c99d855a92f70d1c37f497584d6117a4b5c6ed01a520d67ab8e9f1ec209c422f46ff841a082c3268009049d178e33c94768b0f19dc37f841c899b3f4c3a88fd088bb46dc2d8918a87db0ff43a580f714a907060c183151fb505461da8309079606ac0bc84350f5e178c2c340af8c3202bc0a881c0822b04544f783ed295a4c2c4ea43658f4e015a0a4c149106905a61ec82f9080d0456331865107da1f8c08a87bf081625ec3de4115939a27bc08a83ed0fc6298c0b49299273626344b5929914fe3a1c29f8a3114ba05e49674169881651bc53689cd14c60fb408a816906fa189c2af85bb14a210e451887cd02f2242c47f91f912e905a6528840b28de25fc0b484cd14b905a64a2800f004205a43f18a7f2a561acc285898114ae268c0b9836508ba2bca1b2c65f0ca20d924c0c9ab029a3d2a4bfc40b28de003c0108169081629b42098a71135525ee1a88dca92f316ec2af8627087248324bbc50d251513c67528ea304ce3a7a089c0b1022504564f7811509e229ea08ac9e922de04544f493b912d70fb4546882114fd04561f681150fc6452c471c3c1071504564f494af13d213c41f68115147a18cc2eb87e311c624562fc91ce89e313c44f449018f9a05d44854359a30a0d642bd481f8816003c01081672a6615fa278c11514860fb441191bb1519133630f91bd099906e668888f511d6186c241862708263d644e181b9094d0fb61f684f113d10fb61f689ef1512456454643ed87da207c007801d0c3e2454065801709e203e44808a890bf217dc4f7865924a2155c4b583d905f60dfc80f496b94c6003c32c8651002e1de43bd9349070a0dfc1c48213044a0214496935b12f1245648083ed1512207c30f861d0bf217dc40389ef14c6197c32c86512c361d3438b891520264d24a4f49158ca2197c38b840b0e4a299452c8a4d2692104ca4f900292030fb49d383ed103e194432f861f15124c7438b88070cb21d342788a63001e007400b80f90196240439289c714b225ac4c4490188163c7c80990051d82036c2518982903f0fb489f8a8886cb515c1b289e0900b069c0e847d787a21f3ca4892e08d43009c7e944f189e22a241f6898d001e007489f861f019645ac402811500421a8451f8a59138e2994a5780b3134e05a40a68e9c8d4320149dc8a8d022a298c3928a430baa194432f913f0c3e1c5c32c93b90e9a1f5c1ed86a1293e404a402d31d26360454531800f0042007400b925122d613fc4028977137626fc4de89c1297e52bc2dc80d512022642402d16b001e007498d80cb263a04542058805146e25fc51a92d51471201692884ff22d6175498e931b14c6003c33180210ca2005ca5791ab010a05a41c287c50fea1ac44d58805029605345084805900a260c4c0955915e520164cc8e3887db0fb453d46a18cb2005c179822529c513c608a8cef14850fb608a8a4307da33bc4bd83ed09e22a24531800f0042007400b93190d42276c4ec85bf0e36249c8ce89b507120e144c989d3191e26ba350ca63022a2a2427883ed2632291c3509319103e16fc4028a370e36249c8ce8389133626ec4d68385140d20162df89150e36248c479946901aa0c141ec82d90cb2005c40249158b7e265a40fca450c26207a350d319148e298c391891513b61a844ec4915a632245452285bf148e265e31a8389070a265c4df899f141a0d04493919d135924563919319148e298c30986a1103f0e241c2899d14120db4493919d135a26f21f6c4f115120454531801d002e26341f680f9103e27ac3918a63122a27a24f5c9e91486297430983d905f60b5c1c28245144228044e683b91a5d278e49788590221207e31a81150cbe198c33386590ca227ac31a8559002e007407c8a63131a197c32c91590e9a207c06d89e2903f144431a865f0cc6199c32c86511e6e379c40f8a8087db2a242788a5d13de52bc4d58a63131a1444309836d1246249c479919d07da28c41c28a21191e27324f7c115148527762ec847a87db18cc531898d0a2218d400780170fae0fb470f85d901aa15540428e4f1332267ca34899c939f0e141d4837f0631) (q (ReplayFast.packedGroup 6 0x52c0b989772362218c4368a730e9635021fdc3fb09b2045439f84ff015e0ed40ca814b10221ff430385f70c7e359453c850b0a26141468f8af91a6e13bc6a986190b7a10846b386c706fe176467087f506121e8c9ca44ef935a31642bc80c524c10fee0ca83fb09db1d2c6a2443b94e621bc8ce933f06fe3382210c5bd035248421fdc4ff0bee18fa0e7c1a9076a2c0c8f28af2832b02bc0ca873f0e96170c0a588150ffe0feca178cf51a0a143c0e743fb8ffe182c0b8817303be303c5f88747258507361bf8ccc832b1ffc0e6817107f60654a178a4087f705c43ff942f1485065606a819509de1cf40b886150ff61ffc3a183fb258610ec9778c3c87f705c42cf87ff07f650bc56985271a090fee06a87ff0bee1e94290851b285e33b46788421087906560b887fb0ffe04540ca83fb0e8e1e942768cf515e22984a18917b0b1a3352276c19502e20fec3a384ff022a1424281942f0ff61ffc5208ad31a0a33b4678917b09d70c1459443fb8b86052c0e7d1a122fd073606a87230ffe182c27981cf22fe4b0c491892719ea343c479919d09da13ac64785910bd633340e683fb17e1073e08a81cf0ff6181c2fb84ff0e8e28744c58af115fe45ec284850315be4ccc5754a1d8e8e13fc08a80d50ff61ffc3d28a1d148233d48bd83050a12140c6768b2919e1287606a87470f4a13fc08a87fb2862287466a8a2f060a1424281917b199e2ca46694a1d81aa1d1c3d28115102220543fd95bf22f6163630a91e910d606a427f86250c161fdc18283fb285e16340b988cd1802120c2848bff16522fe23d2c6150ffe182c68291e9035250c44358ce51a1e0fecab98c0e8e8f1ffc2878cf5286233541bf8705904e352a279c1cf10221ffc39e84f325f210ec3829431285e05cc3d280ef181e209c3a347a595fe14844138adf0bb22c0a3a3cbe706fe304a382cd050a4233b42ec8649904e342221dc0d522fe4b0c4918ad31a1e03bc92d8bf0839f03543a581958e461fec30385f7022a065427f85230a2214742938d491a2e2984696933322f506562e1814b0ffe45fc9618923124e33d4479919d09da16440c840af8ffe182c3fb8631193628745c481a907ce06545f094b127722cbc65d8615039e2b1465187df030e077c06a8cd70e461d1c653837f198a337c657851122fe248c49288f3137e21b436084ed09d610dc21d84850e0a32cc057857113de1e943d3864899bf2e241f3819517c2073c651860b29622cbc9dc8cbb158a061c0ef8cd70e8e329c1bf8cc50c0e07f49cb47478e46035450f8a210ffe326c2fb806f1752148c491892f138a23cc42c845f20164fdc0888caf195602b43a384ef0e2a490266bd5e719473254562860b29622cbc9dc8cbb0c2a0fb4657851104774bac61541cf8c1606549e48be0832b0f9c5c487ff1936181c2fb8195194e08ec6518b2f02e6171c0e78c9507962e2c65d899b0a4214246608caf2bba1cf465cc5ad1039073e3fb85f729fa1c8c0e78cbb1cc64f0c9d1863f196632bc65584ff0371073e3ef9341039d328e0ca8ca70ffe326c5c48a1f0bee473c65d85bf06fa0e2464a8cc502f20f2c413899b198213fc28a8a03195508ee0ca8ca717121ffc64d85f7158a08ec8e78cbb1752148c4918d0f253e32543ef9303253a32ba11dc195194e2cbc562823b190b3c14657423ba6061f4c3ef838a832b1ffc64d8b8903521fdc2fb81950a7e174c5e591cf195618e45628b2f0c36436ca05419599761ffc64d8195079632541fc81cf86fe30220cac7ff19362e2465d81cf07ce065411d8abd85e6101a11dcac5171218540d4845f076e02c40e28ef510d6033cb0895e9195d06563ff8c9b032a117c1db8fe6832b287c51087ff19361fec2fb8c85165e1c340b985c30f5e2f5443d8d0f1336051c659919d124613fc74785cd032a32ac60c806b0e361b1c8b38cae839f2e2430a83e70ffe326c0d48a1f14421fec3fb85f707620f1c0e78ac505fe3214597870d02e6170c366895910f2266c659814710da475427f85cd1d1e07141cc8c19231202b411d8a130d8e4a0c5388abd0e720a8a642c3890091073e3ff8c9b0352181c30185f7190a1c3494f8805039e2cbc64a80db02e2176c3ef923b195d321630a88791a1e21b44919217038a4b0465580ad028e3a3c659930709fe149c26987131981308e65d8c099982209c6624ba98c2a24e25c5d13f07152dde36f8728966301546324a5794ae41ea55ec7fb0bee45eca7c878e9503172c60c4a7d8ba2306253ac5f70c7929c65a786912c7129be67283971a09299614f938708bd298e1508ad908bd21fe43f88c094b339b411890be94af08dc80e4a538ace3022524c78716f11d5e3ab86df09461c0a2b1c1ed0aca158c5244a4d9bae08d47064a4b949608d41198d92949735ec11c8ddc94931bb49054a478c06553a522c3832a0528fe1b894aa947b00f4b244a398d3658ca35ec67304561a6c35e4a358d3e28d251bc68508ed19c622a867094230d2c5084a358aca158c34092f494670a8c22f46018082328a217c6010ac217cc956842e8a53165ca7d43a788320e9c2944a2784aa3bf250bca17144e3b641318ee6944f09e41329088942f3bbc84982612181285650a826904e2095c8164a15942a3b3c1298ee0942b09641358ec494231a242c54a0d8b72474a4c1ccb30826) (ReplayFast.packedGroup 6 0x398c0b6498f904a339243fc3a524aa0eaa1c8c391156a146c55743918a4e1474627438f931e0e3c43f83911f75387e633882118d535ee6bd8c2a9c3745a48ac838a9c2b02bc9244915922a52c2706c7d3015e2062701cc6718e331c46374dff8b06318a6fcc58318bd37861c1808a902b181c40a84fc86230c443d04ddd8c42173c8c249a393464b826c9c389163535ee5be8c3d18c630bca188d7787122c8a6a8c621259125be27a84f70e4603544b7880e90cb053443291c29a6b0c14acb4d31816234d2244c4892449278e4f193069a5f0f94a584cfb8b0a05cc92c4ce38ffe0eba66fca15207a424c12e8eee99af50441054ccb834e50a2651c0a719c52f2e841907497173e547cf835f1f3502962d180a4950351bc8a8893e94fb44d49b14a718cee00c420c4a6f8ce608dc88942498c960922530c0271d7e3f1c12e8fa694af173c2d94a378d0e1b4a23bc5d908ed0a6608a93eb0e99056e346829902b528763dd9188935f0be409847fba7fe05aa3dbc7fb0ffa1edc9f749ad8ed21d4c7ea4945946e1b6243fc38f1fb1207e0f581ed05a520463fd87fd22f64fba3d2c3cb0d991d1e00392768e87052c7e2465b999629c22f0ca571cc1163611b8f9c8b1333744d044ef801249ba0efc50907d506561bf8ce4815f065405781df161e16245e084ef02d61f045db814f0f523d42277c19509de16245e083e71cc62eec3ef882726822efa2c4c37f09df0f9c0ca81df161e1ffc5cd80af0ff6182c18b8b9102ea0c24277858902d62edc0a78f7f07962dc45be93b9279248dc5dd8aa525da2efa2c4c7ff17362e442c6858916e11636184937c8b13272c4e68a1316fa1fec30593b927922eec55289f7175e25cc3db44ef83be0e2a276d5ab09d61e1a1fdc65b1775077e0ca83890c160b3c5b880af0ffe0df45e08b9b273a2e420cac60b09da0b3c2768195015e0fec3ff87f70bee579c8e7838903bd0fee1f380af0ffe0fec5f889e913ce13b40ca87fb0ffa17dc5098c1306fa0c5c5f388af180a174453e816127de56ac4138c0f09d61e1c180845f078e082cb1d8bce89d71a14341918487f713b40ca80af2bce0f9c50986150ffe181c3fb84ef10d621b468789250b120d0427f881d0b5a13d41fd85110a121c6c2878607103a16b427a81150ffa1ffc3fb858d039e29045698ced19e213ac682458d8c0e20742d684f5022a1ff45178acb199e334c67284eb89d64fba2c4c5890b824b7468483cb19cd13be50987fb0ffe1fdc2fb84ef07620ee455e845e89df069c9608a73028e29f46ae8cf9072e3362276c58d09de13b40ca80af0bc2170c0a587ff07920f8c3d787428bc3284c0a587ff2bce1784413874302e626bca17919d1a0a21bc96083b129b11d0e5f886c7a8622f9a2c6c4ef015e13b40a581950ffe163467f8c0b02a2579c67045e182963424609815119cd16360ca95e70bee2e2a277c19509dd142e66a8511159513b60ca80af09da2c5c277c3e90c164a2440e44ed8ffe2d143fb95e7166e073e1e5887f237106560ca81cf09da2d742778b650e7e4f42277c0af032a1ffc2768b45102a1fec305837f062e2cdc9eb8b2326fa2c5c39f93c916c22a5c17281db05763f2a276c389102a182ca5881cf015e1ffc3fb837d03be13b45f38ce7199a0ed4413873f14dd13b63fb87ff015e073c40a860b29620df40ef84ed1a12209c39f8d0489db1fdc3ff80af039e205430594b106fa077c3fd831706124df460988270e7e303a0efccff1816359c0ef8ce089cf350439e8d588877594c60943fb99ea352c66a8c0103bf0ed41cb41cf8bee44fc2fb87fb015e06548e783fb16ca1ffc5a281a9076a077c0e78a9687f7051c0a98a8116b1077e8e78e6317962d644a291e4839f17dc8e7819510224f745b0930316aa1ffc5a281a9015e0ed49dc8b170e4628ec289886b19f629cc0df8b5116b202b42e584ee832b073c3ff819519fe4ee45f880af0bee077c1fd837f1a110fee90a8e6319f1077e0c58b8a839f06540e783fb015e077c53c8a7b03520ed440887230ff61fdc98187b71a8a1b1c69b89731aa616f421d41df832a073c1fd81a9015e0ed40a588110e46181c6b385c923ca354c0ef8af909da302c904886110c64c0c479886d1a8a47a40df85e101d602b427389ad0872347a277c8110ff6181c2fb8631183213bcad5850b096a1352276caf90c164f220efc1cf032a13b40e781950352359c2e480af076a47946a983fb0296062c40a87230c161fdc363858d1a6e302c3a1859f0b9a077c68f80d500de402c8fd818c8e87204440a87230ff6181c30185f70c62306427795ab0852135405693f1037e059c435813b223e23cc2d980d524d51b1e0d4861b137e21ac8f4458d82e606a4af588fb10d617848f4450b8c96180c2fb93ff230a004c09d842525b513be2fb940f103e20443fd87bf23264ffc353813b25f1073e73181ce88430dfc66a41cf8bee073c5e5818b02d60fec0d480af076a052c39187f70c7e44fc9d185510a761f0436c84ef1ea2142c7a589290d6635720e7c3fb015e17dc31f913f0c7a4edc21081cf0b7a2bca210c1a9076a052c39187f7084213bc29f85330a1635046028cfb1a65142e30c85bd23ca29cc6a58d3b09e726fc43544ef83520ed468c8d250b7a4792210c1a9076a171c2108c0523ca304a210c1a9076a)))) (q (q (ReplayFast.packedGroup 6 0x4674493917f2792138457985111a812c2e05881be89cf3f145888b531ac233e427385e59ab2209c6ae44e78e9e0f04a6f83dd080e1c8c39e830515e62c2c3918c050bca139a5a9cfc5070a2c466b08fc707152c2e5858b110c762d4a7e3d15919f13f164038823180a56549b38cd91aba2edc5ac92dd10f646747dfcc8f1f7b0e146594fbb8f9e0f448be84349f6714444e24d31925e21646984f9f85f64eaa7bfc3e91efb0e1470640a58ffe02921fad32924cd02960d8863307ea49e40529110955f2abc6354f6198ce1bf46284ecd9ec23df482782791d993df613a82771df53d86787905b04e643ba405c5c700e6202a7aac6fd2a013d3e6e584bd0e4128f69b58a3d02553d1618c83209e6f010cb224ee1825e00e4096493d87e21d049fa40ef8e8203bc29e84f9127a1824b1543ad8bf20eb2768ced11dc2099c1348f009dc342448624ed1a0aa40fc1368ed09db73f247d582531fad374e7ab8331207d28ae5158dd304b63b6a6e9cee12099292e5258dd29d3f0ccc85b41fb9d3e07ec7ab4ec99d9240c413890449e3f193c9034f1b876a10d2779cf1306563bca77ac2251ddf001c00880d08cdf19bc3f28b309ddb166c2ce86ae9b2f103c6cb4eebab6e4192771ccdf05a53b86515825520713b6e84e825321793b667698ed79dae096c1338fb89daf3e6412a8f969da73e747de82531f9913d6206840f09ea0452767c45f15b32b647678ed304aa09bc8164ed3a07a098c8114ecf95b24e2c13a90a4942f285c22f4765813e1d92763c09f049d3b163a084f49d831ce422f4e87813e2862506c6171419399666f878a9c9707b466f4e318b9256ea715c78b0d3e1e3a714d0172032095480e4dc39b86419412990669b87099c12d90629b2f10344d681149aff052c1e787ae99bf1d0408a8d96996b069c0b98cdd1bbd32c600d8d7e98b7189c24181a90ff2233260ec6272a7d2f1e28a899a97734e0c5dc8f0104ae428a5dcc26d04aa3b8a5bbcb77045e08b47184b779c5208e476b4a279c563b4c1188eec942f285c5bb8bb904ae289a5dccb77214209b47704b7784de09c412c8eda9683006400580d087e70fcc7ab4b2b940e117a51cc5a708e9211e423820b142b00f409449ad8a7a13da0a8c14b02a125fe2a7920092eb3f4c0139447135924663a2809f0e71081e0a98619040e47e2462c15302962d0244dc0f5030921a665a882519611dbe79f82531e791d16013875b0e8a3f4a3b2c03901a11d6e0138fc68e8b094c7d347398e7225fc7d382691d7d1ce67cc95c51d61118650a84608e3753bc43747159eda09c47504707a12a3b8c13890aa8dc71b8c12b82651ef11b8e75182591d511a4e1e786cc8cfb0534916465d80723642230ccdf08c209dc5dc44619d8e097c76c441b829a2caa0a1c00b028621a21f9c09d04b23d821f7c82519310c5e00c800b01910c36ac6912f0e3508fe0049086847b027c71e42018076059a0fdc2571ea9079618b83150cba006412740a784be3de204ecf711eda09ac7aa407f8e824c5a019c3c308bd000e8ac83dd26160fcc3a28fcf0066000c03f8ff9013a3fec1358271004e09bc7cf8eb71fce010c2308bc71ffd0276019800304a20f743a28fcf26161c7404e8f9f077e3efc12a82571fce3adc1e0936a813b370c3ff863104ce094c1348fe71f7e3adc1cf885c80ff3f3c03f8d8f1ff501fe128826b04e209bc7cf8eb71fce1a1c02183c1042500ce1ee87451f9e0fcc98591590ffe0e347328fb303d600cc7fc86d90da6363ca9684490d0e1a143418ffb1f3e02747fa8fff04d60c3411982011f7e392c7a2824b294a017403f83ef004500ce1ee83f322b21d147e7930b1cca3ecc11c8e4b00ba45a4112400387ba1d147e783f326164564403838d014e3fe40018fbf048a09340fd8ffb077e3e7c0198883110a217c45081e505d21d6c7fe41fb8eca0ba4451889f22a624640f28ffd0d322dda0f2c2c1058e3ecc51c8f1a8007000c8a440a787ba07ec7fa87451f9e0fcc9859159071a029c7df80031106079451b8f9e83f70fcc985915903f61a1436941fb87ba1d147e7930b071a3fe40538fbf0006227c17382e901f61d6c3b78765013a3ff47fb8ffb0d2612ec39c40a7848a117a019c1e11fea029c7fc867303f6444c18f80331e8a12d47ff867d065255d47f340a783c23fd434286d10e323fec23685e31c95000e42f84d7047a587c11f80031e36191437182191ffa0b347d9409d87ba3e7c3a28fcf07e64c2c8ac87ff071a029c7df8253061a3fe411a8673183a0f0c9a4829f1fce0a849fe809d0836079433e81fb1fea3ffc18f84c929ed106e441888509ae228411f82e90dba1dbc38b84c31fed027660e868b0d121c547fa8fff013a3d14507856b18ce316c359841a861b094c36c86d31b1e1a14224866b1ff63fd418680371136221c88494790832392c24d95191fed029e1ee87451f9e0fcc9859159048a09340538ff91b1e25d47fd40a787ba370c3ff8631046a231460e8eb704ce09ac7f38ffb0e0e029c42e4745a2b20f748ab94df26160bcc3a282b1056e117c7df8fb3004e3fec38e904906d63e7c7fc825d04563adc6ff84cb29ad3996113822f1f3e28dc7fc43f38e921f741f94e5f82e6170c4cd4e4d956a2aec4128ab28ea33d347a787511e95313e4128aba955f319c3598c4882db) (q (ReplayFast.packedGroup 6 0x202c039834311c902965db80a50712035c0b48fff02d218d47fb80d682d305a40528d53136614e42a880a501ae52bc6028af3192634cc06b914b0762255c6a04169814a0e240b490168bcb55e409744e18dfa117a0b4cd5301ae535c1ee94df02d2138420382b127f913866498d3315e6035c1e192b109c105a606b93a702d2035c6498d3307864ac420286d91ab2357422f8c5d2a263d52270c45f1102320a06bc0a50712179406b84e1011a3f1a2f2c0a509c234bc2fc91cf1aa5138667c80d7014a324c69985e5253226cc2a8853915e613846028d611a32350496c92732b05179605285e51aae354a3e4c53d29cd179606b84e1814a47cc0ecc383015d035e05280d70f9207649dc84e083b31794b2581d88bcb17946a940d7814a035c3e4c389100e405a06bc0a5192634cc06b8d59180a358467c83890c56473c1f38d5d0bee492440d88190b5e336439187c91a8205e41e592cf15e64e9c68c86d92a2634442e284391c3a4a322d7c3e719ed13861c4901681af035c05241d996b6355206bd0031aa502965db8b59014a138406b85af03620f6c0ec859f0c82154441648558e221b2c3c745af8b5e20b66498d3315e602cc27080d7014a4a648a583c3019e282c41647339a1e496a2dac0071c4116be27082fb01ae02946498d330c3615448a5864107620f0c2da8c0508be069c0b980b7038a21ac4378d0f233a53d492d44e19ab2324c43e885501ae029448783c307b644742d7859f030645bca5f81b109c24d2412282f30bee0e9443f913f0c720cf42ab829f05421ccca0a965e921f2bcc69980b317d521f606b8cef10a912ae059861b09060cd4255485596b235646498d3310fa2bcc42a80a5180a34640b985d3259e350446dc5330c81215643e8af300de324c69980b301ae35646028e791a82236c80b837f070a3174172885491b71d2ca6f487d814a21f49d38d1890fb029406b8c931a660f6417c840710fa0ec41e083c32562405c0b5845f24a214ec6a088811e9a27cc0a581a717b5220637e8d5890fb0f7420383c11c3520b60458e26882b21f442b811082930f9407b938e81b30ed463a40d7992634cc30d80a50c6a22049dc8a6714d62d6467c8d610352357c4ca874f253234642e389bf15e602cc28c806f11b614e46a0890f24622954428886b082a20b482091e712e2035c06c814894ab4ee46af81a91ac2186c48788dd23ea31724dfd1bd0bf24f224cad3b91ac2072c80f913f0bf245dc7fa490f8c52120c4df88cd101a37a246dd21d1c46393a440cc931a66186c0528a6916b233e460281731102236cb0d8af3132a3504957890e932b05cc24190db0a0e23ec3fb8d5f0e46121a46dc1730c3635742e488db15e626546a092af1ac24a4443d919d296a31724cacd5d01b6265462e48dba37a15449d385f50bee190468c859b11b635049578d610f9625ba46dc62b090610e42808dc723e635846af87cb2a4522066498d3311b62202487cd61079e4a5c0a58fbc91b7186c1bf8cdb10f221b48f48fbc910335646028173192634cc80b8d5d0b92220457992cf1a821d2c1f388db14aa346406a806f2b3922066ae90171ab2324c69993a71a32145c35988811a8214ec36c900891033014315843907ce0f8c66c8cdb0f9a0f2c4408dc1121d26fe28389be97d71c74067954908bd2c46a2f8dda94d3069c0d48bea814b2edc5ac8a69192634cc3118d53162202947e38cef15e61614493919d1faa3efc66c4b119aa6170c7fd8c931a66186c534838d1fb23ffc6028cd9034e0e145888fbb19653ffe9858fc69fb3354c7ec8a689ff729a47fbcd530bca45645ad4559a9a615621d4c6070c120ea2534cbb719f2354c534838506fe3fda534cbb719f2404c6a98ff71aa6404c6498d330c362d6466c8a6915e614747fd4a698bca3f1c1828a6922fe248c4928d0f10da336c7fe83e91ffd29a65348a6d0a2a140c68c86ef1a81404e6a983791c2a3f1a7fec1a92ba1324e24a8ffd19263a646a94c9396b2324c9a392952026407a814c3e5271d407e60293b9202d404e64993a315e6187c31f852d0a7e404c68c501987ce3df280bcd5d1ab220846b050139e0a35024b7c1ab0ff20f3c4b74c93892a3ff46a9485582e601bc292811710a22154687919d25ba46c40a58c92928b035492d447d928a11f2408c8112951402e0df9005a3fa045a7fecbb709cf139c7fe9003871217927fec3831aae356e05791f29aaf0e247e34cdb99b24a7c602486983524b42273c4e71a6621a46ad8d3309ce21a41fc8fd490d33ff443483e71efa17925abc3cb1cbd21a67fe8b571aae21a44c78cda9ffb0bec7fe91f307ce2d6453480af140613fc2a48af3138a3ffe22f83c5080d3ff65ac8fc71ffa33626afc7f91ac1356e1bf85e487c71f7c1f1881906f202ba6abcd57104e20946af4d579ab6208c6ab4ffda8623ef2434d431070a21a25add5fb1ac12d5e5ad882516ad3fee9758c5c9fef3fdc6594ff98e2645ca7fbccd928622d627faccd923ae3ef27f3c0af090d139e2738cf894471c245114fdb89fa0452273cfdb09cd031e06395b89fb70e247e3930b0bc92ca62a08b2889cf33e42738fd9a2d23f561bf8fc79ac2208c6ae42f5818a0bd27e2c0bf24312d4eb268c6889cf139c5a98cf9237635825a9c8231aba33e466c81b1070a2edc5ac8cb3191e) (ReplayFast.packedGroup 6 0x24ec41f885f114a56dc84e901d057e3c8a09ac251223a298c01482411106222c442885f107e2284adb909d1e6601d415f907c80eb19e43f44051923e014412880752066430486184cd221901d688e8a4900a3298c4c8809f21b61e2c0288075228e42f486090c30eaa454203ac99104a201d485e90332182430c3aa910c80eb014c88e82eb21ea43b4829810f0052178c44488d9108627ac03a90e5089204d2175d5b7111e217c442889f05d6043c82685e321d501464c890db0f16298c04f9147217a40cc86090c320ce1d54028825122a303445d58045093642ea028c029217a178c44488d9108627ac85d813508920afc7938051020a01d28a7c78b223a2de28a4c10f02063cb28a3d11d1322436c3c58b78912b0a3c8958894a28743d41359052a1b7436c8a1891f912a3f32448c69d058652344489034912b3fbc22f826b1f391cb622f8a63228e43d4adb8895123e1cb4161880d2069451e135905321431b7c8505143851e3f34895c251225e1da4895512fa1ea4144adb8029118e0902895c2512256414c8a795b6a257094401482411106217cadb8ff0a1b7436c89590c121861d4c5bc512ba23a436c5bc50fba1f6407288ec7690ebe43d286dcf9d21b63f34889c45f04d63fba87dd06704d641f286dd0db21f543fe0148241111620fc799810321764304861867f29353cce7958f271e663cc433f87e8a1f709443a7828f21f640cc828904b20a61b7c33b884aa1f700a487d8241110a228484e90c1221a430a87dcf2b1e4e1e440f050db94c60afc7d842db88060b6a5a3c38901151f6e34081ed00ba529415f8039190206d4110418180ba428c35294a5010e020c2328473030216cc5a387db1cc9434e0cf944aa147017485150cfa3c2133a85bc2cb053142ae0928295019d42962338e368abb1e0c238855ca14700e409194b8a14356dcae1872aa13b040c17550958d1a0a441de455d824e1572849c68b251d424605a8baa959b1fb44e445958b7216522d8c6c114190ff61fe873f0b6118de39e863691b7174c46d4aad959a01cc5564e698e223e7a588ce690c1903763e980dd1621423e5fc84131809421e5df845f0dfa2eba270cd6509c234da841c66d18c93ae605890fa93f33a7475c856b1d850fce79f8f3904d63d32053c64f13f102761f9809d04a6029a83ac3172b5141b60138feea0c7122c8858a190751415e1348f9ca0ab09a47ad42779fde09dc7ce5049808200ec69a504584a20f1a567cacf12ca082a820c1f305be3e62816cb610dfa2d4280fd34516c931666e38c589d2b3a5492d501786060314ac25013828e05348b880a4a01b053453e5005960e0c1cb0d93a71a9e35c46e68d28a007467499f4fff8f460ce27fdc3e5080d3fde3d48d729feb32d40524fe99cda42f422890ba9fb739b407e8f269fb317e49d747298432570c3944fd78d72346a7ead45b2b593f1e067862128553efe27586d296ff54ec5bf8d109f7b186430d8d3297d705345f54a058352281266dd16907152c960378071164929c6037807116351cae34e872a892313d4248493d81ee24f20d7c3e5035d0cd62838334850f103466d423d850e08f2537c02914dd25ae2518a70862320041884289851225aa4f7c61913dd27ae01589ea9b8f17446e3428f808a0a3a247c535091d1cc639b87310e7a04543344fbb8a02403244cc3cb1131350e2b48d428867192c21949018b9224020dcc501037106be1fb81ae887b14dc21e4e338d6a2aba5fdce3317f6040c94d43579d1e0d5c2bc4e5ba35a25f26abc3fd0f6d03d61fe873f27f203d42d8411780de143408b40ed81da355c72d4ead86923ab2368c4eb0da13b3e0b2842a9d5b0d2c49f495f9272257a62cc5411cee316273cc5091a4939de2468e8f083e15040ae807a99b719443318cda9c9f14744e2415f87fa1cfc07685b081eb05940af80f49c4710342078fda8f6f1edc8e64e1b8fa6386c3dc87b11c45389e37d84a49c471f4c05793109c433f2c7eb83291f31387608a853d09e9386e2e787b50d921fd26f4d5a72581376e2df85211335371e0b0842a9b8322f490f4d6182963ab2514c56112e618843788a288fab1f548cd86f124bd109e213857e936b15f41a689b4895b104425643eb8a2a0faa6afc4f7022925968d68964884b10942bf4d5783d607b41684d558a86583a5f5c61917d5354e05992e49a83054c68cc7251eb133de08a93ec8c4f189c95e4bef834e06a45f74cdd8faa1f4495042f58e260bd253ec0b314f9336e66f840f2642045213bc2771d6933664ef845e992716e42098153225a494c2b74a7d94fa06fa0c6c18d00da30ba641c153029a2cb25ecd00510d12f5e5eb8bd8920f063c0858dde87e306c41f88906932f054c4cb4c5d8d6e49a25f5d14326c52f6e3e7862925c205e456d4b5b815e39da5acc4390a0248ba535c257038929a630c91c322b627ba533c50f226129567a18fe90ad63fca417d12b0e2d20567f48f43105e3fca31bc815102d16c640e881b0b6218da255c507095528ee01c889d019512ce25984c10c190a861508f37054928ce1508ece93e711845194995924a21b4700490f8a122fe2472c15312f5121e8c98486910328ec96f487d99ea33b47ac8cf0905b05cc0d3814d0c3233740e1480b89ca5542211c0f722550d0e21181b482d3172403791ea81af))) (q (ReplayFast.packedGroup 6 0x243629d925091ab1d5c5528b7d05ca2efa3abc545004a1d3c3ab80fb16fa236416282a50086223412882ed113e135c46a878f0246046c203844d05961cb246ac02511b20b1446a48d9858a298a46ac2a511270e1479b48898022002404442a1870a0a823abc0250a8a2a945be8757070a22243bc8f372c8e00b23abca6311260b044ce87569127298c4c882c1013e4f540284545804a224c2a2883f11971fa45df48998d7a02922a2c893004a22645be92990a8a2222463ce150715226639f949c805b18dc01644eb8c4213aa449ca63058a0092351c1ed0d4522464488227045e413a448d01d046a41ea446c3850415222e83c849b20ed0b1616284069113101c165869890970f341e88bec90871da43b890ea907f1a1c4aa47e98ed21db48774757968e01423aacef701fe3caa395c38504211ca6836845e8dc319e459846af87aa413a351c73d022a0b14408469d8d4603fc34e46a39df608bc76a469d9e5e08bc79246999fda08bc7d8465b8dc2212a31bc10f02123be22a2c69f0d0e1b5a283cf231e520c9c78a44a3a29239f40838e3482331a6478c4025823243048618753004a2efa1b8c03d1b0504e61a7865a804b046486090c30dbe1d4c012878b0f0e128c09c8385169e42ea09cc6870fde547409c90c51eee0dc477344a3804a1e1c343878b03d2128c2a2852f0a0d128e3c3878b0232430401290a5217604e477384a3175d04e614790bb0d0e54747bb80350cee010c79b94ed067a431409c90ac8b0f1a7439441198eaa0464012878b0f0e15243438587154a1fbc3f9951d070a0e242be8b892c8e3cdc58780a50922253a2c3c0250f0e1a1c08c878b0a5e15140f48507822a141a29ac823182d12160bc8898823304643f441818b36167435792fa823344745df80250232591c3c581810aa2101c1c283e7293906062388de082331d540c080250d0e04643c5854f1c3a154471b853507122c3c5d7951d0fde1fcc1c284850afe2e240a780a48a6b1a1c0f48507a93a0f9c40844d9890a15ac87344859f0e3a942518f82830344740c0848508ce1e2c5df44858302112408c82a5223a141c248848509b21b3c57f44d9804a1a1c08c911d03d214d43698ab50d4a136229ac78b0a9614d454f81151021121615e8586830300943438119054a38dca8e81810fde1fcc1bf83850afe591400394ab090a18dc2c3c4d9153112160bf82c3080d060601286872a3a38dc08c82a503d21b6436b923d0f16195c32c86a30d4a060424285551b962bcc987883b0c6e08b454c44858a72121441f84d91c5a3a0473d84a315ca2ba44118aec89b308b476a907d20ee128c54e41819c6e44740c084d90aaa372c98784911c5a3a047418e7b1c763a1436f8371894600c42b5858683030dc47168e811d06060473d8e610dbe19dc39589470ead20fe55b8abb10462aca41dd08120ee15ac7b34637ab2239ea283ce2d1d023a0c0c08e7b12d61b7c251867711a912460848eb4890b20441618636805b38b4086802c86e3042477f8efd21423b520bfc17f1c5a03fc71a42a5854a285a0c0ccf31c5905fe08181091d35046688e883b06e200942a9828302fe0464a53848505a905fe1b880250aa6591c04782830d0e010c88e81e90196505451d801908e212443c58bb115422eac28382d51c120602043c087011617740bf4371a23a0dc441dc787177d1fa63c38755a23a2efa1b8c371004a447452f8bbf004a010c3c5811b2c8a0b543c5854f004a1a1c35283850dad0dc601280432aca0dc4065809b05a91cb611c822d20f504e62b581388e4f2bd457e882316011c0e6b694851ae11b760878fea8d8b295450546bd9c3238142b58da88bc7399c7418e6105d2228c44f915309ae1b121b8c025008644742f180cf0196004400c801d01360dc43c386bd0d322a821b8d4ab06e2270235ece3504723cba34cc1031c91178e01280432aca4474065801101362de43c38485947e0b5a229c6a50fe62b32226ce671d02260471a43d584d643ba012c02514c6088c1b0c32d1f3901d603a8e590472413a03ac235046639fa028d1b50466089c73040259f9a453c88e8991004a125425e805121ea414c8a190e50cf20784446888a80a326440288a6300ea09441b089891cb10d86128899114c609ac4c48e80848319fc01b84192bda1af203ac991004a12f424a911d00ea414482586df0cee20ec3814075804a44740288b79092a264425e8241223a1e1c2a090a322c23ec41b080750f2224ec0f0885f29163caa120ce811cf631cc03a402580a2264401281231c91009688e805114c6264404f83d504a2032c0128039008a39643c8824087ab117ca78803907a739641358e80871b1a6434e907a86c33cc4871948b118e0782028cfcd229e01447e642eb8cf251cc2f14051a23a01444c884bd092a0bac1b091131e46040c54c854916f10d8622f9143223a13fc531836120a20afc36f889120390d8622f9143223a298c014826b1c263844871867f057e41f4adb872d111e234c20c844d08a656dc44988cb01aa117c4c8809f0586224481a86dd090a1c9c1279265071a23dc1ea83d302f20d8448642eba23a01444c884bd092a0944062813521ea414c2f188831116217c41f946d099a41fc17590ff15311336029821885d70afc531413584a24474531813520a2412c36f86770e06) (q (ReplayFast.packedGroup 6 0x101c161812880531d3c07d8d7504a20bc445191530d0e1e2c014854f00a61b5c34b8218806f00dc35e80a91c92124455c403780021a1ca8e86bd0152049c15080431e6e53b419e8383006e043e4fe95d7119d00de0548d750506010c3a781270f1600a416a828f0136032c2a084c10b021b12014cd7504a20a0c2f140018152049c7e68029000219dc4c888950f15000607d8a630e9e3a0472c83d30cf20bc41dd88a3000200dc8a98e7b290e1a1474186a3119d00a609380a91f9a2644531809f1c9204d40148779021e43aa014d051005200943c590f5051e56dc871912f111e19fc128888511a6033c93881ff092a3e1c0a989a6826b1d3c09a82eb0ef2191413584cc85d7014c3a7855d065a117c8a18587206904d64c88a63013e032c0648251026a1de41754645a09a043e0878ab8899b19e43c8947685d71d3c7ce86dd0ce904d6128849513221d3c3c5828f026a414c872910f05d651dc322888310be133233bc73f119d161e36f880d0b0d19d6014924a8abb2644531809f0f160cb40678a190a82532a196c991008a44aa054c1270aba419c34c867501520cb410bc3852c8d02a62ae907d0cea02a409386d92a3211b44459077042e1a1cb2389db2a3a0cf48408f67128641c210bd07d0cee1b6422490670ed243ec80e8037042e10622aec1270aba1a647e6455d8cea02a4093855d2c8e0e1434382a1107e54b4381870187ce506a043c7ed0fe647bc91a80868df3094406446758fba3ec2323ca59045e08b473f44d9a8361c0a235c753218502a60548fb0854f32ac0a58b508153049c7e6822f1fda1f742ae9647070a15743ee9647067a0c7c2a982510d0e54744ed803d024e02a47e683830df23fbc07d874f024e009415384ff0a921de4235840707920bb41f288a31142254c49084d917fe2d4472f8d3689b3439c33a87010c8e1b7c3d684d921c90a9e1508e2b0f16246cac582a71a7634dc52e88232bae34fa37cc55d0fba02a40938fcd13b61a1c2a9951d04a203ec3a78123018a38ac5cf86d705da11244519109102905160a291dc8d7b049c7e640a99f620cb409380a909a200f435e822f13b60e141c48b4f2c8a022c04190e121e617643a3891f1f091af6268803d13b60e141c490c5169e022c04190bb0bb21d1c4a344d189a208bc1168e7f0d0e1fcc1c287ef2a3a2d3c7428e3b123e39ea268ce6d046242fc343893a81530cb409387dd11960a947e680a90f0e0b1c34e873f1bc902a6152803d23de01ac15080250d0e154cb23808f13b61be4a8e8de1067a0e0c238846d08ca020ca81878b09a20a9c2bf80170de603ac05286232bee575c35e8de50b661d543a0879b015218340d28a0b0ad648b45a84a0b9e0203fc79a48cb8fba049c1968fcd0d321a1c79b89db0df254746f0846d18e51f760938fcd045a3922196c1270aba0cb480e455d824e3e741138fcc84f701444659032824f0bec09384031efa37fc17c855d024e100c17d8aa104f61f741588a0a84f70bec5508aff177e282c13d90fd08bd282e1798ae88abb0be455081f105f6282c1148aa105f62bfc5df89dd1d6a546436c80b308da134469c412785f6292470187030aba0e141c48a37024e022c23889dd05e64f0251bca370e06380c52b8ab795ae3ec252bc385169e1a1c3f7951d1bba2eaa2aec2fb0e062924550838515fa295c2ae8ab705e64f0465bc2b103e1295e3818e0315fa0e141798a5698e715fc5d5ca550149295e17c8a57169e46bc0d14a5783e20ac452b4afd95fa2de6179845e95fb3ad45df80b71a71292617982fb0e062a8457e914109a20a9c69c8a4916030e148d74afd84ee117a454c5f711512bd62fb928495db17e49594ad79fda08c47244aa185f21ca413e809f093e0bec7018729227200e404f827d264a08a2394c2f30e5128de1148e028e072b5c38149cf8806273a3eecab7103a1f7451b4a0b85622adc5058aa11bfd0ace15b82b314252ba688d845e893f0ac4156849e95cb57fc5ae4ad795ae490c6b34ad79042209c6b54ab7953a2ada566d601196d2ade877875321e12a86a8c8a56893f537c24f4a9f80a6319254ec7590ec243d254cc12100725352114cfb11c9208a47ce4a6f9606209c57c4a5794ae1d4c828907d04523a0252bd07f20a608a47414a49949243ac3b090e894931d9c3b590ee9417282c876875321d5282e3ae876721e9115e5058456947f39f471681011c6928ee4a88f22938327047414a179416438422bc4571cf5282e22784511cfd26064c08fb084bf097c87749eba1d2413411b8e7c93bb3e747d8822b1fd9126e34d89dc854f126c87582a71df9260675a8f9d0d3619cc35d93e728e117864c085e084bf413c12f909e9303260411582311cb1277633982371b0e29ba4e0ce6712a238d24c0d04f1cfe08a483d45558ac2295a27ec4fd13ba155224fd63f10350a9e24e90e283e30a9c0f8449baaaa127c24d8ef692d741e473081051e4925565df894f978220845e24025804a3f324a3cf77123f15fc48f42c5858a0a9249dc3850fde1fcca8e8b4f218a15fc7bb90bb123f15ac05248d5a1723192465c2291cd9210e3b090be8eaf3f6c7734545820a3c9a29bc3271eed0a860f481ed14c5009601290190a8900963ab88cb11aa1d5c2a280250d3e2df446c868715ae2efc42182e10a6e117c3a686f30541) (ReplayFast.packedGroup 6 0xb6e8a58c8085233b9c31b8e2c82131bb46e48a19014605fa029c2db05e100b60298001005a00f40848093870a5432016c10913da00b404984d9023e380a049c093005a042400080530d1a380c1c2951d0fde1fcc5a7857f05d602920f1cb07104a2be2049c00100a604241488b00805b000402981090dee1d3c01680fb060a2e9c12883bb03c6047c8339089218639b40498ee6877700040168053060a1bdc260402d8002014c084802d09b2047c1dd8ba689b30004029810909a30a445d3402d8002014c08486f70d1a1dfc3be802d15720e14a8e87ef0fe62d3c2bf8af305d7134441d42b9807a0baa10bc03d0d1a07a4107947b19ba486a08fc647023e419a084c2b9042e0422178d0c30eb242fa16dc75f0eda43c20f1c11f03c6046208fc647023d0b56a96870082130424381424794de2bfa084c2b9042e042208fc72d1cc1042615c810905aa0b6c3c6811f09b1078e17885e31146454c123907f03c643c226ccab7119d0b6e15c810905aa0004029868d05b6130401e85532c8e01643898383173e0224a8e89db08e631ca266cea51dee15ac78044c18efa04c2123c2471dd50b6e14d8d7482130b6c15c805305aa13044678de5021200f4a8183832c91042632392391cc2042483344c18002014c15c82d505b61df46f2802d007a2914b23402d805a39b4773810b21790b6e15c800100a60a6c02192c505a9046677381191da90ae617d800100a60a4434681e9041e003c16d82b909b112468c88b411e89085e1f382d2833b085c0ce446b88d61d743b890c288d742f43af90ec88ab1dac3ae90f0889b19c4874427b8dd61562029c05304f60b4c1f383df07b200dc46740dd898603721ddc2d315720f641f282d501aa318c0008713179e30f462881ab071233ec591427b85f209ec179808708bd09ee000827b0723130c855427b80a60bec6ff89ed1fd608a61148c5f1566144c28f852518a631342958c42845308a42938c4e84530e4455a8c550a4614ac622405386c2014c17f845f04520484043d0c91d69014e4ee827b00a6100c1c28389142608a40458471010e3e741dd8feb0eba3fc2043c7ef2c0236fc6de8f9d1fe6021c199803b1e850eee2c78b78865b05ac5d5427b93ba014c00086812a4e54b438184032835085e3938825104e2c120ced3cf15ed014e1b080010efe2772028c89120ce42e485f402984f60144833402580ba06741be81a12a5d0006000832d08aa1134012802900a61aa434386d311260b041524025804a406419684550413082420340258002130401241398d2253b43f8858b000e002c11281890cae1ab42f88138804b113419682a500861244446825108aa380c23580fb004a00041bf8385071253b41089645159a192c32795af044a004c02e874706320eec10b823916c2052c7c240e1a186422479390bd09c60382260c2bd065a101a24dc0ab08a511ae196800108d6088c152449188aa1c0a235c00108d611340ff832d00021244af383e7103a0b5c35595ae89231134021832d00521154000870315fe0e241bf838506e2084432595af01f901d603a90331cda08dc85f445580021154235c32d05970b2c2034455865a00043c3878b0d4a113434384550a9e1b5c1bf83852956001cb22445580020cb4111832d0f0e113434380010d4a1e2c1528f3706f20e14a5586d70a8216d2226c32d0002088c531410f8946043c73643d3857e388c0f582bd10210eee7368f17089902a60548e4880b7016c51f432d80020aac39442eba8f6486a174c37f0e050b161c28702854339242c68fec8433001c8e242179eee431419590ac82ff05fc3ab420987ce1c0a0ffc09f05064c9209ac5bf178d049e05286231b2a183208cc2091c5a56dc77f410f8a8a42f2081d0ad0a6e40ca07ec1191f9902a675a80fd1e31016e02d8ef901fa3cb202dc10b020a3a6a015c05b18f500060158001015204d2000c001024e040c3c78787021e048c162410f824e040c3c3802b00020e240458813133a4f541624103824e00040158103042e2362081c02b0002049c3c580910246085c4c840918d9e2d1a015c127291e02a446740018152049c000802b18ce014e3f48843218100ae00081270f1e040c2a4957101f602a408782a10fc61d3c19682ef114612840158e6120f607fc35f8e3708aa41da015c2ef1146454c44387e30776078c02990ef0432190c1758e3705d243841638a5f00563cbc0488efa85d7413c35794768207049c0548001021e0a8455c87e30e9e0bac19683d320fa398483d8109020619b476a8f2500860b1c962906504a2196a1e9c7e30776014c08182e9058e3cbc8418f3085d31f8c1528043111a1cac128866b05d2319445090ef213e248489043bb9d0239fc34d866d0d762cc448e8e35114a0b1c17482591ccd0cb686090671cda42fc029908285d7298c16382eb065a39840818f24865b0cb40818f231e5e3cc4135849a865b3a0472c8e7f0dc238d2175d0c120ce39b485f80530cda2352150c00101523e7c467410f800202a40938787021d07fe833907d21f619d480e400180023ec209ad0191c05043e0148c668003049c00080a9080e0f641ef8037870a35ea000c0a9000237fa014d11d08d64302000c0a9024e0a84000803700521de4098868700863cdca76833d021d00a600080370d7a02a40938029054a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x892095c3050d4a1a043be821102560b5c2a994a506ea158c44b837306fe279436b402f83c20c140d18029000200bc3c6854f03b2088e1118a6483b30a140ec838313c204a2017c7130e161c44182874f1c4603ec0f586a50efa0844334812b05ae15945cf94a506ea213c1bf83730dae112423984650b66376470b8da51b46382c703802f09c6127433f83a684230c143be899f0255078617c81e083c701742ee8bc883c3068c711802903d600040f183e72bce1edc509864b0d1a1a040f08dfe83c700a43818385044607620f0c22500ba01d20ecca65142a59220d1c029056e047e1658028823b228c44f888709ae042c0f090e51e56254484d410ba0a628ec81340518d5207ac3a590b6805b166c2d6945e805300a4028873f0059014e029847102fd04263738937018a0daa048c28b021100b6028800100520f9c3a58749012200b4179836b203227746ff402d80a20f9c00080290e961d240488f7d0059024637381e90d1a0a6202fc1e315fd0146028805f13a200a2028c0911c060004028868d023e017c085811c80a3047c02f809100a2380a08fc091000200a437386810d3e1314417874c80bf00a415d82f905e6017c000811d0052134422f82b1010d017e0488001023a047c26889dd1c9a08a40d1838900bd068e0148001052a07641ae868b03463faa0ecc4950992130c86f8e7d089a25aa02fc813052a00e406684c90986017a08fc091000200a437386810d3e13143a6852b0e2d0476048870280a7014c08e827e82170e1408541199ac22df2085c0512c6e047a048c091000200a43bb89d081230004048871100521dd43b9877702160a6c1428119042200f451e811f05b504661c2800100521ddc048810b05361dd43b988cf023204b46f2411980a61a7413f410b8002024401487730eee0144467810b02320a7c1bf82451af5046601480010ee61ddc02880910216233c145837f05a20f646bd410b800200a43b9877700a20462048c0010216516400080290eea1ddc22f8241270e0b1c0cc81ed0ee60144085806b0e9e1b9c467838916fa0244387919b16fa2c8c46781ed00021dcc3bb8cdf070a0764615816b1d76052c82a8f768123014422f871f18a21a2405b809084830004014877708be101c6e48ed280bf022c91f85d900be11d2085c0010052042c3bb8773023e0464a11410b800200a43bb8773023e117c3ba8241270e042c163812b1571090601480010ee61ddc08f845f0eea0a442648479055a0004264849500521dcc3bb811f0eea1d3c120812f15710906251896b206642fc7f4824121750ab61638c8b1456115c6244291800200a4373871f0c9e1a243b98777023e233c1c2838906fe1244615409180a2024463c41d98b9e1ec43fa4199881a103c6af405383323a6a016cdff1b1e0142014c1d9005a00a400086ed29be0ab4148828505aa014c02889ed1bf10b56148802d000200a40f6868113da0b52148c02d00021bb401481d929be0ab4142871105d60a4427a877d00a227f2175c001005a1bb401494df03da076415687111c461c0216dc17f15710ab61f394e0852307b4161941a84ff3c9c08090bc83b300a4000802d0dda09fc14882db0d1a537c12782ad05f627b417c881b1bfe17840ec881285b70abc71181ed055a506a148c77f230d066677381071df102460cc8ed0805300b4000809100520efc4ee8e02812300a417d802d00020244142868d130a083c01e811f02330e14467409185f6000408c871308be00a43c684c318f215042a480510e9e233c55c87e30712022c5be80b11d9619cc04841999daa19bc74d411980520bec028874f005a000446787e30232094414589811fd9046601482fb00a23144467878d0e9e0004016845f0712066407d82db0a9e2df405b8119111213020ccc02905f601444678001005a1bb438f838916461a24345866b08be31443f1874f157202d40678c791da23bfc76a8ecb1dee0e3463280911ce2013c0458083126a112401d89bd09e1024676a8a9f1c5900a6000802d005202440cc83bf0002213c14286ed0efa13d437b810b0522379499880a3143212bc4c29141067a418c8674291850a1a0437681ed0d86466c4c2820f0cd21ecc0048311095d0666016800100520a1434083ba812300b400080290efe0efa014c001005a024414884d90a3e1c0c701802909760e141c487ef1bba0d84052816b15ca0bac197803f829e2e22014c001005a00a4048829109b2147c70194990e061a042358389070a1fbc1b0946122e211b401f86d5085e06642194361977e1c0c6ee8d5902d620ec6418361292d147e000802d01221a04a8544d9813e0a2c2604291812200043408d2b0059047608680ff1e59024601680010efa00a43bf8291023a02421b0c2271eb504761458407023a04b2048c02900021dfc0488361119d0a46000877f0efa00b414882db0982028c09644c18dda286420342918002117c3bf8029005a197404888cf1bca5274058829087771bb438f42919dce3b541138eca8213027c8e8402982120a440148e0285e3375c6fa82691b410bae7c4875f1eed04261488029000200b43be81090516042c0988ab8821300b4148802900021df408482db02610426016800115720424203429180021a0401686ed0efe09fc38c410b8522042c85e86371cf9042e085810d1cd9) (ReplayFast.packedGroup 6 0x242443a8c89037e069c5f780b107862f4a0f0c14d0ae230944bb8d24824f047c0939347036d07663e0816b2ad23d420dbcd491042353a084cd4908be345c67a82e300de0422093c127268e4eca09ccaab0d262b4a093d3470272049c0d1ce63014905fe4108c16824f1434037843907620534093886f11ee32240df85eb035202c427480d5205200cc7828bf282734d1c29f812b9a4620846944127829a457a08fcb0f023e049c5528bb327723c145b84127a68e255208fc53f1745047667a8cf90e4a21f208cc7f90731043e5558c0517f22ffc60085bb016a0172085c5bd1912053463b410981622f62081c3cf1d6d03860a680e11e9903fe6848b650d26304a07ec28d1d7d03868c78ebe81bb304c673931f1a1102f61ca8fe506663e6a055c07323d902a67228fd1046e3e62049c2c7109902460c1889a80eb0534a1f91c280cb1f341b3405d8c2e1eaa02dc0b119690146028806d00e22d22028cadd00e62a52027cc47164100a65928c4a8003000402782b50051013e0148037000100f630983ea806f0b24203402f8c9604aa016c8d31141000601e8037005a0bcc017804f00522a646c485db0002033c26484c308ea16842d38024809f00a401e802f00024254179845f0556021a017c03d05e60bec01482b7006e00b4000871d00a21bdc25c84c9098613e423c802f1bfe27ac22a8a171a4500be00082fb05e61c7426184c908f21bdc01482b70566013c70189eb08aa34540174051807a0bec01680510152091a028c03d05f600a401682b30152017a027c6f70542393201ec04f006e00b401480010156019402e803d0dee00e491f94d523de016c2ed878d0986024416b83e707be233c02880932a5d00f60148065005a00041118371007a0e0ca8640658156013c01b8001017a1bdc03a88cf0e7e4c2c03240bd8156013c01b802d005207ac000817f1bca2ae439f83e700ea388c34688108157013c1044093949a37d202dc37d2985014e2ce84ec80a3383c6fb82351bb1013e01b8029005a013c02980510f1a13fc000805d1c46085c02d806b0df60dfc112864b0caa195c3558389070a022c91f80832c4644f42ec84690a82299401d87f50e3e58e42c582450be2183ca978171012602ac05e8b2f25de32b464b8ca909062e240d489fe817b141c08180ff1d9608d477d40ab954a2a5c7488afb15862b248a28ad081272ae45918c2b0232314202dc05300ba18c452395e714261f4c15e82b914ca078c91f405380ba0b04a618381247e0dc453240518052013c02e8037005a00041bf82250c96195432b86ab0712022c04185d900761fd41c296150e2d013e01680370002013c37b807501fa2ae2027c02906fe019c0288037009e1e34016800102fe2ae403a868d2a3a0e241c2898528462d3c16b871309fa0f942fa81391c4a2eaa028c0370002014c028817e80a7013c4f6802d00bd013e01b802d00520004354804f0eea043c014800106fe0e1411280072a1a01d455c404f800200dc02780518dee01d401680011c062ae406e810e809f00a416080010dce00b40bf8a650d1a014402f4037800200dc3b98e230efa1dfc34080290d4a00b402786d700b63794029810f0fb6267c16b405b87a60f9c16b404f800200dc3b9877d0efe1d3c014802d06fe52aca52804f021e2ae402d86f701c2086202dc03700520004016877f0efa0dfca52810f157252ac003868100b6117c10782f10935016e01b802903d600043b98e23005a1dfc3be837f294a043c55c94ab000e1a9495085650936024c0004037800200a43528d8f0156000401b82f30e3a00a43528d8f056600b402f86810daa02f402d84c908ee0dfc03340bd800200dc179871d00521a946c782b3005a017c26180a881570dfca524037800200a43528d8f0d0200b40f5837f2956529400b8037090e02ac087805e815700a40f580010d021a946c7837f2956005c01b8487294a00b402f817f098609ec38b4037a956005c3528d8f0d021b542ec81eb0dce28d4a44919b139100be50b8d1a805b0be408f802d000200bc37b803701561e340918075291e233a055c0010d0200dc01486a50dae047c0168d97005e07ac055821f07be0b5c3768c8105161c7c1a18220815700b400080290efa529409740378156000401786f7005a047c3c6812300ea0dfc8a58036815700a41bf94a500521a941bf8225009e00b4000877d023e365c3a7802f0dee03ec0f580bd01c202ac7778a230aca114a070c25105160384176889f09ae2704119810a817b0dfc0168389005200bc6cb811f01f62df459180010d9e1df435286f7044a02f408487091ddd0426352822500021a040f586690aca1c7c1c287ef08a61d1c8098daa817b013c00382510e260a2c21880e1023a0b9a016c001005e00b408f94df00cb0f9c6d8402d800200bc37b802900ca1c0c701871d0186130c26484b9005a02f403a805d28f60dfc1c4806708ea022205ec6a50d021b548c386ed05ae0f7c4cf806708ed00b637386a90e9a1c6401684f680cb000401786f70052031414587031c06541c1bf8225002601740328075277a1a0436a8109126e0b5c37586e907b204bc05e81b70bb203040628467070a0e243f781670afe2264093412b8caa1c7a017c02f08be078418281a300520004095878d0a92088c3469423041e1c7c1bc80070caa)) (q (ReplayFast.packedGroup 6 0xa3608481c91a75040e0e48103160509060d4828c83ab140420985691eb23e3439191072ac61e120e4c0e702120a549d38e63014a3ef40e481d5136226cc64884ff036e16ec69f8d291ae2120c20984390d664b8c46f8cc90dfa1cba0eac1c90212039c14a8e631f7a02949d38d3f1a522d9c209814d13de23fc48288f311de07543e08cc902d61ea490a8f91182e101493183071f76353a0eac3b107820f14686845f03520a420e4c0e7052a398c052855f02123ef49d38821039226c44d98c910452348c27f8d49082610e40ea8cc1055a4b8a0eac3c1078a341422f81a90ff202dc14d41c99042039c14a8e63014a4e9c08483b103aa07243e0816b053e2cbca6e824116c22d2c0a980ad0aa20c14209813124c63e4214fc0e7052a398c0ea81c910421f2c05293a7053e0a846608fad055b1ae463342a181ce0a540ea8e63014a05349d3882103920a7c0b58551237a17d42fc82a1055a1f24657921518010ab62808f48854345dc1c5429f9cc602946538d23242a46f45fc838b0bf245da0e4c8211cc602942af81091f7a4e9c1d883c1078a117c05b81c9168a2d845a581a90ff246f420985f505361f245aa429b8a02189c474912c839302dc0a681c908260a449b185eb034e06a44828bf111de0c1c253850119e907260a6855f19da06a43fc933703922fe443583070c4e345a0eace63014a04241148b51053633c41e081d5195648545ff429b9cc6029499b89bf17fd0a560818b0702060a547318af28533052c8c1429581ce040c3e593b325322b7c14a8ac51f5a1ae455c429582124a6456f8aeb07620f041e28ad308be06a41488383152d0a46209828d829a27bc89a81c8846f316c6a440e781ce2f0208bcb65022e3572110c43912c5045e662814f1a96349468c8d6c81cf398c5e280a502062a940848baf022e1f2c41080e713622efa0ead16f0715045e5e081030212045c1e08aa516e22f145d78b9b03aa2c3c4d88821177d07567318bb7274e2e8c3e5817310422efc2a891bd060a19042fa85950b3625bc5d9411782062f145528821137e2efa081ce63022e04241d88bc11f7a02940ea8d731a7626cc0598103198a054c10f8c13295e0df46848ce70352124c90f421f8166255c0d392e51a9614cc6924103821234ec05980fb07620f041e28d09019e06a410f8c131346040c1ef8ce6843f473c2fc8d2e83ab045c5e080a502123ef41d881d5014a3ef45b28d3b198a05342de80b3037e29f44378d25233a240c99f85710ade339c208821f184a0f848ba9286843f053453e8d2512ae0784aa58d4a83ab157c08483c1078a2d946b98d3b1a12117c7fe87f9035220f44358d250c4e236c6a54117822e02941d8821f03aa02cc11082371042332410381a70352305ca578d0c846f087c1d88221022e02940ea85d70c8208dc142c3ff122909fe0d48206846f02cc11b8c41198108de05984ff0b764a6429c823712ae31046574237984a423c96b8c0084430e0c08b41d58bae190427f85bb239e17e40848d3f03aa32ac11491f90a7223fc6968d2f03a62ffa0eac5d70c82473c2fc8109078233c40d48229253214e46898d2d1a5e2ffc1be81d519a5087e08b85d70c8213fc05285bb239e183c0848bc5175e0e0c5c487a910422efc94c85391746564c5d9956b09064b5c22c953b120a02d4358872311de117c1798e270f0d045e10f8237016602941d8811704820884620827b90423322120c0a518822cba110c0b3076205346208a7d19824a646534117822e09045b34117821208dc1e080a50abe087c0598fbd0482045c5a287f903524a645a5841304422d5429c8d4284830f1408480fb046e033c10f80b3014a05341a48e9c846f2f1405287cb043e08dc073c7c10c2e16ec1d88b89161e05ac3d4814f01ce41842028f7b046a2df211bc5bb104203ec08483c5161e2efc067845f016a4a645d1959300de146402e8e2f0a722eca10fc1091a7e088c0848d330762087c0d3942916a232ac34983c119e1087e0848223076208a45a88bff2532344c037821f034a06a48bb88e319e108a64108d38844704245d742218c4e23a46b4421f814a3ef433e421785ee215473242118c5605e43e68adb253d044e06d81a70162214c08941099d324e8c0844209990a329a0f1c11716c9042630f913f0211074eaf5880d03a5049e6a78caf19aa0f44add411f816200ca084c1090c3e14b431f410982122d9408f8109152d047e7318127118e049c9dc811f014a1864084853f07820f140eccb4b16aa2c5c5a2845f0a1a301c4348b3710d61f7c94e412782124d1c08bcb6710422d82084c11f0762045c9dc8109024e2aa47318169905a0292093ce63023e02940a68109022e4ee429f8d251a9625dc60941099cc6047c08b8109014a4ee41d8882d15550426052814d0a7e049c9a381d90c320f041e28d171a9214940844127814a05349dc861f0a7e0ec49a394d7024e0f140b587c11ea21ea40b4412788be02c40df886b10de21c468788e110ae049a0b4c82d17c1049e093851302d2044c06d8bf8824f34144c38c0e822f049c08b8d4a83c3069c0b9810a822f398c0938b03023e0294093861f0a7e0ec49a3811703c218f42cf91a9029a18646928a051a1107860a683b103c1045e052814d07620f1422f80b1037e21c442b8d251ada0b8c08b41e183c2) (q (ReplayFast.packedGroup 6 0xfc08192511cc6029408b82b71a7e0474b0d853b199235c44728d4e823b040c084803f022e0adc69f8e63014a04740d38b071aa6332208ec11f007e305a08bc03f022e0424081803f023e0ec469f8c17160e255c6a788db1a51045e9d38d2882072f1401fc3b1007e06440738e63014a08dc08181d524a213fc15b8117053a586c29d82a108be0f0c08e81b907122d520dcc72512f606e40a98f808543104c05b811d0dfa12a447488ed11e6240c8a6936302a632ba08ec38916c1040e07392510762040c01f811703220adc73180a5046e069c56f853b2c3613fc30d81091a46345c653848302a60a8422f83c3023a31d41c48b4a8543186c05b82a0846f039c73180a524a200fc15b81910206047c5fc82372c3614ec6078be111ca300211bc11f022e2aaa0eac1a717d5064601f80e702120ec40ea8e63014a20b411b4117807e039c1d88117032202cc15a81a7056e398c052900d07124b9459742b5822e064401f811f01ce0ec473180a5201a0a4a0c8c117007e039c0848e63014a064411b41d5823e04245ff4117807e040c08f80e70762045c5fc81a713460dfc6674191823e04241d8806f03c22ffa08bc1030212344a01fc103023e039c0848117032200fc5d18baf227e183c73180a524a213fc5528b0f16e214ec1c08bb303aa2e4484387cf02f20bfc2ca403f856a04240738103022e06445d7913f0c1e398c052925109fe2a945df853b1766075439290871eb20f1401f42b582062e8a0c8c0e7022e586c5524117822e064407341178446045c73180a501f6040c0848ba300de04e41e28463171104e6067871d0569045e15c810901ce047c081925109fe398c05285bd242604e45d19593176601bc08b42b9823e2dc209ccb9d16d63c145d2410381ce040c09c93a7053b0e2454b4103820604e407381090762236c11b829d034e255c4d18420853b047c073813905270e2458b423787122d42081d2990c52047c0738109175e4944731913f11b613fc052860f16e22efc5d9855f0906036c39293d311ea23e4475954508be0f0c0818b9b0356245a09cc23711b60ae414e9299274e04e457f423781ce0ae473180a5053a0dfc0c59299274e042411b816b052508de73180a511b60a7415c861b25324e9c08483b107820f14067871d046e117a09cc61b023e0ec45788aab0a0a1c940d38139158a10d40a5880909e6070a09cc11f07620f04756813901490b2639080a485734e9c55280e7227e183c92884ff11b60a7494c811f05710ad684382b508bd0ae65b88bbf176605cc24180db0e4a23ec0d588f100662e6a14ec3b10212047c9d392990446236c7318fbd014a05345758d391a5a2ffc39281a711010a560d38e94850b0e245b3411f850a047c5b3838901cd0a1608f80e707620a1489f85f922ee398c0528bc519d240140ba80b300e90a1608f81091a7d047e073913f0bf24f2408f419187122c3a0a4cbaf19a632ac8eb8cf0823f039c89f85f922ee398c05282b9023e052415b8191050a2b2c5628adf152e054c9b194af11fe37045694285832205240848285152106460738e63056e062c0b580a5057205340a4811f227e17e48bb85d502122b2c562959123ae2b4c1e191ab019e117c2168eb91d4d052607385d5023e064492881490ab5064615c83b1056e047c073913f0bf245dc73180a50c1e494427f85d502124934142819101660a545aa8b4b19262cba14ac0b3029a16f453e81bf194e333c801886e832318a42af8d2d19a632ac6898b5108721f3c0ba81530b7246640c8411f81ce398c14a828502d6047c94c82b9227e17e48bb80a502122b2c5628aff15d62a5c0a991d715a60f0c95880cf08be553475c8ea8852b0f1422f80e70212033c1e0811f057244fc2fc917715962b4c75c83cd07ca3ada08fc0e71cc60a549288533050a05ac15c9299227e17e48bb80a50212047c0598293166e2d545978b610e4a054c45f8b4507864ac4067845f205a3aa2149c14d278e033c14e829307863d3479f876919ca330415ed1ff1a09047e08483b119a62d44655817523ae33c408f8074852b039c928853325320ae489f85f922ee398c052860f02120ec41e083c5070e033c38e845f01620a5411b8b37205a2d141e683e51e0508de058855f029a47040df86fd21ae08dc43542959a5a334c69c829519e10ae655280e707122c3c73182b70572088c0528ba311a22e2215ccaa51cc60adc142816b253202942028b7d177e0b945878b89029e3cfa15bc38501cd0ad675f82b3816a2a92156c8691d264b82150c6fd232d0a5639287f9079a21a43e7924510d50a3688395630f1d088624184390a02242c47484a483ab2ecc5d18bbf2b261c94110405d8b7201720e4c8b31435045e0e988dd08b5040e3fc8b9a81cf0a3407381031cc602949d381c903aa045c14a81e319220a7e6b98d25198a35b46a08d4a852b045c0ea838303c5045e0ea828d01ce040c73180a5274e07240a68295031605ac6b98d25022e35b429d85171e910a5614680e70206398c05293a703920ec41e083c5052a117a0eac103039226c45b280e7020626c4731829f02d61544320859b237a17d414680a502124e9c0e4814d1a4a07549b188ff1a1e352c18389ad128a304a14fc10313620a340738e63014a4e9c0e483b107820f1422f8b65052b349414881a91a11) (ReplayFast.packedGroup 6 0xc7c335810f014a1eec76187ad0f260cec759410f806644dca90410b8066091c1e2803f092a02dc06783c1021614744e288271a09042e24a871d0066138475f403f878a00fc22f40758b9a109201fc075152e01d401f8b5116ca0f0408586150b822d14434886d124a0d045d485111696577c5aa410b80662d7203ac03f00ea2bac08783ff0782262c4c683b11022042c2028b28821f00cc57c410b95a6170c30a810b022a06a44c58af115be20442848341124a21b40e189a1028e0294084c6212b1101d601f80750212185405883c10762045c0878523175201bc4e28925125e21b442c81c50222069c06a81db17e1043e0878a4f0a5e280a08bc61501620ec41ab95df09ce05340df886f10da4674492816f06da144462b410f99da3ecc68b410b8e7a32e4982410980ea00fc1e0840519e2296c52e89c50a2234b429186ef1a2501d601f8075078200cc67f8a7914f606a40848d1f00de042c070862128c61eec2148d45230a3c149db8c0a821700cc1d880a503c2042c6058175208e3382084c03314f2150450140e187fe204203ac0331a6d00fe1e2845f007e01d45b08033048e00cc1e08d051aca271428885231a9257a46914075807e01d4019810880eb00cc12383c101c202c41e280330762043c60593b703b6411c670817500ea02941ab8ecf1a3e4b1493d9162821f00cc05883c50762043c5da811706ae05a208bcd671a3e550435985251d7a130c8044113813e127a087c033078229ec53c82e301620ec40878401105a02941ab86211a3e01bc7828525201635140a393030f6e167450e410f92ea3ac2084cb5d01cf209c5b240e18a4e2714324403f806634dc69d88271a7100ce01f803302720e14019c0330226398c05293a7007e4ee4087810901c202bc924811f01ce075464889b309fe045c6628d251a9631746354117815e157c6068cbf125234846728d470c56054c2dc8a0d02f210e47ac88ff21ba242a073c109007e00cc087811301c2047c05792491cc602949d393b903aa3244073892919ca303c69181b91a91039e0878113274e00fc0ea86d91922042401980e1023e02bc9248e630f8202949dc8e33022e0bfc1e180e703b23092073c0e721a2054c8fc875f10fa23fc45788f319aa344466741d98f5257ccab48ca70f9a05e42ca4117936613fc01f8c911cc602949d3810f02120f1c38e845f29be10147aa872318ae045c62441d5807e0384463411f9a7602bc9248e63014a4e9c61f8cab2442334a070c0331cc602940878109078a088c08f838308be076422f871d016e03845b2411f84460f141e080330226042401f810f07620e0c38e8e63014a4e9c9dc845f023e2d8460781d51a45047e73180a5274e4ee41bc811f17e22c5c8478240823f398c9d380a5023e087c676411fab2a069c31586fd1cc602942dd855f1f7a4e9c2098291023e2d5459b87cd0441087e5a587a5199d044e01f80330762044c73185d70c820adc15c827f160602949dc8c13043e331213fc2b90226398c15b837d006602940848fbd05960f0c13f82d5958a2b4c4578aca84ff0f0c01f93b900660ec405982d517c209fc5f842d5834e081c0e28c9b264e3252165c2b9056e00cc731810f02121c74067840508be1f0405b82cb16f63c4c37e8afe859702dc3e08d0112523b0a15cc1091a760adc01f80331cc602949dc810907622ffc6658caa856f0e0c08941d98dfa35b2089ce63007e231c0ec8113021200cc1e280cf021e1c7401f93b9181e117c05b954883b300cc0898109078a033c08781d90e3a117c05b902d1d7d076601980a5076220b2089c033014a04247de803f27720ec45ff8b510d9a053414a83c901aa3a2401980a502120f141d8810f007e4ee469c8bff16a2069c644886b1a1e07847de814d052a0764089810515d5044e57581131a59043e01f810f1ab50ad60d38a731d262012087c10f0e5d07665e88c7f157e53fc593410f807e356c1c281d9021e0a861c18b6483b300cc73180a5076220b41c2810f0066398c05283c1007e4ee411183b117de4a641488bf6821f00cc73180a50782088c01f810907624a64087838327724abc0ec829da37a17dc8f941d98c3609440ec8a96821f20b49dc92af029a043c8de85510bee19042ce88170e4608de6008f5917f1043e2b4818b0fc6043a111c109007e4ee45ff803307620e0c5a88ead02d1039e6538caf0d661162019c03301ce00fc08481391cc602949d380af24924ee44638c9113622e245d78ba304462f043d486b308b22eca111cb6d19ca2ef44948bb103731f340c8c17912f100ce01f803301ce2f0409cc3ff1c1900ce55280e7007e02bc92493b900662e4409c8b9b16e24f6c06d85af176504e60738b88806700cc12880e7078e04e4111810904a2033c552810925622efc2028d008273094407383c7261600fa08bc4130b7210e45bf410f962e2aac5fc8c1300de043a073c3850446398c05286170212045c1e290870e3a039c9d3803f17822efc5d195930b76145c359811f2aa62eca08fc517278614ec2fb811f2206445c577411781ce00fc2a8956f0c7e16742fb83ff1031039e08480e7078a04e411140e78706039c01f92af2532045a08fc6b30a2e4404746411d8b5a167423e411797662a945d18f05161d039e0738b708207104c280900081cf4ee401fc10901ce)))) (q (q (ReplayFast.packedGroup 6 0x1c44052850b01aa0aa405689e286970c04583835b15961cfc085871102ea02943c584ff2261084615c838506f218541a5882319ce31ac97589f704210d2e40386351bc9086e04981db05720a1c180803f16462a5c10d8b6706961cfc08582050e220ff405282a91f3e1e2c06a80ad0d9613fc5a5807113c50d765178a31102233a21adcb07131a262c408434b96ce26a44d583e91021076e22f81db012606bc01f861506960de45a98b6718de2c1c67492eb09fe144449e8d4e8697024c0d7803f0c2a18d41bc834b03a1076e22f835b06f2024c1c281af0c2a076c4118ce718d62c0c97584ff0a2224f46a5435b807e024c0d7838506f218540ed834b86962b4c10fcc3d043e33321abcce718d6323458141d183a200021a5c63502c903b61f293bd01da4f22049c09316c218541bc8c6719ca05d415c8aff13ee4bac9ba8d390a22348c2118d488127024c1c2852706f2039c8bf8927233a0b2c646858281270b141f4803f0c6a209c049838528aa091a049c03f00020fa422f83b7070a342422e809318d10b1631a82c486931234831430380862232176c569203d09f620782ec82170bec08541178606045a089c27d02250d1e01f9044868700cc7fd43418bb23552063c03f018d0cee01f835a862300fc1e3430d8992424a143c667050d0bf601f860085ef168c3ea42f1807e26d206bc5c701ad050e00c814285db371c73b42eb807e211a173cb77144d0b8e6e18e2885b7209c68542cb904e339a15cc3e505f20ab215bcd071046340a156c03f080d0a46b1e8d0484473414110c8251a1907461db8b4482cb0edc000415f85fa18bcb1395b10a7a1f2407885a10bea181c0968ee12ba504661e787f91a1e22f44b381d102322664407403f806608840b2803304420f141118bbb08be2be405883c119fe00fc6b583b102be302c3499291014a21e443d886d233a3ff40df8d37028e0de41ab8e5519c2347c9d08d6682bf00cc0af8221078a088c22f8af905f60f0467f803f1ad60f941bc8ce1079a3f3c16f8c62844708840198165044200cc1e08cff007e35ac0af83c5035e302c1e782fb177606a422f83b10d264a44052887910da47547fe81191a6e589c1ab8d451a3e10e42e3837919c22f6c2ef8a6b1b6d088601f82210446305c0af83c1078a343422f8bc50c2a0a44583886910d621b46878925253e24e46748d2906fe35cc2e092a7068234fc28889d71a9d0a4601f8221052200fc11083851ae6088c60b8bc507820ec430a8d0d03520de4674929f079621e443d8e5f10da467427f81c524ce02b403589ae85230e0c5b3427fa252353a111c22102be00fc1e083c51a1a117c5e2861504462c1c434886d124a0e146b985c106824a9c2888d3f24da353a111c3c5035d08861c1803f00660e14a4e83850782088c1bc83c504360e1411086150b86117c1e083b10ff206a41208175079a208c60980ff2232266c3eb82ad014a21e43918b0310da3ff469d853106ae39e46a542419046339a110c3c508be0f040af803f006606bc110822390463422110c8231bca271429185111a4a44a46a5421f93ee4bac678851124da33d210dc823070a2d92108cd3b0a2249b46a541db90462d920ecc5c92a69075638980c50a922bb20dcc53d2b6203c4a648ee1088a02220d5c4c7043505a62a4878b0f1a1b0c511416587062d720afc385007e00cc381403f870600fa09ccf79219615ac86a403f870a00fa076c5f90b3e03b208fc2c70545045e2a4927e80a70bec029408da3e6042c2fb930080eb09a47d5403f807e01d45e08b71011a00ccb2d8bba821f05942e6842680eb00fc587803f078200cc0b9807517762f045cd85c3021e0c140d589cd0c560fe48f983e7021603d45c887f7014a2ecc1e5929f0abe184408b8df2821f00cc1fd4075807e0f045e08b9b154a01d45df89cd07f20bec5c8810b079602945498b7c80eb00cc4138bba807f0f1422f803f078201d45b2810f023e057c58b411f968a00cc5ae83e7060a06a42e086150c4a26ac1fc91f3021603d459b95950fee02945aa83cb253e157c4cd811790f2136c108410f80ea00cc5ae93d116c901d601f807507620f0418289c702be0fe408580a5105a03745f38c89230244da06ec1a503524f245f8407585f20f9c0878615078a0f041d880f5022a0de41a58349068e06bc08b8bb51b1e01d4052814d01ba3d443f28f4a80eb0f1438e834900ea0424acf41178e8a1ce40f68d8b0c9a1eda087c10f060a00cc53d83b102be042c0b48c0a821f00cc1f380f51a8a29e41e08cff078a0ec40878075014a06bc4168c0a821f359407584e11a6e02dc7fe850509064a02085c73f07ce207c02940f581e23a22029c73f23e60f9c9a087b70bee014a070c3e714061cfc40f407587ce01d41a4810880eb580c08a87b6807f0f1422f807516ca01d401f861b078200cc5ae8a97168a170428e92a31ff901d601f83c1006601d45818d671c9e342203ac03f0c360f0401983b10b92042c0708af9131a2b4c4c581a91ffa0c34437886d15e24674492873d06da579c28a8acb15be44dc50086ef091e02940a3840127de1eec03a40e1816e0f041d880e10a3a16144e28925148629044369217037e069c0a68bf101ea0292070c74f016e0f1424a80cf0782201c0198cff14f229ec7fe886f233a20ac4b8895301c2) (ReplayFast.packedGroup 6 0x67659b91e91929065600c8be10d8e2c5a0c6c18d031f0e1413f418d870602941c2837902c60b2c94f83cb10f646740c6913716c106364138bd516c9058e00c843a817302e410b816304760884683838900322fb40528b4315620dfc4258ce482c702e41c282168173029430a81a9058a02e40b1818d1986054c1da8e01285221ac6b78d0f253e06520c6c163017206a42af86150c4a1fe41e78823031e32fc0c681531c020ad463e886b10da03542c98967119a24944078481260e1c8c26e84ff09f2351a0c7c38902c602e430a818f01b20dfc0e5418f8c6a070c0188b2c82c702e400c8bdd1822208c606838900322c4c8eb81948173185431a8825104e02e40ce8cc702a638044368925260e143c28d85211a9a34f48d38d2681730e2405c88250b6e18544cb9601076a38044358d0f253e460c1bf8b388173209c412801917c630541c48019163250c41bf8be8812b0de46724031879e1fe40d485b70abe1854312814d252205cc72f887910f64f6443686c1122246746ef89ef012a063c01884510172212488485710cf61062049c163012505f616e92f28127176c2a08621083e15e413e84cf2aee26947e3401980320704167860b23e6024c00c81c12c9652bc13f409380320704167860b23e600640e082cf035a024ca57860b27621f6418e817d07d2077440d82c7059a1814b2586330c6a0e3c01f9357080a37fc16583091f963ebc113822f1f360aa47f042cb859633920e0c019295e07041c4821e856f18542918d311271070631a80190706024c0be81c10fc652b4411935501820adc54588af000202941ff82b9857252c20e0c635003252bc1c180930712030415b821b061200041ff81c1079a35ca15ccfd901210ade1da821a843f18d4a59409187ca02420c6c21f03190aa636c85db19a10a1e31a870283070c44000845f07720edc64d409386fa00660498183003109fe3248d04848316743ec8c1884770fbc64e421f876a085e15b882505b5070e1a38164831b18d465e4019812609fc00c838a81830904674401984fe087c00c823b0386170c060818d02960f6c30a8863233a21b449382b906da2ea42c2845f09fe14441e183f1127a56cc4008d171a5a1c4c10b418d82964cfc0c640c184fe087c00c823b0296070c2e180c10c2a262c4c68acb267e218c8ce88ab124e0db427f82fb127a2bc4281850915d62b7c59485d90d9e45cc38987091572117c8cd83b903e63ffc3fa427f843e006411d814b0386030431a828706fe519c13f8927233a05bc467427f8c2a0db45d4851104fe0a5e4118d4a850f18d41bf8de4843f08ec00c85c30182185431a805f03b6087c4128ce502ea4cfc8ce9375124e348c1b685850a2234e4211924e843f170c6b88ce90a4e467c99f41c38032030430a823b050e070c108837f048a087a143c6150c6a017c0c388251a0a06a41da87431c0508ee00c80c101261854b008ac504360dfc64a823b0a4614446539129195d091630a81a928620ed43a18c2e8423185431a824504224e32122c6150c6a3424108c1a9076a1d0c46741c38c6a3794569943103630dfc56541879a1a35c429392c28033024c14b8019015e070a00cc297030e0f6c0d880c1012618cc31a882916c20bec00c85610b9e0dfc4d4821107860fc412285f710020e9443f847f050d084617d8a97165e117c1dc80b1000208440678eb105be2c8a108c3c308be173c597862119ae04468208b2280330a5c5b082fb01822a5c4148093165e061c1ed81b1014a054c1548211260e24bc42c82b908be0f0c1bf824510fe2c8c00c800b223e582406a80ad019604443898071133a2d2a15cc3b916150aa6436892504224c1a14bc18707b6024c41395fd1c1a2d92143d1890282004c3da952f1dc5084627f8511127a2d520ebc6cf1089061e0c38093015e0fa47068b65104e070e8f98b60830f2d140c381d703862d9c0608205876a06a430a8a97166e487c460892b10e62ea470092171696051c7478b5083af0dfc41441c3968a20a40c380a50182070a0e5cb6323fe33920e1c635076a00040d481530b6e185454b8311267238045a895ff10da0c043898925133a2ea45a5418781262cba060c09301820fa4706838b01262d6c060418387d2383446340dd87720002060c211012603040c3818319de08142e180ef022a0c140e58823050e070c99f80ed01ba28b443180a50762075a143cd0923ae339a0e1c635199a335496183b509fe14242818001199e05247fc8310830733bc108818701822d9c04980ef0c2a18d43128b5527ae2d1459b81a9079a1fe41da88bf243e000439188c30622045c1f28b510306120c18a8dfd0bdd061e677809304222cbc06080ef022a0c1464a8c9b02ea06a41f2840701da0ec42c480a48183084418280930c2a18d41f0818722de45dc1bf8407034a0ec418888cf1052086c0a5942d038601ac436892506da13fc09880c1052e252c79c82331e7d086e9aa8cc4842333bc0ed95ff01260844672960128623412108c0932c022094102cce9286234320edc63505d103862e787b905e1024e04981db05720a1c1f283010c2a086c1088379069608140ba937501c231bc4fd8c491aae1b2c73440e1a5d627dc27f851104fe0fb407095e284ff09fc694420585720a1c1f28301007e30bc674835d00da042c1f683fd040a)) (q (ReplayFast.packedGroup 6 0x63601880a50b6e02e40a98005050a069c99c9159031a0e24aff418d834e16dc30a8173031a24e48bf85270a22077c69c8d23249e56d492d4031850a02e418f8005014a0a4401887a904fe490c70a81dc8063029405c828502a60c7c11d8031070207440bc82951a1a0ed40e04295904a0af2018c0b9063e08ec00280a506fe57fc01881868523054c2db945105210a1605280b902a6001400c8615181e088421d852722b24c1c4ca8bf084fb1c146a440b9817209f41428d5b0712086a142c27d01720e24604427d870602e20f0c2971a9d07464c78ce88203148c4cd40f59a4a208c69440b9800a02942db8615017203d408081cd165e06348bf81e10762452a080c1a7000a02942db81d102e606348bf81df24b6040465a41df829a21e443d886d233a241a0e8c38510522d94413930b16c103d605c81a7000a02942db86150c6a03d40e881df029a063499c893922fe13fc2938511198232ac6538caf06021c4caef9173043507860a681e1020a0a520efc0f5165d074622f81c3193503d605c8635000a02942db803f070a0744073814d02e6482465a913110c2040439940e79052039c07a8b6083a3117c0588cb503a10636493919d124a21b44918d0f034e05340b9925b186e377a05cc019014a06345f0803f070a0b141ee916922ae537c21d95b30b3a16b43ec873d01721cc20c6c01917c2006401f8057070a0b140b180f58602523a02bc0190c6a117c0e18bf0800b015c07a80050c6a3794985824680af0634002915901ea015c0528ac507122c1c54b8ab103630f440d8418d81ea006455540f5800a02940ef80f5060a0634142827d05520df498581a70b6e3fdc060895d02f20ec49f08dee8553029400281df01ea0634142827d00ae336c6b99215105109f60a985b7100e0aa4414837d01824b841e887cf02f221ec6f7827d18f90aa6411817305520ec41dc845f05ea32d48988a69093a34ea154c1530b6e37a2142c18d01ea0c1405281df02a6001400c82c518060f749b689091162101c1d883c30672117c0f98bce831b03d405281df000a45640c682a906fe33a4142817902a616dc30a8cb5230644c4534849d0772104466c8d3e8553063405281df01ea0dfc1c481530b6e56540ed83b908be0aa497083d10f9e21ec6f7827d916e4f7a0edd595258231f443783d1233a470c59b418d800a456400c8c1701ea077c0528019024f0dfc5f387cf071216dc2af80190c4a2c5c0ba8c8f226229a4093886109fe10445fc890b0d9e176421b8474824f16dc2af8625031a470a07ac1df00ae001405285b70032049c1ee91590876069c17c80f5080e0ec4539895d285221b44948d4b124a143c9834127814a015c31a870303b60e2400c82210b6e57fcaca80311ae232d48988a69093a143c2908d3f024e469c694403180320884412803119c9088660b8825181d077e00281df2616088402b8cc88443015c0528807043608841c48b2e8443201c10d801917c20dfc9958c9483bf015c00281cdac0205de8ac8c0881334c2c6f2405781320e1400280a507064c2c02b40b98032185405c8b17179e30040ba8a6903be44c42088bf909fe578202bc01910520b140b991e306f203045ea8a6926ca19ec02b4099870a18d41238385000a029404c8383003218540bb8c0f039a45a46728b6102f205349198a690cf6015c6b641cd803205dc60786151ade2d8c0a6817306f2339402b87a722b905de00c882708760f641bc828701ea2d94aca8a671a9502e600c8be681330e1431a88070e0500c61e893c52bfd001605c80311ab602940028221070a0de41c18d09168a33341b291e28063001410f8031000a08840528c9b1a1a026407fc3891689026655883d1039900c60028385043d0016167803104fa02e40528d5b035216dc2af80190c2a18d4312821b1bca054c1da945114e650a40008ff710d621bc4368875150e2a0c18887f9079e03fc45e8903124a17bc02488fd073231f415a856f260e125c692830b0dca02640bb84df082e0012167c03104fa029400c82cf015e492416d8be1115e2f9a16dc01918250b3e00c82c58a6a304a018c383058a00fc13e80b9014a18d401882cf0386117c1808a97190e101a167c0a50b6e18d44e3830506f2070c22f959505520f2c4cd8bd509fe26a439f83e70f6e1c443c542a9ab2a2cdc8988cb514d2104424e82a8806318d40e18829006235cc8f187a700ae0de406042c5817202941c18019155606a400c863506f2070c22f8b1717ce44dc0ba8a6910c644c4208886d13be377c24e8bfe84fb0e2413e42a993be334a13ec385035a029413e8e0d079202bc92482a902a60ed4aca8c7c85530f24597814d232909f61c281ad014a0dfcaca827d02a60ed463e83cf079633a213ec63503862cbc0188cc8835b0e141c4837f032906368988a690896218205cc1ad04fe02e40c6823b87ce3832110c01917e1085e1dc845e835b02e40c680af249202940d6816303bb30241658153076a50d20e0c3cb18f906b61c480b9031a02bc92480a5035a07746418ce503824a7c0bc83cb10f631f48ce83b5197e280459641dd815e49240e5c82703963024165815116c9072e00c8bdf162a50c45f241ad831a02e40d680a4838300645ee9431162506b670683c9015e492430a81952b2a4b7443c886d23aa06742f693c5165d) (q (ReplayFast.packedGroup 6 0x208c00a803114b629740298d3e820303fc06c808f002a18d469d8b650b8605cc1bc8ce703860f2c22f81351336075469285031606576c6a540ff811e006421d80ff01b2023c00a81090202058c604939d0595058e06c81a9011e005469d8ce7198a0f2c94f8179076a04d443c8d2510da3ff490b845f00922c0a080c10102c504261c180ff01b2023c00a86352b2a04240b185c1048e0b2c41383cb1a7214744cd41639a7635b46738b650a362d5a084c0ff2b2a036404780150c6a1c0c16583cb253e343c49181090b82209c4cd8d390a0614546a484fb0311042669d8d6d16ca146c8bf40ff80320634047863501fe385438140ff86f603fc06c808f06f204064138b612266302207fc08f1ada20946b980ff06f6385207fc08f01b235b400a8d3b0a362d949618379198903660478d091482290c01880d91046014c68640d9811e09fa049c2fb0119023e80c80578032015c5f88d0d06fe3334970887b233a0e1464d8c8f01fd015e1c481ad06fe005431a83850306023c180805719922d9c0a88ce880af023caca8615079e1fe402b92dd026a21e443691d5033a487c3eb8b2f194e1c8c0eb8e5e811f58040e881512bfd015e65580d916a100560478101002a015c05791f304fd015e00a8101043d00560808093011e015c0188019021238341e480151a0a149c72f80fe82130404049808f00ae185431a81091a1a060c1808713133a33b449c852300fe248c0e98cf48213088c080c08f02c6356c0b181010126023c02b80310c6a060c10d8713042220a40c781870211063e4f88c592a6e15e20b1c1010126023c02b80310c2a058c0578c0924920ed416583cb273a4a7c0bc8d0f18fa248c0a3895e82c70a1c080c08f006200640b180150c6a023c0c1816306021c4c4ce809300ae0e2408041878c2a4a7c0e78d0f0ff2248c49c8d28820303ec018810106fe09141028b6682032cbc6648ca70b8605cc1e7810082c70e24047809300ae08ec30a96012bfe03640c3410986fa0302049c01901262fc200ac3890029024e018801913d2024c162810b0875024e31a808f030600645f0805701260c04389899d17f2148c96182928127023c00c818d07120652047c03102c60e140478a430381023e1c1805702c618d401883850396070c22f808f0b821c4c18081a7007e101c1e480e71cbe4dec27f81470f1e38ac74781090dad023e3898301011e03ec0188615150a2a240ea80931a4a063c2df880710ee01fc0f041d5860200fc07d8b65080e05cc1bc83c925ba448c1ab41cb82c600640188385058a27a4085418f8062042c6b9416380ae058c0c78385006218541bc82cb253e343c49189392b4a062669188271a49041e35c8cea80af006402b810703122aac5698ac5039602bc924838915964e7458141cb8c6a062402b83891bc9062631a81070306015c018801905fe047c0e58c09031209fc21d837d05960f2c9ce81791a4a376c6b6411f818a1c4c4ef8117202e2d3c08f41cb8712015a083c38300af185402b8107039607545698a97158a03640a88b071c2a2b2a00acac1015e1f4c92492bf0029075631a81830e260c0401886210a9203144ef81d5022e38ac3c787e11152134c214841f0bf6122c36b8e2b0b9e2d3c15181ed1c9625848cd94010f41072e31a810700ae18540e5824700be38341e48ad3152e3c6c56241cb839609fc5a28d051936170c0a588251a1a38341e487ae8397076c057924903ba30240e582cb02a22d820eec23b03b71854b0095ff01b24b0c6b8850f0a42493c8d3960c820f00c431a810703b626341c2810b1bc9076e0188635060a038422f81c314860e140e0c10b043d03862a4871313be03843c78e2b083e16aa083c0570c6a063c0838385048d041e01883792b2a0e14165929f079621ec8ce8107104e2d8450081471d1e348c0ec8582820f18846b68b651cbe143c2908d4b020e349202bc0310c42006431a8b1717e2279c55589e900ae06545f083b52586000418880c5031a1c4c4ef95f1083e243c600418d86fe10ea02bc0310032015c0b180e100a60b120b1c38502c506262bc953703e9049e510810b1991041e2e6841f087900567f387370fa625cc3188621020e005400f95d503123a3c2238554820f3f9c2e78e1b2802575a05cc217000100c600280a50b6e006405c831f02a600c408381270382069c99c930b03b603040bc818d254a37bc291851107a2078469f89d71a5106360bc85b702a6069c99c855f00321ea47fb8d3b26ca2f6ca408df3086e06340f041db86fa041c01882fb26160064052800501720c7c0a981270382069c2db861502d620a479f8173288a32d20e0cc25254a0b1428894df0e7a3002093c3890062041c1bf812722b2029405c81530b6e18548a583b12306076c5b34127820e456400c8c170062029409380b8820f00c405c831f1ab6029400280b9020e00c40a985b70032185431a821f058a06a4a2883b526721ea47fb80011a7621dc18881e106021c4c03f41078712041a0c6c4ff0f8d041e0c681a70062029405c8153063e00142db861502d60bec1bf8f3f2b2a511492b81071299063601880a50172054c00285b70032185431a8bf1035238041da933910da00045ff892506221c4c49c8301133a2fe2018c0b9063e001431a82850062063438180af29be1c8c31d85af04f9) (ReplayFast.packedGroup 6 0x2df402e804905fe2f04b2d811f1712564c5d187a90ada477ca2e405d833a01740b78379185d05be0b88e6302de05c402e80f5033a30f40e581a3031602940b5814d105a06441bf8c2e832300cc3e0838b1f16064461241a396460df4617419d82de05c402e819d035a073c1c18385034606a4591817518de2ae44328c51268e387a0e7c1cf185607468eb8c6e839f35dc0e481a283970ed461541c9839230a48ff8c6c839322bc61541ad82e201749dc8bcf02e206b40ce83cb02de2f540d141ad80ba06b40e0c383164506b602e8d7702e205bc0ce805d1cc6029461588af18d5067602e819581ea30f20c8c2f301ed063e6c98c3a82e3017407a811882df01745be411996fa005463140b38f961f9a02ec2f300b9024e9d98b0280ff186464d8d091a1a34143d481530f96509a02ec09300fe03d402e838506fe0e2480c80b30232058c0b7817106862f820b8c1a9076a1d0c307913e82df0e141bf83890232058c0b78cc9192a0f3c9e2916b014905be0a5815102de327c674416396ce2cbc59b91452b2a0d0c58b4119960e2b2c54b91d7158902ce5698b4519363334686814b02de218468792e103210176049807f01ea063c02e837906fa02cc07b811902c633145b28d731826052c948912302dd058e1bc837d01ee04640d481710b92058c0ce819517c20ed43a194290c3602944fa8bfe833b023c2e483cf2b762084660416380da06a46648c1702c60ed463080a50e86353c2e5861b289e34fa0b8c37906fa03dc08c81a9165e0ed4a1481a282332d1464d8d0917e201b42e4814b034e48546309209014a33d443185cb289e21b48f38cf081672c1c5818a97158a2b4c2e480f71afe2aaa02ec18f012601fc07a8119070605c40ce81a900ba339c5b28175016635b47319347014a219469d40b387062d94036817503520b941c18b651cc639140528de110ca14fc69d405d870606b40e0805d0166398c9a39299014a334c41e8cce816701b40d4817507ea00cc2038e63268e0f94052886517fd01761c18e63268e4a640528b511bc22d2c05980710a3201742098b550a720a3474541c19042078c672806d07ea0d0c60741ad9ae633a45b38175296a2184687929f0686305a0cecb45199a3424686806d07ea06461a18bf082e32b2c5818a9702ea4ecc7319347253202945758adf029a02aa08cc18f012601fc01980f50716175c08c8e99239e398c203860f014a0f240c881a9033a1fe40b88cc519ce34ec1da8153237202cc24941718ff206a42af8171104232ac66080b3253249346538983053632ba0cecd7302e233220c8cc9b1a1234346788153104254a4682929919d9046608c81a281ef00cc07b417183520ed445782070166334a08cc2d51605024e179807f012603d40b8834307120dfc1c28b9b178a2e245878b9116e2565408c83090f9e468c9484171a032024e179807f01ea063c4a78bbf03220e0c1bc8171171e2e645518b0d17860f340ba834316de2a4c38680a510f61874049417183220de41c1807f01ea2e6c1a181708323063c4a78bbf00fe03d41a1819117822a945cd8bc5161e2dc40cad29102e653a20c8c37d0bae3a647319299249a02945c48bc117261ea45c88b71175e2ecc0c88ba2831f01fc0c6c033291d05c65528b0f172205c45b8418981ea2e6a0b8c179265d04661e783cd16d103de1f0840680ff0bcc07a818d031e03dc1bc837d07be0dfc07383e30e0637940c481a91ad632ec6b38b5d0f96052c3a1816f285203ac4308867014a1c4c03f8119179a351460591f522ee347c30489a481ef063c0c680f501ee0e1411d838919fe35ac6708cbb23ae2d7207bc18f031a03d40ca8171070637940c481a91ad633846b38b5d272218a41e687f90b9201b460d83f510c2218c4338c0b116623cc4b38bcd07ca019440782150e460b6406a80f71a8a47d468f819d014a5694075880b1a6d06762af861909ca24020b8c38b01ce060c1ff81891ad629e453d8ce11976359c3fc9145115e0e5c0b880a50572302a0cac3e7055a0f9c0c7818d01ea02bc8f980c1048e500c2d7881b0e9233fc6b28cbb1ace351445782e50d6a0c2428980a5216642c46c68c2c831f2eec0c6c0f5002a061c07a8015031a0e14a4e80f5031a00fca47418d802a06340c7838917362a945c48b0f172232345e28861079a1f3c0e4418f831a0054a4e418d802a08ec05791f307f506269c68cfc830f0dfc1f1949c83070004073ccff076a32ea054c0a901ce390411c8fa482ff0b3484c41639ae6332490a8c16826b1df44964109a39249d2080c64f063103fe3ce950e81eb0f0c1ec8abc81cf02a411a82331ca10366631803116f903061658ce08127471c8ce85a51741023e607817f1825014e60f8c29197e1adc652403d90623efc23d4015803200540478c1313d2279c07f80311046014c60b401581fe03640478031002a00f406081631046024c674939d199103061be8014807b0e0c00ac0ff01b2023c00a8d5b043637ec414401581fe036404780150c6a00fc08085c106f2565401e81c308be0c0420383c901ce4b744cd887b233a030409a85030a3a2b7c578898b131a1bbc9ac40c199a62bac6468c50807b0de406c810101fe023c0188109007a271c085403dab2a208c2e0863501822d9c46783cb007a266c07a85032bb60782084c0ff0202))))) (q (q (q (ReplayFast.packedGroup 6 0x117c2028a0683130954750856b1dbd05e613682611eda15ac84641718092117c0b8801522d20de41be837f02ea0ee410d41758c2a0064162821b1052170c14c41718c6a061a0b7c6a104aa1d6a0b1c16304ce09d47e941639f3209bc7d34151877207cc7ce4149816e0a9c9604117a846045a095ceb11d6a099c755411f9066364456c411781762f2a083d14106b1040e31095aa810f4324a26808681ef0ac41578e22805300a455d40f58f5231aa078c62103cd03be8ac806481db107c1a0405780ae060a070c0f119ed031e553803115f5031635b8d248157559c6b3407f971200c465d4065977601765e28825177d012602e82ff01ea01940198e63014a01243f1838506fe0e24b0d929524a205ac9d384070a760f9c02c8b7d00fe072c591814d1eee02ac3b687690ebe3e147c384c51f1102ae67281d1184d01fe0c78c39186630c46e68c3480b3494427f8389070a4a541bf80a500b201fc0b1814d018a02ac6538d2923ae333a062c1491a7d01fe5878baf177e2e8c5c48bb30d6e10e4a5d405987120e141bf80a500b2038403f8cf119da02ae03980ab08261644783407f96862cf459d80ed167d01665c08b09171a2e545cb814f016501260248c6b00ba0194024805916fa0bfc03f8e63014a00cc046c40707922f541f28bce80ff2df473180a500fe068c0e081c880ff2df473180a507c6070461588af185d01660ca804980ba019473180a500660bfc024837900fe0234062814d00b24e8c94c840707922f541f2935317ee02ac5fe4059818a16f40a6808d06f20e0c01982ff274e0164063840707922f546738d730f9e03ba063c14d00664ee420383c917aa2fdc5fe86db14ee3032062c2a1011b16ec1bc8e6300660bfc046814d018a46f49d185512532101c2fb828d0c820f242ce8bd5018e4e440778ccf19a62f9c081830719a903be2af817501de02ac1f28bf881df344c5ff8073060e064c69691cb10c1031e0a693b9255e205c391823717fd0316046814d06f20e0c17f80ef274e01640628ce5104233a2062c17501ee02ac09540598066151c062812d0262016486980890406031c15f832e81ef08a469f40ef829a00cc9dc93a72746101c1e48bd517ce2ffc5fc80b382ea02aa046c3831cc60bfc04693a30aa24a641468b511696040c0dc8b54811b06340f1407f978201241bc838300ba019473180a505fe2c3c03f93a3253202345c98b91175e2e8c0ba859503722eca046d2992746398c05293b9255e4efc5c88baf17462ecc3e6859480ff0bfc0c68954809301fc02e80651cc60bfc024838b011a02cc052803301ee101c1e48b6501de2f545ef40ef814a0ed441680f7182502ce0468e6302d60e2c05280330166053408393a30aa24a643e080f7080e0a3407783c917aa30945eb8f90820f02341c583e31cc602940a6816b00661f04077827b198103be1da87a91f1502ce046838b1cc605ac05280330f82101c1b48b2f076a20e4a1d408d97820e2c731816b014a2c3c04693a30aa24a643e0828d17121ea40a795931f2102361f18954809301fc02e80651cc6029401982ff06fa01244d8946b0db202cc046818d198a34946b68d3b076a1adc28b829f0a7643a2076c6b716b102364d8837d031a02349c886b51f5a09ea046c08d198102ce5c48bc10b762dd43d48b9125ce2e8c5d785b112b501fe02e80651cc6029407a807f173634241bc838301ea02cc07693a325322d140a68ccd02ea33b40558cf081db34144108d0c81670e0c01982ff01ea4ee420383c9168a2f545f8407f80ba019473180a505fe03d40c480b307160f8c03f40e1918a106a03fcd091cc602945a2814d0f8205ac03f8c9b2746154494c87a92a8e0a347c840b381ea01244d8837d1a12041c6669221193502364578ce480cb03d4046801518c603b4046805d00ca03bc07a801519fe35ac65d80b307ee3382059d1d713722d72032c0f5002a33fc6b587f900ba0bfc60583cf022e00fc1c18379070a2d74aca8ce11ace000494f8bd50b9220843eb887910f602943d78d650e4623ac489919d116e051c0de81bb01c2076493380651a6e347c11885cd2bb6153c0598d450f161e8c24186fb095a15fa08bc01519fe0f3c0738cbb022e33841be837f16ba38c46b341178ff205c2076c0f5011a0054631805d05fe03b401f93f301da0e141bc8383007e03d4046801500ba0bfc67f8b5d19c2359c60581a90b9205d494f87cd079621ec000937b233a22dc933806506c60f9c0358215045a0e4c7748e6f0506422a076ce1501ea023400a80af00ba045c6058f7f01da0e2a08bc0f5002a33fc65d8ce101ce18ac0bc815116ba0e240248d671a3e1f341cb91bf0b8a17a445c88e7087216bc6a240ed944a0172046c08d070a03b4a4e40ef85fe0f9415640ed80ba0bfc046803f27e602341c2949d011a0de45be83850706062402e82ff161e272c4e68b9117822dc49df83fb253e21ec8ce81d907ce2e8c408854f10a902360c4805d05fe02341bf8389023e3dfc5878b89139a2eec5c88bc5079a1f3c3fc882514362efc45a88b701de25b45d9880f0e4603b49e48117014a069460e8bae823f02341c4837f0312047c5878b8902de2eea0b8c7cf090905be2e18b91178a12dc5b8411f84760236a4e88c7293a047c5dd8bc100ba0bfc046965a823f0df45c88bbb014a) (ReplayFast.packedGroup 6 0x8bc00e40359b1e533c36c843f0992130c911401d87060124010845f05c644ec519938707120df4002818b191624b411590b90102067c00e916120460ee41868f57026a3c8481b8323006a1a2402a8097081240c4a32879902661f0c2b4815481c30124743409b876e3412002c37d0706074c98583891362001402481b901725272002c11701d2074c1c489b1060a012422f81d507fe00144bf8b4101c205fc78f831903b240940f0809b1c7a0274b12902f065606e20f0c30503a607541ff80e9000a038416841d9805e58a20bfc305009225fc496916105a103860248eef060a530c11294ab03b200bc08d8788800b0c142a481e1025e0014166806129561e32002c3050a92078409781d501860e2408b83ff01d200344d8804908be03eca4e82d301c205fc92387c1000a02ac81741e187fe0c140e980e900ee0754040916103bf0b440ecd4c307b20b5a0eac11701d2075208bc0e9060a012422f8117004103a607481d3060a378a09acdd3206503a60e983a1073a0e7c1cd800d07120c14024930b049609340a281d9017603a409785491dde04d40ee892d0ef20b620eec2c103b752ac3c34135826a00bc11240e9801e046c15f80e9058e1e346e7878b0d021c7c42e85671f890766007800d13620c14024845f01f62c7c4d78129057e03a416381350f0e075c8d7962503363f540dc949d000a07cc0559438826b508c09a41d780921e1c8d7962503ae06e20a2c00f033e05120ebc04908be07cc41a943906563b220e9c0490622074a008c00f1022192c326873f29c2093c008822483ab012422f8305140d074e1c489b1060a012422f840707ce00040dc83b3296507460248b2a8397072c6cd40ab807e00cc05541cf8c42179ca0285808397095c6ea41c994a62c420dcc21b197506666ce8dd104d237c20c8c04908be03be0c882768037072c024803f033200cc10595c127820ffc00d81c903a20c4200dc1b9033202ec024803f278257041ff8405039646b407b803308be029400d828109c2074401880ee8037073c383801b0ad61c520e7c25904ca28220e5c19900920d520dcc11507fe074c0e781b9033203dc202803f0066012422f93c1017607447be838900ca2b940a581ca83a7073c0dc8049007e06648d680f70066117c52f839b080a083410591af2782192c00381d11efa0dfc1c480651c06089457282e7029602dc7c78f931c7e19c47b541d18e0649d495c88c6839f06640e6c04906a5072e3718f708393173c4b241c3aaba359a0e0c03f0066308a0ccc1990373012422f8347035b00fc01981cd1975069667286fd19a5066608a81b9035a06641ee94df0092117c0f9840501ee06920d6c0330e060e24019806501d60ec4572814b038200640d682208383012422f80f7037200cc0f984e11f4d06e601981b91c0506ee0a58ae48373045401991591bfd06b62e19182834b012422f8745073a0b045c54199807e00cc70a91590181063e13f8cfe82fb435c678416d8092117c202874482b3091c834805e824f303c37e8bfe822b012418840f780921c7206fc049031d007e57380b12121006e8538ede801b287c00d804908be07a40f581ef001a27ec0f98b8a801b0ffc006401b945e0034019817114f1003633281e9003e003432981ef143e006c731816d0f8a0c8200dc04908be287c0f681ef00360e9400083b31481006e50f801b0092117c00083b91395006e201804908be19840f681e9001a006c329938715b206b438f40cdac0232ea065c0db082a53fa05ac1cd1932012422f863503862e1a042c5f727c90086a11820b00860a9200ec0812782014c36c8c8a802f005c03f801d002e32ec1c48cc51046049a00ec3891846005e6158389198a012422f803328d6398c4d893a719561c746598cc100a61b6465386fd08263d547469105024a46b4766400f81ee2a2406680f7022a102c007865f003a196432880170042172c390861d0332513c29d85330da229fc97f871714ba263452880cb010a26dc3598ae28043197c33186670cb219446f38a7f022a003c207865f0cc60084333840d003a194400b94ad14f6012422f95dd260a1cc42e080df131a069452e871f1c46537c30980b501aa36140be815883330334aad8114819b012422f80cd00660454007865f0ca206e429d93c3033213d430f925d058e1c7c88d41b9819a0454207840d037214e476241b980920334019800f0cbe194438c89c301be083c0dc41ada7460322066c04908be198c07b86510f7a0454205800f081e197c0108667081a007432c80171bce29ec5448a7f14da52b441181ad2bba07f439880cd0e3e29744c68a5129be02d42098d851e1206ec0ac41bd813a4094195902e81ef03dc0de89d481ef03dc4868114837b103408a95b101ed06b608a840d260a2a3207bc049001e0074064845f0ca203dc0de81ad0092197c328871881ef06b4024845f0cbe194407b81c90e3207020e4c0491ce50706007801d01921ce20d6c049001e0074064865f0ca206b417d83850e3e084c76041bd841e29820ddc78313a50566024845f001e1944152815908c105be0b7906c8373117c0f880f7106506b608a852f0e8213d20d4d031207e0cac7ab41a594f6147452e41a38516216a0cec0e10251065601993e8832700cc5164191832209d41398ebe83233aac13c8fa6831f)) (q (ReplayFast.packedGroup 6 0x2c494a8e990c3e0094019808f0c7a398c2cf80a52352053404d8f4320ea3ad20bdd295004a024a0bcc385198105d65b0806f1a45028693882fd047e188405040c984320324040809f075505a61a6834f0afd059678987e51e1d05060a0812b1f9a3e64640825b1f7101c6758826f1d7d01465478b1b00e22cea027c051009d050e0528139828604e4136826f02c73c2c789856b1d51057e52a89f904c23f0479e856b1f9105565dc8155292e133412b8f6f0ad6426a09cc13904f228220aac1790312282200bc017119d0546024845f123249c439c4145a986076a0a1d497099a09c47c390e30ad643da0a0c1631fde3e741358fcc809b012422f801b060a01343a24133814a038e0a78153161d013600d930b073a038c0a3801b060a00fc01980050092013416087870f16153c09a81330eca52941bf81d68267006c182803f057e038c0198005009204a477781dd02e20dfc0c38b5d029606e2026c0e3009a01243b2839d0742006c182803f00660ec40028135026606e4a4e817502962d7209acc2b1646052c5be4133801a24b43f787ed0d921b0c3d0824d00a5013600d83050099045ea4e814b021720a45ae40e380360c1401f80050092038c22f41098e8e512a071c0e30e7103d6379805281c746441f940e1812200945dd40d792e645c43d880d681b30c14002816b209225cc0b3813f01ae1ec43e888010f41035e66f80c481230094605802519de012422f831102ca33fa007c00f012103460078108818b003c0b440b9801e042a05bc00f030102ce00782f6812f003c514408d801e288a042c00f102101e6007807880f7003c03d4081801e06d203ec00f01c501de007818480b3003c8e44055801e1bc2029c00f0cd1008e0078022806f003c2a486210ac2110a012c2f9002f005c0128bc4802f00947318033000a005cb0d837f24a213fc29d854d080e2df4587805907b64efc5df8ba301ae2eca00bc02516fa4e9c0128e63014a00cc0028049006e4d1c2038b0f17460f945e087cb175e2dc40af8173002d00de01280370db23f44012804908be0b845df40259cc602940198005004a02345914025800a00949d1805316a2398c0528033000a101c9d38b4b00aa054c597838506f22cd41a18b172b2a16545aa853b278619042fa859b269d015600293a7169600cc2038e63014a4d8c484887507ca012422f80b7014a186458b81a7038e0edc1ec8b4480a74e8c73180a50066053420393a707922f541f28bff07be2fe40598be6808b01146b686b91a45011635a80c4804b4e8c73180a5000a2d9c024845f1a7e02dc65a81af182d005e2ca8bb2800b005c1c48025000a160a00bc00516fa0e0c1c480451cc61f040528049004a51ac38e8033000a117c00b83b901ea3d8487b4045800a318a012c00f004a014c2a489b1060a00141c1800d008a174408c83dd10221c3c275878e80a726c40028389119d009601280459362001406c4025860a012402a897f0ba226c4002838306fa0e24006804500a64ba401288a7280a04642bf81e7033e0574a8785f70bf20ebc0d1819c804b0e0c4d8804907fe0092029c3891362001403e8161257201dc08c4045801e17440248383159e00341c489b1060a117c0408ad91066027c3b28eef01a238f47ea804527e2014c2bf9505028203848f040818ba201241c18acf060a0204024845f1232034439c408180920c441c489b1000a01f40b092b900ef455c4674055800a2df2029c005023100d6329959e804b02e400b400585f20012010c02120b6096c854402184ea098c815401d806e00c400e86b70d6a347200ecfd71ac500160028389003a00cc381800f00420e0c1c48049000a029ca029423003a00cc00d83ff07620034057881b10321b9c2ce91c902060c4405281ad07f6012422f81f3006250ec0e18d6305c240fa010c01d00660e241c180050e0602bc024845f0712001400e838306fa00d401081c103e600cc381846100360ffc012881b10320b043ec892d033e20d434780a502a60fea010c00507060e2400e8035009200cc00d83ff22820d4c9e08af525720082026c0491d8100d600780350102458403b8005003a006c05f80c300920e0c1be83ff001a0c440da8145073a077a01ac383003a0ffc002801b017601241be8389006602a4012c00f001a46bc36c85db0102150c0fa8131009a00d47e294ab0ace05ec6e7936f0da61a1408e808500432064381401d8712001402480210db2020400e8035299e150c098401d809200741c18021235e117c41980050712547c0708406804300741c180490042378c37f4021801e00741c1800d07120014024845f00aa027c0108d79015202048ee8567004a03a402981f3012e42e480e40e981d2413c1ea90be81d303a41338275219903a682d826f2075025e02983b9006d015600e838907060014024845f18f2015449682bf02510156040805302a200de5ba8bbd0d6e2e82010c00f003a0e0c006837d000a0124640809f004201dc03e91dd036a159c0a283a3006e37b40a1403786fa00140248bb529450086024892d057e04bc26182491de900761c1800500920084519871d07060124010845f270e28cc6c0801d00aa130c01b812e80ab003c1c1800d06fa00140248077004a528c2b38fc504910076024845f070600840028389270e28cc01a8c8b05c6) (q (ReplayFast.packedGroup 6 0x98675c82b284bf3c4487a827320bd095686380ee8043008412f419383260a74012419383260984731825525324d1c01982fb0506012486380a50fc62a9456f8aab2b222bac75c830f1e1a2a5c1c18b7a84c34d1c02480fb218e398c0528255253200cc130838300121ea417d82831da207ac0c0813884c30bec94c80fb01164d1c02490c70066101c08082c317f50956731934700ae1f8c024803315aa095413080ef268e0124863825926160092130c04903e228cc18290c684ab093ca7541838dda05063468070820f01242e5861d020d04069a3803314ca0a943468057016a18748e38a80816b299402480a5255207ac0aa4057843a0122004c0b10092040402b81810136033c12480090c9a070c88d4057816a4d1c024805701f6431c02b80b502024a640a084030201050607d80b114ca26440a080a3113a2fea0a0c6ed0385040605894d8816b02d41358141009202c40b7810104da099c12a8f9726d63aba080cfb904c2096c758936b1f3102d605a81410306012402b80fb0162100c1d293fd2c0a002c080879f0f320eac2ff90d9010e082c507807e820302c405a814108060e940c183190092002c02b80fb040a021a005c09b019e002c080426b8162000205ac0b1016a0002115c22b0c9e44520a0c2fb00ae01240588c2b05be05040958fcd1d622614135414180ae012461582df05f602c40568249028202c48a5426b84f23f4a104ce4304b639020c1c18302e2064c65d418386fa060c5c482090a960b2402b804901f609aa104c05701f60a1c390853904110a1e02b804901f609ac052418382e232ea05ac0b5002a2e2202bcac5050e0c1400280b1080e015c1c5817107ae060c5c240578162356c143914b0162015c5c44287800a586c463802484132cbc562820917c109162a7916c84831f4c1204045808a2aba083c107048908c61188048845308a4024409783da025a0cac195004906d60da804881a7034c02441c38386012207fc36f01fd07be0f7879900a50a1620289ce816716a40594283aac64aa495a899084eb17dc1d6426b97c22cbc02d8ac4838b09d413581c51cad09ae135826f1cb109d673a8e5d04ce3a020e2c2751cd904ae0e2812b04da415a0e2c12b1f9a09cc7cc4117863a0cea07ac59d2bf103b60588033022d025e34f80f480f303b40e28079012d0a0605090c6847b0a0411e41c187420702140c9d919020e8442e427f8fe215cc3e041a9835209f613e8f7506523dea13ec3271d3d02f605e8deb1ea109de25f84b084e31e64b1c426580763d94a25425180aa0eba110cfa31fbe0ca480741e58c0658141d741c58f6215e20dcd06f0ece41aa0d6cdaf1b4e0c9c6dd41a7807e0e740f24179a0423d4c195901a81cf36bc6dc82691b3102c601980b1007e32ea058c03f17120454058817901ce00fc0d694df0e461cf40d38ac50c7632ba0d3c115016200fc8ac8171029300141c540d78e1e13ac95b40b182e200fc64a803f199205e40738221034e18540188115009200fc01980b1000a2cbc00683b107a24b840d681b912b221e4182814710da071406b8148844300fc5c440b1807e2e24110803f158a05e407381a70c2a012401f83b1016207144358d0f25c23322110c171007e32520bcc03f00322e22073c03f17c101be379806e816b039c5dd405f876e33fa02ec05f00ba007a02fc01f0c6a1c0c024805f077205e202fc01f003200c431a8049000200fc00d80b50442380c0f9805f0af23a3c3d181470e364b0202fcd71003e18d40008e030032088401f80b50c2a05c4672804907a2348c21a82b715ca001402f40a184a20282064c25101910876128821c84b30944763401184a2004212bc2510931093e12888a6806b094401a424984a251220ecc25103b1091e1288c20820f0944083424584a2335a08fc251023d0126024845e805f094401741ab84a206aa11cc2511769065e1288196846f09443b2421984a20862119c251077908c61288348814f0944053422d84a25702115c2512c0d08a6128830284470944938421f84a2463a10dc2511f8d085e1288e5a842b094492e421384a22d02108c2511961083e1288eee841b0944175420b84a25102103c25112f90816128831683cb09440f2420384a2328a0fec251095d07d612886fe83d7094465041e184a226220efc25106a5077612891ae83b709441aa41d784a20daa069c25101a5075612891ac83a709445c141c784a24bda0e1c25114310706128963e836f09444dd41b584a249820d7c25129e5062e1288d7483130944962418784a24f020c2c25128190606128942282ff09449c0417b84a246420bac2511c790536128910a81b7094489340cf84a20832065c251041d026e128820a812b094438e407184a21c7a037c251049d007e6b28025009201bc067803308be007c75a8bbf004a01bc02480cf08be007c01983b919821c7404d8385012a023ca5f911b055e01c204ac04908be2efc0378025003e036c5b0814d077233046b883851ada34e406581b71fea1874aa1817507ea02520a6c02515fd036e024845f01b60ee41c18cc081b7033c00f80331d69032e19a84ab12ae036c428826f23ed01be74c929503c64a545df804908be05ec058814d034e3fd429f85cb0e42513c27f817f1a42351c03780ca82ff06dc7828d22829b012422f8bbf02f6) (ReplayFast.packedGroup 6 0x18e058803307622d8475d83fa807b537c45d805c80470d443e08575259a12d4a82827f001a067c0ae8161022a008c0da803d00920ffc202811e807b00cc00d80051aa200f4afa402386a212d43e0815d0256018c34187bf00d20584a7682fb001a04542b092cd04fe01241ff837d1e3e045c125802300f611043be88c882570bec1a887c1022a0584966804907fe047e002837d044608640c4824b044a0b42031c11506a21f040b082fb001a067c0ce819b0ac24b3413f804907fe02e40ed837d2a2a045c1258023023e16cc4e48063125a049e5fd8050823f35f4a49411785f6011c4f989c9020f041c1694113827a0f641d741078e6a1cec1a8800d00921a2466f81ef0f2e041c02083ff022a0ebc2ff962d000a0a02083c15b00920bec50340958986025202cd11110321b9c02c40fd8092005c0ed804c80e715240264029805201cc570806d169901ce0148b2500e62a5a075c1c90405009e01380fc81973bcc75440578066006457d405180322aea021d0190092010c028818d080609ac065877b107e03ac0898051020e01240f580a507c60634201826b01961dec02192a900ae045c9dc803305621d2c76e85570ba64a1c2fb93fd103216b423d8187067a047c84b8a9b02c5047e0be81a50796049a089c2f90319032e0c68403050d014602181170066014413389908187431c0244051822e00cc201826b022632da021c1172772406409580510086047c06180ca823f04ac02880430227045c024803302264362065d3a3025601440218117009200cc08f40c3815a14fc9a38e99009200cc0618039008207147a780a50db2013c0748b750db632d458e8b608087010c065412b8a7e187c08b8049006604ac4c882a5020e24c426a8af50462492419e800a8257187c08b80490066100c135863d056216740f88819231a2bd2028c1250a8e187c08b8049203200cc318812b0806044c31e94d70b2e16742cf846f21b23a6429f808b268e0124019824902420cf41c780508257193430f8117009200cca6b825902dd049630f863e822f005c9a380490c3e00cc31e863f0b3a130c08b868d07ce207420382b1010d0486022826282333a6486341179292095c3fe881681d70494863405181d60142087c6f30dce28ca075caad14e2584a038caa70033201c03880191bca18d40808b0280e301c454b401980320e14562401981d600640248117063e01c40874117a52a03ac00ccaab154a006457c40eb809205cc0759295154a0ee40a5837f15960f4463e8af881d701c40248117154a03ac1dc81b10869045e18f810f8066398c579816b218e2a94017961c8203201c4108193003d03de00b80b5a18e27ca038c807071201c40498193160501c61c488071bc9012e2cb85f3072218e420280010c0a180c2b285671b5a096c6d98c8102260bec1428702802307b402483f90021011e0cc81cb04ba094c6cf402f84c23ae45d74017808e1bb402480710d161a24340868d0cd602543a7802f002e012c019803f01620d1c1ce839b017a1014710930b016a1d1c05b82691f423e947d587e501ee03ec08082ef1146128435f8243089e3ea43ba8fa282033e94054822f04ca3e5415f812c81ef01241348bad06fe08947ca8b8b045e2b1c5b940b79d863aac1948eb2816b1a043468389033e02a4467404b808e1bb40248071012a005c17d868d02560122023c141002e0124025868d019606048c6828b043a011c0878290808f012401781410096011c0c083790d1a032c0038225070a08748c681e9024203dc00b81d9022e1e0408080b5000205a405b8194822f012c024868d046603dc00b8117060a04c208bc04905f642ba025c0490282045a023c0490282005c043801702820124127868d0196012c023815504ea04641a7963882ab012419e8180823309d41d284030231032e06580488283012401f8181002e037a090c6e7002e03dc3bb80490282074208cca6500924164025804702aa029208bc087002f012404a8049002e00e4863823702420014122820f0dee022494c8ed70001005e02480170d1201c43768210802f012407b824f0dee431c00282450426005c1bf838502f60a6200bc0f7009200bc8638005048a084c1078117043e20dc0208175067e398c1bc82150346089408c8016832b52741db94b2802f0c1437b8049025e4c4c00b4119860a1bdc024819502324c4c2f2419587ba0e9208bc0f70092093c86386f7048a084c08b829f032a084602490c701ee0c1437b82451db1065602480f7005e083c1bc8225218e0c140ca824f0dee0844376930b00a61a04144429f860a0654002838b1c2a002414ec04900020ee4a4e4117853a0de408b429d80120c6c19042999e8a0022144c92d119d091614c828904890a6601f8049218e00140bd8213068e093c9b580b100660a6418c916906fe03b4467829b83e63ce214cc03f0092431c002817b26d60a5e05e80b0848b0ffc00d8049049e0d1c8638213007e00140bd830501a6541434486e90dce0dfc1229465061a0ebc2fc9638852b3dec1298f7285270a4c29385251a3d0a4e56f852115f109ce1398a5484c73a5c73f82631cd509ceb18827313f10a460af80a4851b3f0c7f5825b1f450a2e346804701950a1e320863f0b3a4e4a141c049004a431a135c81d1036167453a42678092431c019948f0049)))) (q (q (ReplayFast.packedGroup 6 0x41a401f804d008b011409a83f2808b027c0e080b103e601140f08a4b096501163c7805d05c240e481e8763207500b60458d7c804f0b14605401b822a009c031801a804f006c0ed803f0f820e841cd809f0006009c37c90c71b8e10ac2ce83f324ea03b2013c03f009a188401382411031009e00280ed07e5006e1ce801b004e028c1638739005a046c3c5803c805b02c411180bc804f006c39c801b073a02c405e809f004e0e841cf803f008205d417e8223000a1d1c0b586210af2022409784b3051e1662013c02700361ce41cd839f0742006c01686f3007e0034019809f02ea0bf402287030c6203440d58694805b00cc8888052804f006c1ce82968037001c024803f03ba10140e6801b058e009a00dc049007e1e1c016801b006e235c0db4027880a00fc02481dd030e001c106803303fe009c5fd82c729be014e3c38702804f0e841cd803301320562003c39d00a600fc024818703aa0dfc05881dd019e026c0ef864b000e08940134053880a0e6c7a08049016200cc029805d2866380a029c39d07424aec02286c9012e1e2c0398151052d0116024839d01621e3c03980670179009e04180aa80431a2404a401f8066010c012801f252a039402490c7002e064200fc01f008618d466281011991007e024801f0772010c31a8bc102022f1200fc0e51cc61f04019801f002e187c31f84bb1d32398c196401f8066012407780270092071c07c801f01d24d1c01980490a7e1b640228020803f0124013801f1cc6003401982b10f82036412c914b055603a430f853f1d3218f436c838b1dda0c4c02940d98dea012400f862d0806093415580e90c3e3a6431e80d901ea0e2a074c0430505007e01380490066101c06780f301f228cc04f81c30caa043c00f87870f16152c36b401f8066043c02180490c6a007ca8f8a9d01d103e600b84c3024903ce01380490066033c2038991002e3a641ef838a81cb009c0678048812b1bb44a440278092025411680430c6a03ec00f80f300660254348868d0d0e012410b8025020e431c07280f917ea0ac401340f98092431c05281130f5203e2089c049218e0614662802f02c9041e021863501f6007c07980950d221a34343804903aa085c326864b24563a643a68bf5014a041c13d8cc4820f0bb40a7875081f703cc01980950092085c0218025268e064c0048049045a092405280f9975a58745e040f380660254348868d0092075410b8043004a0dfc2ea8229014a002c116813908064a5431e91e103ea009a04ac095006603e402180250092095430f9347252a03ca07cc043004a012407c869501f6431c26384bd0c7d03ee024803301f503e6024803301f203ee4c88ecd05f600cc0f889910086012431a801f05621d643b0825e81f3398c02180250092431c94a87c081e74a1c36c409580661a2400b861f2af63a6431f8049001a192c327808d012a1a2c344816b04e60292046c08d002d03c6387808481cb24fc07280eb8286012203bc18900ed0396954853f126103660a681c904b1035e27780f1047d02a61ce81fc8107020c7a58f3b1c72055c7a340838152035c1958fb70106394a06bce471f5e055c7ee40ab9fc63d34195901481030204128407b80aa1a9c97c40138352004c0bc822f00f5004e13e8235044e02aa007c00f0025034e13482531d41030630281e48173054c05240ab9ed241cc1959084815340441958fe08107055c803406f807e01ba03dd05d1ebe0cac821406f873a053407540678e7224641114061800a05aa028c03f0066019470683fa808f001441b40378162029405587a900622f02016d4df17ea0172011d0d51ef20cac85a40138666264a007c26904a60ccc750400386a2003413f80030fde0e240078013022a05ac08480fd0aee150c51c8078802700ec3a38082801f000c3f784050092076c1a88033001e08ec0548e02801f000c1c4804906a20034007817b106e045406c8204801f0ffc00187eb26821fbc1c484050092076c1a8800f125a008c0288bfb005a1d1c009402d80061fbc202804903b60ffc31980f302a2284400b810713b2070416382770f19008e0248d350252039400b80fd13e601bc3c34013809201445fd8151140e0b1c05180f92612005a007c3ff00061fac9a0837f0fde0e24202804903b60d4413f800d004600b40078037002601840ce8126806f019c02494c3028a4e143c68a11002e16cc2a48047057e049a016c049000e530c0a2878d002e15240288bfb057e281a011c0030fde101402481db0151000e00182fb0092076c1a887c10e9e008c2b08569259a12d413f80b1001a04543a384ef00f6010441b817b044604ec09f849501f6035c01b85490f7e4b1c3ca8113005a08f42d9878b0f1e111c1638465240900b66d78db91b8a07e40f981f705de00b420e407b86a2008c00182fb0092076c3e080b907fe541439c80d3280a501c3ca8a0700d2012417d80b100660e2c0b880572082233a034cd350a920804096813b057e0ddc1c5400386a254140da800300921014031c1db0e71000e0118351106e000c102804880070d4401180412c5a20dca8281b50f8215d42b092cd096a051c024817f042610142448115015a06d4058803307621e8c3a288c9074212cc01e82c70582200c0979249000601ac03183fb018206fc43788ad066e0d7c0dc87711f69) (q (ReplayFast.packedGroup 6 0x1bdc0154001867a0002004c7ff00b100060068001007e0122000c0010022012412383d900990006024800d002605c40058049001a004c01880010022100c02382b105f6537c0324001809200040048041001a004c0b8803b0045000e001812080c3000c0af405f8006032202bc00301b9014e001823080a3000c1d4404f8006452a026c00323c1011e00183a4808b000c20340418006029402481d5068a57240aa813880770604024400980fe00060018011009200040098041007600240bb80148083000c0248001007f004c0b8800a8077000c024803b0002004c0b88023807e010411680cb04da008a020d125009100fe13c826f007e3b9419183251d4605fc778403f84de09e406d822b1de20cc47514013802632ea01dc003009207540088017035e073c3108e250b021e54053800922ae0a7200ac009019900460018001002200545cd401180760f9c008403b8006000402483b3076e2e241c2949c806f000c14640339b6a096c6d7402d8006021a014c183268e0efa008c0031efa010c0008049005200544e580850c96193c17d808d1f3e00443438a32802b012400a805e8053000c000818f076e0fea007c00f02320122007c049218e010c31a853f0052003c08080c31d3214fc027402b800605ba013c0031db1008600182fb1321006e1c1837d0631006600190d880270ee45dd400f870a007a006c0030001001e001911a800b03ac001c003000a43e40244005809210140038bcb0176000e0038049080a1d141ff84050092000c00780130162005c0068389000a01445be8b0f03e641040388d350992179c052814f1e7100160068389002e101402480030026001c05883b10032006c0a580050992179c0528031105a038402b401b801a0e2400c837f002e0ffc0248003001e004c0588033152e2c8c5728d3503e613242f380a50062054c0488b5f16660f447ae4019880a01240588111080a012400180070162052c022400d880a0124001801300660084467400583f6034c4c940038032012401f80170056010426480050df2000c06b40058032005c01584cb0992130c056802d07fe101400d8147001e004c01f8005025e210441b816b01aa04ec006800500660ec4a4e8027021606fc749925a801b005c0248007007e003408a89730b9e37741d780b300aa01ec3d880c5047100b600c8017080a01240038a07027a182c2ff803f008e028200dc02b009200fc006804107fe01f403b4019800e05b2007c019001e00ec0cf8007007e003402483ff005605ec420816b2c5a006c08a83af021217f403c401b801e067c01580ad00d6004c05880330762006a015c00701bd0066007803b033e001c01f8049080a059c1028a06801f10140038049009a012400387450092001c503803f001e00643e0862100d6004c0588033076202b4264930d0037042c75d949c8033001c0248405140e003c1ff8405022a0064003803f06fe030402487ef0fd61fc41c4800d007200b409180bf00361a24264893304e258e432b880101020ebc2ff802a8037004c003809d0f1e006a016c813032d00662028049000e005c07e80b4801f001c0248405009a003c1c48049016245c405280e300320a6c5be4019816202940718049006600c414d8c62801f1014024802d002600dc00780ed034215f400c400f880a012400380b1013a005c3108a0f001e07ea026c0170e8901163b78f38805b001c02484051db5004e02483ff080a01140168007007e00340588033015e045440c859d0fb2013400b80f100b250141fd8103017200dc009404d87fe00fc05788190b3a38542028045005a18c400380b113e60134102821b297a1f040de404d807e0522022c02d000e00fc057840507fe206408a859d0fb203fc67185f90366011400287fb106e50144f94045800e00fc05784050c620a04503402d87fe3df200cc007000a03da009c2951ec5001e0248405000e276400b8013013e12e426584c901520704294802d0032000c2bd4019800e005c00984b90996276404f81c1015200b4508860d007e4dac0588019035900b600b84b9099614a4264803f26d6461414b801980c2088a009c007007e02c400981af003205ac11f838901521f0401b8e2100ea02da00cc007007e004c0d780e7000e005c3108561007e004c0d783ff00322764058803300de04dc13b800303ce37748c2859d1032388405b82210e0604340348de480330e8408a401380320ffc003803f001a02c40c08115073a0e84009802d00b21a2405e402d8066233a009c115000e00fc0c0801907fe005c00680130e1e0214010c0b103e63e6405881f300660b7c6f2800501da3ce2009c39d007e060437680b100662504010801305824444381401987fe001c058803f00660dfc7be81a703020064010805d03520b846384019800e00fc0c080191e723a741348f3e80330e240038017016200fc09a801922e204ca00cc1150742001c01f81810712005c4ec8a110fde00643c682770a82152401640198fde001c50883ff022a0e8401f81811efa005c4ec80b100660b1c16087751bda04b409b85e7208200640634007808a018c003401b816200cc0dd8064800f006c0038114808b0ffc00d8115000e076c00d87ef0006006c08a839f013e07048348389007e23240268045218d013600d8389022a0e7c464809f0382) (ReplayFast.packedGroup 3 0x3c72009ce0300da2b92007c001005a0122005c001000a012407c802c800f001400b93470015001600080190091000e0498955011e016c0f14001800a000c024918d000e0a2c007801100020f64023400f8092001c00b8207268e4a5405281d300c100160018049231a003c0028013040e07ac10e80a5005e27e2009c00300020044007800507b2013c0228051055e0ac42ac803c801f012401483bf0017013c0084005800601248c681eb043a0014000833d003d001602984d50c3e1884008800508060132001c1ff009209241c1800b0092062c11482490dee100c19e80470022003c061853f268e022c001400b8092))) (q (ReplayFast.packedGroup 2 0x1c0c1c2801500ae0192002c005002e0004005800f098600440248007047200d401b80090ffe015402e870312d20a4a004c0490002001400b800b001e081400380a70022009c20180470036012c2618037001a00cc26580350416017c0ac803904120414009927522223df400481d7057637fc08e94f9003a) (q (ReplayFast.packedGroup 1 0x40248003009e00449a38017218e0082001c0071cc6029400f83850706010c002804900060f949c782af0685001e002804900220f6402282b129be) (ReplayFast.packedGroup 0 0xa000417c8002800b00040218024800700441ec80448003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35668 : (runProg 6 (evenMask 217) (s35668,get4 s35668 0) p35668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h87 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3150 109),(R (R Z7377 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z908,(R (R Z4364 u62 62) u126 126),Z908,Z908⟩,⟨(R u96 Z1653 96),(R (R Z5296 u62 62) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3467,Z7537,Z185⟩,⟨Z1126,Z4720,Z1126,Z1126⟩,⟨Z1890,Z5484,Z1890,Z1890⟩,⟨(R u113 Z2549 113),Z6852,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3708,Z7818,Z357⟩,⟨(R u96 Z1242 96),Z4900,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2050,Z5746,Z2050,Z2050⟩,⟨(R Z2756 u62 62),Z7007,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4016,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1449 92),(R Z5116 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨Z2206,Z5980,Z2206,Z2206⟩,⟨Z2882,Z7246,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3269 64),Z7409,(R u65 Z32 65)⟩,⟨(R u87 Z980 87),(R (R Z4464 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1769,(R Z5344 u84 84),Z1769,Z1769⟩,⟨(R u109 Z2360 109),Z6622,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,Z7601,(R u65 Z227 65)⟩,⟨Z1143,(R Z4764 u78 78),Z1143,Z1143⟩,⟨Z1961,Z5619,Z1961,Z1961⟩,⟨(R u113 Z2603 113),Z6904,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z3756,Z391,Z391⟩,⟨Z1312,(R Z4949 u84 84),Z1312,Z1312⟩,⟨Z2066,Z5811,Z2066,Z2066⟩,⟨(R Z2786 u126 126),Z7070,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u92 Z611 92),Z4096,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1501,(R Z5162 u78 78),Z1501,Z1501⟩,⟨(R u107 Z2232 107),Z6066,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R (R Z7300 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,Z7435,(R u65 Z66 65)⟩,⟨(R Z1065 u23 23),(R (R Z4546 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1819 107),(R Z5384 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6764 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z285,Z3595,Z7656,Z285⟩,⟨(R u87 Z1187 87),(R (R Z4811 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1984,(R (R Z5648 u62 62) u126 126),Z1984,Z1984⟩,⟨Z2654,(R (R Z6929 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1337 92),Z5006,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2087,(R (R Z5841 u62 62) u126 126),Z2087,Z2087⟩,⟨(R u87 Z2823 87),(R (R Z7177 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4166 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 Z1546 96),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u43 Z2248 43),(R (R Z6261 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2995 u126 126),(R (R Z7325 u16 16) u80 80),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7484,(R u65 Z126 65)⟩,⟨Z1103,(R (R Z4666 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1866,(R Z5409 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2517 113),Z6797,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3654,Z7777,(R Z323 u23 23)⟩,⟨Z1214,Z4875,Z1214,Z1214⟩,⟨Z2003,(R (R Z5700 u62 62) u126 126),Z2003,Z2003⟩,⟨(R u49 Z2688 49),Z6967,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,⟨Z1378,(R (R Z5052 u62 62) u126 126),Z1378,Z1378⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5862 u62 62) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2851 64),Z7198,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4236,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1604 96),(R (R Z5245 u62 62) u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u45 Z2299 45),Z6336,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,(R (R Z7348 u16 16) u80 80),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3215 64),(R (R Z7383 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z929,Z4436,Z929,Z929⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5304,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2326 109),Z6578,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3495,Z7569,(R Z191 u84 84)⟩,⟨Z1130,(R (R Z4724 u62 62) u126 126),Z1130,Z1130⟩,⟨(R u109 Z1918 109),(R (R Z5501 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2553 113),Z6861,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z3715,Z7844,Z365⟩,⟨Z1255,(R Z4910 u78 78),Z1255,Z1255⟩,⟨Z2054,(R (R Z5750 u62 62) u126 126),Z2054,Z2054⟩,⟨Z2763,Z7017,Z2763,Z2763⟩⟩,⟨⟨Z559,Z4036,Z559,Z559⟩,⟨(R u96 (R u92 Z1458 92) 96),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨(R u43 Z2214 43),Z6000,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,Z7262,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R (R Z3287 u32 32) u62 62) 64),Z7417,(R u1 Z38 1)⟩,⟨Z992,Z4494,Z992,Z992⟩,⟨Z1774,(R Z5349 u84 84),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6717,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3557,Z7623,(R u65 Z239 65)⟩,⟨Z1147,Z4781,Z1147,Z1147⟩,⟨Z1966,Z5627,Z1966,Z1966⟩,⟨(R u113 Z2614 113),Z6913,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3761,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1316,(R (R Z4964 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2072,(R (R Z5816 u62 62) u126 126),Z2072,Z2072⟩,⟨(R Z2809 u23 23),Z7119,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4114 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1515,(R Z5167 u78 78),Z1515,Z1515⟩,⟨(R u107 Z2236 107),Z6198,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2962,(R (R Z7304 u16 16) u80 80),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,Z7453,(R u65 Z70 65)⟩,⟨(R u87 Z1072 87),Z4600,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1837,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2505 49),(R (R Z6770 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3604,Z7665,(R Z294 u78 78)⟩,⟨(R u87 Z1191 87),Z4844,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1988,(R (R Z5652 u62 62) u126 126),Z1988,Z1988⟩,⟨Z2665,Z6935,Z2665,Z2665⟩⟩,⟨⟨Z460,Z3821,Z460,Z460⟩,⟨(R u92 Z1345 92),Z5026,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2091,(R (R Z5848 u62 62) u126 126),Z2091,Z2091⟩,⟨(R u87 Z2831 87),(R (R Z7182 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4178 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1572,(R Z5203 u84 84),Z1572,Z1572⟩,⟨(R u43 Z2252 43),(R (R Z6276 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2999,(R (R Z7330 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z139,Z3439,Z7504,Z139⟩,⟨Z1107,(R (R Z4686 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1876,(R Z5414 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2521 113),Z6812,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3671,Z7782,(R u87 Z332 87)⟩,⟨(R (R Z1223 u23 23) u32 32),Z4880,(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨Z2018,(R (R Z5707 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u113 Z2712 113),Z6974,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3881,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1387 92),(R Z5061 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2155,Z5867,Z2155,Z2155⟩,⟨(R u64 Z2855 64),Z7210,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4248 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1608 96),Z5257,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u45 Z2307 45),Z6368,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3080,(R (R Z7363 u16 16) u80 80),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3248,(R (R Z7390 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),Z4448,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1731,Z5309,Z1731,Z1731⟩,⟨(R u45 Z2330 45),Z6585,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3501,Z7573,(R u1 Z195 1)⟩,⟨Z1134,Z4743,Z1134,Z1134⟩,⟨(R u109 Z1931 109),(R (R Z5508 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2557 113),Z6870,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3721,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1287,Z4931,Z1287,Z1287⟩,⟨Z2058,Z5792,Z2058,Z2058⟩,⟨Z2773,Z7031,Z2773,Z2773⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4052 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1468,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1468,Z1468⟩,⟨(R u43 Z2223 43),Z6008,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2898 49),Z7276,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,Z7423,(R u1 Z42 1)⟩,⟨Z999,(R (R Z4508 u62 62) u126 126),Z999,Z999⟩,⟨Z1780,(R Z5364 u84 84),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6726,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z261,Z3570,Z7637,Z261⟩,⟨(R u87 Z1178 87),(R Z4793 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1972,Z5639,Z1972,Z1972⟩,⟨Z2628,(R (R Z6920 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z405 u80 80),Z3765,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1326,Z4990,Z1326,Z1326⟩,⟨Z2079,Z5825,Z2079,Z2079⟩,⟨Z2815,Z7141,Z2815,Z2815⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4128 u78 78) u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1519,(R Z5174 u78 78),Z1519,Z1519⟩,⟨(R u107 Z2240 107),(R (R Z6240 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2975,(R (R Z7311 u16 16) u80 80),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,Z7457,(R u1 Z89 1)⟩,⟨Z1095,(R (R Z4616 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1850,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3632,Z7680,(R Z298 u78 78)⟩,⟨(R u87 Z1195 87),Z4854,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1992,Z5682,Z1992,Z1992⟩,⟨Z2675,Z6944,Z2675,Z2675⟩⟩,⟨⟨Z477,Z3842,Z477,Z477⟩,⟨(R u92 Z1349 92),(R (R Z5034 u62 62) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2095,Z5854,Z2095,Z2095⟩,⟨Z2841,(R (R Z7186 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),Z4202,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1591,Z5214,Z1591,Z1591⟩,⟨(R u107 Z2272 107),Z6300,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3028 107),(R (R Z7338 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z160,Z3455,Z7513,Z160⟩,⟨Z1111,Z4696,Z1111,Z1111⟩,⟨Z1882,Z5435,Z1882,Z1882⟩,⟨(R u49 Z2525 49),Z6823,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3679,Z7788,(R u87 Z336 87)⟩,⟨(R Z1227 u32 32),(R (R Z4887 u62 62) u126 126),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2038,(R (R Z5730 u62 62) u126 126),Z2038,Z2038⟩,⟨(R u113 Z2719 113),Z6980,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z3889,Z512,Z512⟩,⟨(R u92 Z1391 92),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2178,(R (R Z5871 u62 62) u126 126),Z2178,Z2178⟩,⟨(R u64 Z2860 64),Z7223,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z883,(R Z4294 u84 84),Z883,Z883⟩,⟨(R u87 Z1612 87),(R (R Z5266 u62 62) u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2313 109),Z6404,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u92 Z3094 92),(R (R Z7367 u16 16) u80 80),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3260 u128 128),Z7399,(R u65 Z28 65)⟩,⟨(R Z959 u23 23),Z4458,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1754,(R Z5319 u84 84),Z1754,Z1754⟩,⟨(R u45 Z2336 45),Z6594,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3519,Z7597,(R u1 Z213 1)⟩,⟨Z1139,(R (R Z4752 u78 78) u84 84),Z1139,Z1139⟩,⟨Z1950,Z5604,Z1950,Z1950⟩,⟨(R u49 Z2576 49),(R (R Z6885 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z380,Z3735,Z380,Z380⟩,⟨Z1304,Z4936,Z1304,Z1304⟩,⟨Z2062,(R (R Z5805 u62 62) u126 126),Z2062,Z2062⟩,⟨(R Z2782 u126 126),(R (R Z7059 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z593,Z4076,Z593,Z593⟩,⟨Z1490,(R Z5145 u78 78),Z1490,Z1490⟩,⟨(R u107 Z2227 107),(R (R Z6040 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,Z7428,(R u65 Z62 65)⟩,⟨Z1008,Z4532,Z1008,Z1008⟩,⟨(R u43 Z1789 43),(R Z5369 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2482 u128 128),(R (R Z6748 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z270,Z3578,Z7652,Z270⟩,⟨(R u87 Z1182 87),(R (R (R Z4797 u62 62) u84 84) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1979,Z5644,Z1979,Z1979⟩,⟨Z2648,(R (R Z6925 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1333 u28 28),Z5001,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2083,(R (R Z5833 u62 62) u126 126),Z2083,Z2083⟩,⟨Z2819,(R (R Z7173 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨Z676,(R Z4144 u78 78),Z676,Z676⟩,⟨Z1536,(R Z5184 u78 78),Z1536,Z1536⟩,⟨(R u43 Z2244 43),(R (R Z6248 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2988,(R (R Z7320 u16 16) u80 80),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,Z7466,(R u65 Z115 65)⟩,⟨Z1099,Z4636,Z1099,Z1099⟩,⟨Z1858,(R Z5403 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6784,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z307,Z3639,Z7703,Z307⟩,⟨(R u87 Z1199 87),Z4870,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1996,(R (R Z5696 u62 62) u126 126),Z1996,Z1996⟩,⟨(R Z2679 u84 84),Z6959,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨Z1353,(R (R Z5045 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2099,(R (R Z5858 u62 62) u126 126),Z2099,Z2099⟩,⟨(R u64 Z2845 64),Z7191,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4220,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 (R u87 Z1600 87) 96),Z5239,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u107 Z2276 107),Z6316,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3037 107),(R (R Z7344 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z174,Z3462,Z7533,Z174⟩,⟨Z1115,(R (R Z4702 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1886,Z5477,Z1886,Z1886⟩,⟨(R u49 Z2529 49),Z6835,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z348,Z3684,Z7801,Z348⟩,⟨(R u96 (R u87 Z1235 87) 96),(R (R Z4896 u62 62) u126 126),(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,⟨Z2046,(R (R Z5741 u62 62) u126 126),Z2046,Z2046⟩,⟨Z2731,Z7003,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z531 43),(R Z3988 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 (R u92 Z1440 92) 96),(R (R Z5084 u78 78) u84 84),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨Z2202,(R (R Z5968 u16 16) u80 80),Z2202,Z2202⟩,⟨Z2872,Z7234,Z2872,Z2872⟩⟩,⟨⟨Z901,(R Z4302 u84 84),Z901,Z901⟩,⟨(R u87 Z1616 87),(R (R Z5283 u62 62) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2317 109),Z6476,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3121 45),(R (R Z7372 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3151 109),(R (R Z7379 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z926,Z4422,Z926,Z926⟩,⟨(R u96 (R u92 Z1656 92) 96),Z5298,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u109 Z2323 109),Z6528,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3488,Z7544,(R Z188 u84 84)⟩,⟨Z1127,(R (R Z4721 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u45 Z1892 45),(R (R Z5486 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2550 113),Z6853,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3710,Z7819,Z359⟩,⟨Z1243,(R (R Z4901 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2051,Z5747,Z2051,Z2051⟩,⟨Z2757,Z7012,Z2757,Z2757⟩⟩,⟨⟨(R u107 Z551 107),Z4020,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 (R u92 Z1451 92) 96),(R Z5119 u78 78),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨(R u43 Z2210 43),Z5984,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2885,Z7258,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3270 64),Z7411,(R u65 Z34 65)⟩,⟨(R u87 Z981 87),Z4466,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1770,(R Z5346 u84 84),Z1770,Z1770⟩,⟨(R (R Z2381 u78 78) u126 126),Z6624,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,Z7603,(R u65 Z232 65)⟩,⟨Z1144,(R Z4765 u78 78),Z1144,Z1144⟩,⟨Z1962,Z5621,Z1962,Z1962⟩,⟨(R u113 Z2604 113),Z6905,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3758,Z392,Z392⟩,⟨Z1313,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1313,Z1313⟩,⟨Z2067,(R (R Z5812 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2787,Z7073,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),Z4100,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1510,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2233 107),Z6068,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R (R Z7301 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,Z7439,(R u65 Z67 65)⟩,⟨Z1067,(R (R Z4548 u62 62) u126 126),Z1067,Z1067⟩,⟨(R u107 Z1827 107),(R Z5385 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2490 49),(R (R Z6766 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z286,Z3596,Z7657,Z286⟩,⟨(R u87 Z1188 87),Z4833,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1985,Z5649,Z1985,Z1985⟩,⟨Z2659,(R (R Z6930 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z449 65),Z3817,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5008,Z1341,Z1341⟩,⟨Z2088,Z5844,Z2088,Z2088⟩,⟨Z2827,(R (R Z7179 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R Z694 u16 16),(R Z4168 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 Z1547 96),(R Z5191 u78 78),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u43 Z2249 43),(R (R Z6262 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2996,(R (R Z7326 u16 16) u80 80),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z7489,(R u65 Z127 65)⟩,⟨Z1104,(R (R Z4668 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1869,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2518 113),Z6800,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z3656,Z7778,Z328⟩,⟨Z1217,Z4876,Z1217,Z1217⟩,⟨Z2006,Z5701,Z2006,Z2006⟩,⟨(R u49 Z2694 49),Z6969,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z501,Z3868,Z501,Z501⟩,⟨(R Z1383 u28 28),Z5053,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5863,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,Z7200,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4240,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1605 96),Z5246,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u45 Z2300 45),Z6352,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,(R (R Z7349 u16 16) u80 80),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3218 64),(R (R Z7384 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),Z4438,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5305 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2327 109),Z6580,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3496,Z7570,(R Z192 u84 84)⟩,⟨Z1131,(R (R Z4730 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u109 Z1924 109),Z5503,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2554 113),Z6863,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3716,Z7846,Z366⟩,⟨Z1260,(R Z4915 u78 78),Z1260,Z1260⟩,⟨Z2055,Z5751,Z2055,Z2055⟩,⟨Z2764,Z7018,Z2764,Z2764⟩⟩,⟨⟨Z565,(R (R Z4042 u62 62) u126 126),Z565,Z565⟩,⟨(R u92 (R Z1463 u84 84) 92),(R Z5126 u78 78),(R u92 (R Z1463 u84 84) 92),(R u92 (R Z1463 u84 84) 92)⟩,⟨(R u43 Z2216 43),Z6005,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2890 u128 128),Z7263,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R (R Z3288 u32 32) u62 62) 64),Z7418,(R u1 Z39 1)⟩,⟨Z993,Z4496,Z993,Z993⟩,⟨Z1775,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6719,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z244,Z3564,Z7628,Z244⟩,⟨(R u87 Z1175 87),(R (R Z4782 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1967,(R (R Z5630 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u113 Z2616 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z402,Z3762,Z402,Z402⟩,⟨Z1317,Z4980,Z1317,Z1317⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨(R Z2810 u23 23),Z7138,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4116 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1516,(R Z5168 u78 78),Z1516,Z1516⟩,⟨(R u107 Z2237 107),Z6200,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2970,(R (R Z7305 u16 16) u80 80),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,Z7454,(R u65 Z71 65)⟩,⟨(R u87 Z1082 87),Z4604,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1838,(R Z5389 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2506 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3610,Z7669,(R Z295 u78 78)⟩,⟨(R u87 Z1192 87),(R (R Z4847 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1989,Z5658,Z1989,Z1989⟩,⟨Z2666,Z6937,Z2666,Z2666⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨(R u92 Z1346 92),(R (R Z5027 u62 62) u126 126),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2092,(R (R Z5850 u62 62) u126 126),Z2092,Z2092⟩,⟨(R u87 Z2833 87),(R (R Z7183 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z724,(R (R (R Z4182 u62 62) u78 78) u126 126),Z724,Z724⟩,⟨Z1584,(R Z5204 u84 84),Z1584,Z1584⟩,⟨(R u107 Z2269 107),(R (R Z6280 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),(R (R Z7332 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z141,Z3451,Z7506,Z141⟩,⟨Z1108,(R (R Z4687 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1877,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1877,Z1877⟩,⟨Z2522,Z6813,Z2522,Z2522⟩⟩,⟨⟨Z333,Z3672,Z7783,Z333⟩,⟨(R Z1224 u23 23),(R (R Z4881 u62 62) u126 126),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2020,Z5721,Z2020,Z2020⟩,⟨(R u113 Z2713 113),Z6975,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3882,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1388 92),(R Z5065 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2175,(R (R Z5868 u62 62) u126 126),Z2175,Z2175⟩,⟨(R u64 Z2857 64),Z7211,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4252,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1609 87),Z5262,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2310 45),Z6372,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u92 Z3082 92),(R (R Z7364 u16 16) u80 80),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3250,(R (R Z7392 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z934,Z4450,Z934,Z934⟩,⟨Z1742,(R (R Z5310 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u45 Z2331 45),Z6587,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3503,Z7574,(R u1 Z200 1)⟩,⟨Z1135,Z4745,Z1135,Z1135⟩,⟨Z1939,Z5592,Z1939,Z1939⟩,⟨(R u113 Z2558 113),Z6871,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3722,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1293,Z4933,Z1293,Z1293⟩,⟨Z2059,(R (R Z5794 u62 62) u126 126),Z2059,Z2059⟩,⟨Z2776,Z7032,Z2776,Z2776⟩⟩,⟨⟨(R Z589 u28 28),Z4056,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1471,(R Z5137 u78 78),Z1471,Z1471⟩,⟨(R u43 Z2224 43),Z6010,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),Z7283,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,Z7425,(R u1 Z43 1)⟩,⟨Z1001,Z4512,Z1001,Z1001⟩,⟨Z1781,(R Z5365 u84 84),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6732 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z262,Z3572,Z7638,Z262⟩,⟨(R u87 Z1179 87),(R Z4794 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1973,(R (R Z5641 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2645,(R (R Z6921 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨Z1327,Z4997,Z1327,Z1327⟩,⟨Z2080,(R (R Z5826 u62 62) u126 126),Z2080,Z2080⟩,⟨Z2816,Z7142,Z2816,Z2816⟩⟩,⟨⟨(R u109 Z663 109),(R Z4138 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1524,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1524,Z1524⟩,⟨(R u107 Z2241 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2976,(R (R Z7312 u16 16) u80 80),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,Z7458,(R u1 Z91 1)⟩,⟨Z1096,Z4620,Z1096,Z1096⟩,⟨Z1852,(R Z5398 u84 84),Z1852,Z1852⟩,⟨(R u113 Z2510 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3633,Z7682,(R Z299 u78 78)⟩,⟨(R u87 Z1196 87),(R (R Z4857 u62 62) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1993,(R (R Z5685 u62 62) u126 126),Z1993,Z1993⟩,⟨(R Z2676 u84 84),Z6947,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z478,Z3845,Z478,Z478⟩,⟨Z1350,Z5036,Z1350,Z1350⟩,⟨Z2096,(R (R Z5855 u62 62) u126 126),Z2096,Z2096⟩,⟨(R u64 Z2842 64),Z7188,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4204,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1594 u23 23) u32 32),Z5219,(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u107 Z2273 107),Z6302,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3031 107),(R (R Z7339 u16 16) u80 80),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z161,Z3456,Z7517,Z161⟩,⟨Z1112,Z4697,Z1112,Z1112⟩,⟨Z1883,(R (R Z5441 u62 62) u126 126),Z1883,Z1883⟩,⟨(R u49 Z2526 49),Z6824,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3680,Z7789,(R u87 Z340 87)⟩,⟨(R u96 (R u87 Z1229 87) 96),(R (R Z4892 u62 62) u126 126),(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,⟨Z2041,Z5733,Z2041,Z2041⟩,⟨(R u113 Z2720 113),Z6988,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3890,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1394 92),(R (R Z5076 u78 78) u84 84),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2197,(R (R Z5872 u62 62) u126 126),Z2197,Z2197⟩,⟨Z2867,Z7225,Z2867,Z2867⟩⟩,⟨⟨Z894,(R Z4296 u84 84),Z894,Z894⟩,⟨(R u87 Z1613 87),Z5267,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u92 Z3098 92),(R (R Z7368 u16 16) u80 80),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3261 u128 128),Z7400,(R u65 Z29 65)⟩,⟨Z960,Z4460,Z960,Z960⟩,⟨Z1755,(R Z5324 u84 84),Z1755,Z1755⟩,⟨(R u45 Z2338 45),Z6596,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3521,Z7598,(R u65 Z221 65)⟩,⟨Z1140,(R Z4757 u78 78),Z1140,Z1140⟩,⟨Z1955,(R (R Z5606 u62 62) u126 126),Z1955,Z1955⟩,⟨(R u49 Z2579 49),Z6892,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z383,Z3737,Z383,Z383⟩,⟨Z1305,(R Z4941 u84 84),Z1305,Z1305⟩,⟨Z2063,Z5807,Z2063,Z2063⟩,⟨Z2783,(R (R Z7060 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u92 Z594 92),Z4080,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1494,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2228 107),Z6044,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2930 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,Z7429,(R u65 Z63 65)⟩,⟨Z1042,Z4534,Z1042,Z1042⟩,⟨(R u43 Z1801 43),(R Z5370 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2483 u80 80),Z6755,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z272,Z3579,Z7653,Z272⟩,⟨(R u87 Z1184 87),(R Z4798 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1981,(R (R Z5645 u62 62) u126 126),Z1981,Z1981⟩,⟨Z2650,(R (R Z6926 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1334 92),Z5003,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2084,(R (R Z5835 u62 62) u126 126),Z2084,Z2084⟩,⟨(R u87 Z2820 87),(R (R Z7174 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z688,(R Z4148 u78 78),Z688,Z688⟩,⟨(R Z1540 u32 32),(R (R (R Z5185 u62 62) u78 78) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u43 Z2245 43),(R (R Z6252 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2992,(R (R Z7321 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,Z7479,(R u65 Z116 65)⟩,⟨Z1100,(R (R Z4642 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1859,(R Z5405 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z6788,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z309,Z3641,Z7708,Z309⟩,⟨(R u87 Z1200 87),Z4872,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1997,Z5697,Z1997,Z1997⟩,⟨(R Z2680 u84 84),Z6962,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z485,Z3859,Z485,Z485⟩,⟨Z1358,Z5046,Z1358,Z1358⟩,⟨Z2100,Z5859,Z2100,Z2100⟩,⟨Z2847,Z7193,Z2847,Z2847⟩⟩,⟨⟨(R Z774 u80 80),Z4224,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 Z1601 96),Z5241,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u107 Z2277 107),Z6320,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3041 107),(R (R Z7345 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z176,Z3463,Z7534,Z176⟩,⟨Z1122,(R (R Z4704 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1887,Z5478,Z1887,Z1887⟩,⟨(R u49 Z2530 49),Z6849,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3688,Z7810,Z353⟩,⟨(R u96 (R u87 Z1236 87) 96),Z4897,(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,⟨Z2047,Z5743,Z2047,Z2047⟩,⟨Z2734,Z7004,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z542 107),Z4000,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1442 92),(R (R Z5085 u78 78) u84 84),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2203,Z5970,Z2203,Z2203⟩,⟨Z2876,Z7236,Z2876,Z2876⟩⟩,⟨⟨Z905,(R (R (R Z4306 u62 62) u84 84) u126 126),Z905,Z905⟩,⟨Z1617,Z5287,Z1617,Z1617⟩,⟨(R u109 Z2319 109),Z6480,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),(R (R Z7373 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3153 u126 126),(R (R Z7380 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z927,Z4424,Z927,Z927⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (R Z5301 u62 62) u126 126),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u109 Z2324 109),Z6574,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z189,Z3489,Z7559,Z189⟩,⟨Z1128,(R (R Z4722 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u45 Z1904 45),(R (R Z5492 u62 62) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2551 113),Z6854,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3712,Z7823,Z360⟩,⟨(R u96 Z1247 96),Z4902,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2052,(R (R Z5748 u62 62) u126 126),Z2052,Z2052⟩,⟨(R Z2759 u62 62),Z7014,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4028,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 (R u92 Z1452 92) 96),(R Z5122 u78 78),(R u96 (R u92 Z1452 92) 96),(R u96 (R u92 Z1452 92) 96)⟩,⟨(R u43 Z2212 43),Z5988,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2887 u128 128),Z7260,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3272 64),Z7412,Z35⟩,⟨(R Z986 u84 84),Z4468,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1771,(R Z5347 u84 84),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6656,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3551,Z7608,(R u65 Z233 65)⟩,⟨Z1145,(R (R (R Z4766 u62 62) u78 78) u126 126),Z1145,Z1145⟩,⟨Z1964,Z5622,Z1964,Z1964⟩,⟨(R u113 Z2605 113),Z6908,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z395,Z3759,Z395,Z395⟩,⟨Z1314,(R Z4951 u84 84),Z1314,Z1314⟩,⟨Z2068,(R (R Z5814 u62 62) u126 126),Z2068,Z2068⟩,⟨Z2795,Z7086,Z2795,Z2795⟩⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,⟨Z1513,(R Z5165 u78 78),Z1513,Z1513⟩,⟨(R u107 Z2234 107),Z6136,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2949,(R (R Z7302 u16 16) u80 80),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,Z7440,(R u65 Z68 65)⟩,⟨(R u87 Z1070 87),Z4592,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1828 107),(R Z5386 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2495 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z289,Z3598,Z7658,Z289⟩,⟨(R u87 Z1189 87),(R (R Z4836 u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1986,(R (R Z5650 u62 62) u126 126),Z1986,Z1986⟩,⟨Z2660,Z6933,Z2660,Z2660⟩⟩,⟨⟨Z455,Z3818,Z455,Z455⟩,⟨Z1342,(R (R Z5010 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2089,(R (R Z5845 u62 62) u126 126),Z2089,Z2089⟩,⟨(R u87 Z2828 87),(R (R Z7180 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4172 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1556 96),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u43 Z2250 43),(R (R Z6268 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2997 u126 126),(R (R Z7327 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,Z7492,(R u65 Z128 65)⟩,⟨Z1105,Z4680,Z1105,Z1105⟩,⟨Z1873,(R Z5412 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2519 113),Z6801,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3660,Z7779,(R u87 Z329 87)⟩,⟨Z1220,Z4878,Z1220,Z1220⟩,⟨Z2008,(R (R Z5703 u62 62) u126 126),Z2008,Z2008⟩,⟨(R u49 Z2700 49),Z6971,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z505,Z3875,Z505,Z505⟩,⟨(R Z1384 u28 28),(R (R Z5054 u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5864 u62 62) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7204,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4242,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u87 Z1606 87) 96),Z5255,(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u45 Z2301 45),Z6356,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3063 64),(R (R Z7351 u16 16) u80 80),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3220 64),(R (R Z7385 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),Z4440,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5307,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2328 109),Z6582,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3498,Z7571,(R Z193 u84 84)⟩,⟨Z1132,(R (R Z4732 u62 62) u126 126),Z1132,Z1132⟩,⟨(R u109 Z1925 109),(R (R Z5504 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2555 113),Z6864,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z369,Z3718,Z7849,Z369⟩,⟨Z1278,(R Z4918 u78 78),Z1278,Z1278⟩,⟨Z2056,(R (R Z5752 u62 62) u126 126),Z2056,Z2056⟩,⟨Z2770,Z7020,Z2770,Z2770⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4044 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1466,(R Z5127 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2218 43),Z6006,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2891 u128 128),Z7272,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R (R Z3290 u32 32) u62 62) 64),Z7419,(R u1 Z40 1)⟩,⟨Z995,Z4502,Z995,Z995⟩,⟨Z1778,(R Z5358 u84 84),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6722,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z247,Z3566,Z7634,Z247⟩,⟨(R u87 Z1176 87),(R Z4788 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1968,Z5633,Z1968,Z1968⟩,⟨(R u113 Z2617 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3763,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1324,Z4987,Z1324,Z1324⟩,⟨Z2077,(R (R Z5821 u62 62) u126 126),Z2077,Z2077⟩,⟨(R Z2811 u23 23),Z7139,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u109 Z657 109),Z4120,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1517,(R Z5169 u78 78),Z1517,Z1517⟩,⟨(R u107 Z2238 107),(R (R Z6234 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2971 u62 62),(R (R Z7307 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z87,Z3384,Z7455,Z87⟩,⟨(R u87 Z1083 87),Z4608,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1841,(R Z5392 u84 84),Z1841,Z1841⟩,⟨(R u113 Z2507 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z296,Z3613,Z7678,Z296⟩,⟨(R u87 Z1193 87),Z4850,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1990,(R (R Z5661 u62 62) u126 126),Z1990,Z1990⟩,⟨Z2668,Z6941,Z2668,Z2668⟩⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,⟨(R u92 Z1347 92),Z5028,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2093,Z5851,Z2093,Z2093⟩,⟨Z2834,(R (R Z7184 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1585,(R Z5205 u84 84),Z1585,Z1585⟩,⟨(R u107 Z2270 107),(R (R Z6288 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3009 43),(R (R Z7334 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z158,Z3452,Z7507,Z158⟩,⟨Z1109,(R (R Z4688 u62 62) u126 126),Z1109,Z1109⟩,⟨Z1879,(R Z5416 u84 84),Z1879,Z1879⟩,⟨(R u49 Z2523 49),Z6820,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3674,Z7784,(R u87 Z334 87)⟩,⟨(R (R Z1225 u23 23) u32 32),Z4882,(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2021,(R (R Z5723 u62 62) u126 126),Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z6977,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3883,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1389 92),(R Z5069 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2176,(R (R Z5869 u62 62) u126 126),Z2176,Z2176⟩,⟨(R u64 Z2858 64),Z7215,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4264 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z5264,Z1610,Z1610⟩,⟨(R u45 Z2311 45),Z6384,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u92 Z3087 92),(R (R Z7365 u16 16) u80 80),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3252,(R (R Z7393 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z936,Z4452,Z936,Z936⟩,⟨Z1744,Z5311,Z1744,Z1744⟩,⟨(R u45 Z2333 45),Z6588,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3506,Z7576,(R u1 Z201 1)⟩,⟨Z1137,Z4748,Z1137,Z1137⟩,⟨Z1943,(R (R Z5596 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2574,Z6872,Z2574,Z2574⟩⟩,⟨⟨(R Z378 u16 16),Z3724,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1301,Z4934,Z1301,Z1301⟩,⟨Z2060,Z5798,Z2060,Z2060⟩,⟨Z2779,Z7044,Z2779,Z2779⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4060 u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1477,(R Z5139 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2225 43),Z6012,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,Z7426,(R u1 Z44 1)⟩,⟨Z1002,Z4520,Z1002,Z1002⟩,⟨Z1782,(R Z5366 u84 84),Z1782,Z1782⟩,⟨Z2435,Z6739,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3574,Z7639,Z263⟩,⟨(R u87 Z1180 87),(R Z4795 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1975,Z5642,Z1975,Z1975⟩,⟨Z2646,(R (R Z6923 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1328 u28 28),Z4999,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2081,Z5829,Z2081,Z2081⟩,⟨(R u87 Z2817 87),Z7143,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4140 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1525,(R Z5178 u78 78),Z1525,Z1525⟩,⟨Z2242,(R (R Z6244 u16 16) u80 80),Z2242,Z2242⟩,⟨Z2986,(R (R Z7314 u16 16) u80 80),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3394,Z7459,(R u1 Z100 1)⟩,⟨Z1097,Z4624,Z1097,Z1097⟩,⟨Z1853,(R Z5399 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z6779,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3635,Z7683,Z300⟩,⟨(R u87 Z1197 87),Z4868,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1994,(R (R Z5691 u62 62) u126 126),Z1994,Z1994⟩,⟨(R Z2677 u84 84),Z6950,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z481,Z3847,Z481,Z481⟩,⟨Z1351,(R (R Z5040 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2097,Z5856,Z2097,Z2097⟩,⟨Z2843,Z7189,Z2843,Z2843⟩⟩,⟨⟨Z750,Z4206,Z750,Z750⟩,⟨(R (R Z1596 u23 23) u32 32),(R (R Z5220 u62 62) u126 126),(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,⟨(R u107 Z2274 107),Z6304,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),(R (R Z7340 u16 16) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z164,Z3458,Z7518,Z164⟩,⟨Z1113,Z4698,Z1113,Z1113⟩,⟨Z1884,(R (R Z5452 u62 62) u126 126),Z1884,Z1884⟩,⟨(R u49 Z2527 49),Z6825,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3682,Z7791,(R u87 Z343 87)⟩,⟨(R u87 Z1230 87),Z4894,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2043,(R (R Z5736 u62 62) u126 126),Z2043,Z2043⟩,⟨(R u113 Z2725 113),Z7001,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3976,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1395 92),(R (R Z5079 u78 78) u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2200,Z5956,Z2200,Z2200⟩,⟨Z2869,Z7227,Z2869,Z2869⟩⟩,⟨⟨Z897,(R Z4298 u84 84),Z897,Z897⟩,⟨Z1614,Z5281,Z1614,Z1614⟩,⟨(R u109 Z2315 109),Z6458,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3099 u128 128),(R (R Z7370 u16 16) u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3262 u128 128),Z7402,(R u65 Z30 65)⟩,⟨(R Z962 u23 23),(R (R Z4461 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1756,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1756,Z1756⟩,⟨(R u109 Z2356 109),Z6609,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3524,Z7599,(R u65 Z225 65)⟩,⟨Z1141,(R Z4760 u78 78),Z1141,Z1141⟩,⟨Z1956,Z5607,Z1956,Z1956⟩,⟨(R u49 Z2588 49),(R (R Z6901 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z385,Z3738,Z385,Z385⟩,⟨Z1306,(R Z4943 u84 84),Z1306,Z1306⟩,⟨Z2064,Z5808,Z2064,Z2064⟩,⟨(R Z2784 u126 126),(R (R Z7063 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u92 Z599 92),Z4088,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1497,(R Z5157 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2229 107),Z6052,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,Z7430,(R u65 Z64 65)⟩,⟨(R Z1063 u23 23),Z4536,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1815 107),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6758,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z276,Z3589,Z7654,Z276⟩,⟨(R u87 Z1185 87),Z4804,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1982,Z5646,Z1982,Z1982⟩,⟨Z2651,(R (R Z6927 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z437 65),Z3811,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1335 92),Z5004,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2085,Z5836,Z2085,Z2085⟩,⟨Z2821,(R (R Z7175 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z690,(R Z4156 u78 78),Z690,Z690⟩,⟨(R (R Z1541 u32 32) u62 62),(R Z5187 u78 78),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u43 Z2246 43),(R (R Z6258 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2993 u126 126),(R (R Z7323 u16 16) u80 80),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,Z7481,(R u65 Z117 65)⟩,⟨Z1101,(R (R Z4644 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1862,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z6789,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z315,Z3652,Z7772,Z315⟩,⟨Z1201,Z4873,Z1201,Z1201⟩,⟨Z1999,Z5698,Z1999,Z1999⟩,⟨Z2681,Z6963,Z2681,Z2681⟩⟩,⟨⟨Z489,Z3860,Z489,Z489⟩,⟨Z1360,(R (R Z5049 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2101,(R (R Z5860 u62 62) u126 126),Z2101,Z2101⟩,⟨(R u64 Z2848 64),Z7194,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4232,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u96 Z1602 96),Z5243,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u107 Z2278 107),Z6330,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3042 107),(R (R Z7346 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z178,Z3464,Z7535,Z178⟩,⟨Z1124,Z4708,Z1124,Z1124⟩,⟨Z1888,(R (R Z5479 u62 62) u126 126),Z1888,Z1888⟩,⟨(R u49 Z2531 49),Z6850,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3690,Z7813,Z354⟩,⟨(R u87 Z1237 87),Z4898,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2048,Z5744,Z2048,Z2048⟩,⟨Z2750,Z7005,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z545 107),Z4004,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨Z2204,Z5972,Z2204,Z2204⟩,⟨Z2878,Z7239,Z2878,Z2878⟩⟩,⟨⟨Z906,(R (R (R Z4308 u62 62) u84 84) u126 126),Z906,Z906⟩,⟨(R u87 Z1618 87),Z5289,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2320 109),Z6501,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),(R (R Z7374 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R (R Z7381 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z928,Z4428,Z928,Z928⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),Z5303,(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨(R u109 Z2325 109),Z6576,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3491,Z7567,(R Z190 u84 84)⟩,⟨Z1129,(R (R Z4723 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1913,(R (R Z5497 u62 62) u126 126),Z1913,Z1913⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,Z3713,Z7833,Z363⟩,⟨Z1254,(R (R Z4903 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2053,Z5749,Z2053,Z2053⟩,⟨(R Z2760 u62 62),Z7016,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4032,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1455 92),(R Z5123 u78 78),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u43 Z2213 43),Z5996,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),Z7261,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3281 64),Z7414,(R u1 Z36 1)⟩,⟨Z990,Z4484,Z990,Z990⟩,⟨Z1772,(R Z5348 u84 84),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6715 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3553,Z7614,(R u65 Z237 65)⟩,⟨Z1146,(R Z4767 u78 78),Z1146,Z1146⟩,⟨Z1965,(R (R Z5623 u62 62) u126 126),Z1965,Z1965⟩,⟨(R u113 Z2613 113),Z6910,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z398,Z3760,Z398,Z398⟩,⟨Z1315,Z4958,Z1315,Z1315⟩,⟨Z2069,Z5815,Z2069,Z2069⟩,⟨Z2801,Z7109,Z2801,Z2801⟩⟩,⟨⟨(R u45 Z622 45),Z4108,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1514,(R Z5166 u78 78),Z1514,Z1514⟩,⟨(R u107 Z2235 107),(R (R Z6172 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2960,(R (R Z7303 u16 16) u80 80),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,Z7442,(R u65 Z69 65)⟩,⟨(R u87 Z1071 87),Z4596,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1833,(R Z5387 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2499 49),(R (R Z6768 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z292,Z3601,Z7663,Z292⟩,⟨(R u87 Z1190 87),Z4841,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1987,Z5651,Z1987,Z1987⟩,⟨Z2662,Z6934,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,⟨(R u92 Z1344 92),Z5023,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2090,Z5847,Z2090,Z2090⟩,⟨Z2830,(R (R Z7181 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z696,(R Z4176 u78 78),Z696,Z696⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5199 u84 84),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u43 Z2251 43),(R (R Z6269 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2998 u126 126),(R (R Z7328 u16 16) u80 80),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,Z7503,(R u65 Z130 65)⟩,⟨Z1106,(R (R Z4685 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1875,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2520 113),Z6809,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z331,Z3670,Z7780,Z331⟩,⟨(R (R Z1222 u23 23) u32 32),Z4879,(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2017,(R (R Z5705 u62 62) u126 126),Z2017,Z2017⟩,⟨(R u113 Z2708 113),Z6973,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3880,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1385 u28 28),(R (R Z5056 u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5866 u62 62) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z2854 64),Z7206,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4246 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u87 Z1607 87) 96),(R (R Z5256 u62 62) u126 126),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u45 Z2306 45),Z6360,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3076 u28 28),(R (R Z7362 u16 16) u80 80),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,(R (R Z7386 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z932 u84 84),Z4442,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5308 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2329,Z6584,Z2329,Z2329⟩⟩,⟨⟨Z194,Z3500,Z7572,Z194⟩,⟨Z1133,Z4740,Z1133,Z1133⟩,⟨(R u109 Z1930 109),(R (R Z5506 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z3719,Z372,Z372⟩,⟨Z1279,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1279,Z1279⟩,⟨Z2057,Z5789,Z2057,Z2057⟩,⟨Z2772,Z7027,Z2772,Z2772⟩⟩,⟨⟨(R Z587 u16 16),Z4048,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1467,(R Z5135 u78 78),Z1467,Z1467⟩,⟨(R u43 Z2219 43),Z6007,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2892 u128 128),Z7274,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,Z7421,(R u1 Z41 1)⟩,⟨Z996,(R (R Z4506 u62 62) u126 126),Z996,Z996⟩,⟨Z1779,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6725,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z258,Z3569,Z7636,Z258⟩,⟨(R u87 Z1177 87),(R Z4791 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1969,(R (R Z5636 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2626,(R (R Z6919 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z404 u80 80),Z3764,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1325,(R (R Z4989 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2078,Z5823,Z2078,Z2078⟩,⟨(R Z2812 u23 23),Z7140,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4124 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1518,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2239 107),(R (R Z6236 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2972 u62 62),(R (R Z7309 u16 16) u80 80),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨Z88,Z3388,Z7456,Z88⟩,⟨Z1093,(R (R Z4614 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1849,(R Z5393 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2508 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3620,Z7679,(R Z297 u78 78)⟩,⟨(R u87 Z1194 87),Z4851,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1991,(R (R Z5678 u62 62) u126 126),Z1991,Z1991⟩,⟨Z2671,Z6942,Z2671,Z2671⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R u92 Z1348 92),Z5032,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2094,(R (R Z5852 u62 62) u126 126),Z2094,Z2094⟩,⟨Z2840,(R (R Z7185 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),(R Z4188 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1588,Z1588⟩,⟨(R u107 Z2271 107),Z6296,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3018 43),(R (R Z7335 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z159,Z3454,Z7508,Z159⟩,⟨Z1110,Z4692,Z1110,Z1110⟩,⟨Z1880,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1880,Z1880⟩,⟨(R u49 Z2524 49),Z6821,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z335,Z3675,Z7787,Z335⟩,⟨(R (R Z1226 u23 23) u32 32),Z4885,(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2032,Z5727,Z2032,Z2032⟩,⟨(R u113 Z2718 113),Z6978,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3885,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1390 92),(R Z5070 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2177,Z5870,Z2177,Z2177⟩,⟨Z2859,Z7218,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4292 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,Z5265,Z1611,Z1611⟩,⟨(R u45 Z2312 45),Z6388,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u92 Z3093 92),(R (R Z7366 u16 16) u80 80),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u128 128),Z7398,(R u65 Z27 65)⟩,⟨(R Z958 u23 23),Z4456,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1746,(R (R Z5312 u62 62) u126 126),Z1746,Z1746⟩,⟨(R u45 Z2334 45),Z6592,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3517,Z7584,(R u1 Z206 1)⟩,⟨Z1138,(R (R Z4749 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1944,Z5603,Z1944,Z1944⟩,⟨Z2575,Z6874,Z2575,Z2575⟩⟩,⟨⟨(R Z379 u16 16),Z3733,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1302,(R (R Z4935 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2061,(R (R Z5800 u62 62) u126 126),Z2061,Z2061⟩,⟨(R Z2781 u126 126),(R (R Z7056 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4072,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1489,(R Z5140 u78 78),Z1489,Z1489⟩,⟨(R u107 Z2226 107),Z6016,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,Z7427,(R u1 Z45 1)⟩,⟨Z1005,Z4524,Z1005,Z1005⟩,⟨Z1784,(R Z5368 u84 84),Z1784,Z1784⟩,⟨(R Z2457 u16 16),Z6742,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z267,Z3575,Z7641,Z267⟩,⟨(R u87 Z1181 87),(R Z4796 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1976,Z5643,Z1976,Z1976⟩,⟨Z2647,(R (R Z6924 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z411 1),Z3795,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1330 u28 28),(R (R Z5000 u62 62) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2082,(R (R Z5830 u62 62) u126 126),Z2082,Z2082⟩,⟨Z2818,Z7160,Z2818,Z2818⟩⟩,⟨⟨(R Z665 u78 78),(R Z4142 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1527,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1527,Z1527⟩,⟨(R u43 Z2243 43),(R (R Z6245 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2987,(R (R Z7318 u16 16) u80 80),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3395,Z7464,(R u1 Z101 1)⟩,⟨Z1098,Z4628,Z1098,Z1098⟩,⟨Z1856,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2512 113),Z6781,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z304,Z3637,Z7701,Z304⟩,⟨(R u87 Z1198 87),Z4869,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1995,Z5693,Z1995,Z1995⟩,⟨(R Z2678 u84 84),Z6954,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z483,Z3848,Z483,Z483⟩,⟨Z1352,Z5043,Z1352,Z1352⟩,⟨Z2098,Z5857,Z2098,Z2098⟩,⟨Z2844,Z7190,Z2844,Z2844⟩⟩,⟨⟨(R Z772 u80 80),Z4208,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1599 96),Z5238,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u107 Z2275 107),Z6314,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3035 107),(R (R Z7341 u16 16) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z172,Z3460,Z7532,Z172⟩,⟨Z1114,Z4699,Z1114,Z1114⟩,⟨Z1885,(R (R Z5462 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u49 Z2528 49),Z6833,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3683,Z7792,(R u87 Z346 87)⟩,⟨(R u87 Z1231 87),Z4895,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2044,Z5738,Z2044,Z2044⟩,⟨(R u113 Z2726 113),Z7002,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z3980 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1412,(R (R Z5083 u78 78) u84 84),Z1412,Z1412⟩,⟨Z2201,Z5964,Z2201,Z2201⟩,⟨Z2870,Z7229,Z2870,Z2870⟩⟩,⟨⟨Z900,(R Z4300 u84 84),Z900,Z900⟩,⟨(R u87 Z1615 87),Z5282,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2316 109),Z6460,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R (R Z7371 u16 16) u80 80),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3263,Z7406,(R u65 Z31 65)⟩,⟨(R u87 Z979 87),(R (R Z4462 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1768,(R Z5343 u84 84),Z1768,Z1768⟩,⟨(R u109 Z2357 109),Z6612,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,Z7600,(R u65 Z226 65)⟩,⟨Z1142,(R Z4763 u78 78),Z1142,Z1142⟩,⟨Z1959,Z5617,Z1959,Z1959⟩,⟨(R u113 Z2602 113),Z6902,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z386,Z3741,Z386,Z386⟩,⟨Z1307,(R Z4946 u84 84),Z1307,Z1307⟩,⟨Z2065,(R (R Z5809 u62 62) u126 126),Z2065,Z2065⟩,⟨(R Z2785 u126 126),(R (R Z7065 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u92 Z605 92),Z4092,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1500,(R Z5161 u78 78),Z1500,Z1500⟩,⟨(R u107 Z2230 107),Z6056,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7432,(R u65 Z65 65)⟩,⟨(R Z1064 u23 23),Z4540,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1818 107),(R Z5382 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6760,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z277,Z3591,Z7655,Z277⟩,⟨(R u87 Z1186 87),Z4805,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1983,Z5647,Z1983,Z1983⟩,⟨Z2653,(R (R Z6928 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1336 92),Z5005,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2086,(R (R Z5837 u62 62) u126 126),Z2086,Z2086⟩,⟨(R u87 Z2822 87),(R (R Z7176 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4160 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1545 u32 32) u62 62),(R (R (R Z5188 u62 62) u78 78) u126 126),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u43 Z2247 43),(R (R Z6260 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2994 u126 126),(R (R Z7324 u16 16) u80 80),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3418,Z7483,(R u65 Z118 65)⟩,⟨Z1102,Z4652,Z1102,Z1102⟩,⟨Z1863,(R Z5408 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z6794,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z318,Z3653,Z7776,Z318⟩,⟨Z1213,(R (R Z4874 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2000,Z5699,Z2000,Z2000⟩,⟨(R u49 Z2682 49),Z6964,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1371,Z5050,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5861,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2849 64),Z7197,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z776,Z4234,Z776,Z776⟩,⟨(R u96 (R u87 Z1603 87) 96),Z5244,(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u45 Z2298 45),Z6332,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3044 107),(R (R Z7347 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z180,Z3465,Z7536,Z180⟩,⟨Z1125,(R (R Z4716 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1889,Z5481,Z1889,Z1889⟩,⟨(R u49 Z2532 49),Z6851,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3707,Z7815,Z356⟩,⟨(R u96 Z1241 96),(R (R Z4899 u62 62) u126 126),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2049,(R (R Z5745 u62 62) u126 126),Z2049,Z2049⟩,⟨(R Z2755 u62 62),Z7006,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4008,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u96 (R u92 Z1446 92) 96),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨Z2205,Z5976,Z2205,Z2205⟩,⟨Z2879,Z7240,Z2879,Z2879⟩⟩,⟨⟨Z907,(R (R Z4362 u62 62) u126 126),Z907,Z907⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (R Z5290 u62 62) u126 126),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u109 Z2321 109),Z6516,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3147 109),(R (R Z7375 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35668 ok35668)
