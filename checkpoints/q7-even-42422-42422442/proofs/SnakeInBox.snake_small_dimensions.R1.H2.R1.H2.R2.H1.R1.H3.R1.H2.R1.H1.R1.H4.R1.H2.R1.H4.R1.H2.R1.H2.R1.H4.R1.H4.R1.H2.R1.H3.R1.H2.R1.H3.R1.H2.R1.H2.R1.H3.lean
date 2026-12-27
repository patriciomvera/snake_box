import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s28387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 1062977066146562152) (lf 57349)) (node (lf 1351843) (lf 139648916504700) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 1008900882584829996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 122607493185586) (lf 1876131) (lf 1876131))) (node (node (lf 9740205138888510980100) (lf 3293509) (lf 8707746001783609655338) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 954842293893496848) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 102262903357492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461640) (lf 6936714436824497684488) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 927828394254614662) (lf 3252619) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1450129) (lf 1008908577555300376) (lf 1450129) (lf 1450129)) (node (lf 8855446076609906966728) (lf 1144037459110920246) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913457) (lf 9002812825677532119052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573011789929414664) (lf 116561319460916) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723570810925) (lf 837756400163045406) (lf 68723570810925) (lf 68723570810925)) (node (lf 761883) (lf 1008918475039309900) (lf 761883) (lf 761883)) (node (lf 8389615675) (lf 9002803822876323872788) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 3195173) (lf 7010555471708161441828) (lf 1204363)) (node (lf 56628540137479) (lf 711647914283483152) (lf 56628540137479) (lf 56628540137479)) (node (lf 128106595147973) (lf 8321941550) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1004417077119418404) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3490127) (lf 8707908134668730171440) (lf 11476770955)) (node (lf 95119232770189) (lf 86865042718744) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 113257751363636) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 7010609499510527197192) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 133052920774802) (lf 1008922871206674456) (lf 133052920774802) (lf 133052920774802)) (node (lf 102762089264516544363790356) (lf 918836586887086138) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 792721504877281294) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805797005) (lf 123158389325878) (lf 10805797005) (lf 10805797005)) (node (lf 69823216672815) (lf 1008893186003435550) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826971) (lf 1144027563506466894) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 1062939682751217700) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3211569) (lf 9003074047650059616292) (lf 4630814725)) (node (lf 15637815461) (lf 954842291477315600) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 113257751363630) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 1098976173398581298) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988683) (lf 3391835) (lf 8781505966376422457404) (lf 11610988683)) (node (lf 34637904994347) (lf 94566321848344) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192783) (lf 139646433427508) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 6936615359831718608908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252850312) (lf 8053612568) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363716799950764670996) (lf 8264916051025648255006) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 581655) (lf 9372026955618059157562) (lf 581655) (lf 581655)) (node (lf 16846348531) (lf 6936768483318561112078) (lf 16846348531) (lf 16846348531))) (node (node (lf 990895282853200012) (lf 109964249989192) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1597507) (lf 94566053429292) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 1144037459111116896) (lf 15101305037) (lf 15101305037)) (node (lf 8389533793) (lf 1062942981286101034) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 7674638261661448142890) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 7527172381168909221904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 139646433460270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 6493893499862860808200) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 3211625) (lf 9002893917958615629886) (lf 25840603750411)) (node (lf 61027123585063) (lf 8053489688) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858316945) (lf 112158239719478) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735783) (lf 8707601870102859120652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645083369476) (lf 1008900885470511148) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399648939) (lf 86869472083998) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 1008916275747618888) (lf 5973385289) (lf 5973385289)) (node (lf 16443539668) (lf 792721505279934484) (lf 16443539668) (lf 16443539668))) (node (node (lf 8191210140627843072142) (lf 116561319788628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377247941) (lf 837764097012875308) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 950362884863918092) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326217) (lf 855787294031331388) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 6494001601647080685604) (lf 155655)) (node (lf 1351717) (lf 837748699420622864) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1080958476891324460) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 107762877620292) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 3342663) (lf 7010564485504485965872) (lf 9731907717)) (node (lf 26941055082509) (lf 1008885489422041104) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1080973869248479284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 6494019600652427411464) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898509) (lf 3449251) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284441139) (lf 1144016568389681176) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855446076609906933904) (lf 8322482230) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 8560136003903971360780) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080595987) (lf 123158389325876) (lf 2080595987) (lf 2080595987)) (node (lf 12685107373) (lf 918821193455861790) (lf 12685107373) (lf 12685107373)) (node (lf 679963) (lf 1144026463994839116) (lf 679963) (lf 679963)) (node (lf 17114816747) (lf 7674692292762348781588) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3326245) (lf 9002803831672416895012) (lf 1597587)) (node (lf 126455045701766) (lf 8264916043329066860560) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 927843783054671918) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 950362886608748582) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3391829) (lf 9003074054247129382960) (lf 13624270987)) (node (lf 130303739125901) (lf 927828389891653656) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 1080980466318344244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 59930162339885) (lf 8707709954294892953608) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 88520417992841) (lf 13087211555) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538661834773) (lf 1080987063388209176) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 927843786141843514) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587504) (lf 936836692953399310) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805747853) (lf 13087244342) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 1080950780309930014) (lf 17114325179) (lf 17114325179)) (node (lf 2056395) (lf 1008922873085821012) (lf 2056395) (lf 2056395)) (node (lf 1148555360443547838) (lf 792724804620124198) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 9002803832771928522790) (lf 13221568645)) (node (lf 1450121) (lf 79173159125008) (lf 1450121) (lf 1450121)) (node (lf 13893214411) (lf 116556286296110) (lf 13893214411) (lf 13893214411)) (node (lf 7986815079) (lf 1044951124644003900) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 3375457) (lf 8707746011679214305340) (lf 112709673787525)) (node (lf 26941189316623) (lf 123151745138712) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 927843783054671926) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218401956012) (lf 765699906978791436) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 82814444134824463330082835) (lf 139651063988248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512784544503480342) (lf 837756396002197534) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777863) (lf 7600977402648716738632) (lf 1777863) (lf 1777863)) (node (lf 68727329415221) (lf 7010609502809062080526) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960965571011592206) (lf 112163273244748) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1008900880973856812) (lf 1630403) (lf 1630403)) (node (lf 1810637) (lf 1144046255204171888) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 846773497706807344) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 6936777505910978658346) (lf 13355786375)) (node (lf 1053944578930204834) (lf 900799098364952592) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082829) (lf 116553870131252) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 6936642379230459625480) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 87420906365067) (lf 3178861) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 112155286749208) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 1080977167783411766) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788374758) (lf 6567806579146423091212) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1237015) (lf 94568939749420) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 900806791724974110) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 1080973870054113352) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 1062937482922655764) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813471) (lf 123153624596515) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 8855337969871575646252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976446263456) (lf 950362884998135822) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195149) (lf 1062952876890751036) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 6936741473815424745508) (lf 1138821)) (node (lf 10773348927598900822020) (lf 79173158895632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 116553870114862) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 134155385176180) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3457353) (lf 7231970450385677025328) (lf 1138699)) (node (lf 59926672416781) (lf 1080943083728535568) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 954875276826345524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 8707628889501600137224) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175837705) (lf 3219847) (lf 26939175837705) (lf 26939175837705)) (node (lf 63225610002451) (lf 1144024264971190296) (lf 63225610002451) (lf 63225610002451)) (node (lf 679955) (lf 8265042167208377647162) (lf 679955) (lf 679955)) (node (lf 7584161873) (lf 9002866868873060663308) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269907) (lf 13087211572) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 927828392979054622) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 954876379022393422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144052310303654074) (lf 765702107344224292) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 9002812838871671652388) (lf 1409359877)) (node (lf 15637733541) (lf 79168461455376) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013001) (lf 1008916274136809518) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 1004407181917274154) (lf 16443580645) (lf 16443580645))) (node (node (lf 42332338626571) (lf 3539285) (lf 8781496953679609561138) (lf 42332338626571)) (node (lf 130303739076749) (lf 86869471903768) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1080987063388209204) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 9002866866674037407752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 97316510998665) (lf 107212048367632) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412501) (lf 131949449314328) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 954865383906115642) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085497268139327664) (lf 1098966279539032078) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14832377997) (lf 1080971125435793466) (lf 14832377997) (lf 14832377997)) (node (lf 1564861) (lf 1144001175227432990) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 9372026969911710318676) (lf 1810525) (lf 1810525)) (node (lf 8523849849) (lf 1098969579281874982) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 8560136018197622521894) (lf 11074183301)) (node (lf 1044931881714614408) (lf 79172890705936) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893197963) (lf 123153356161070) (lf 13893197963) (lf 13893197963)) (node (lf 6912794663) (lf 1071979319478042684) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988677) (lf 3514795) (lf 8707800054874742849596) (lf 11610988677)) (node (lf 61026184060943) (lf 3624304664) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843418129) (lf 102262634922038) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574799) (lf 1062937482385784844) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013756563) (lf 954870333990141982) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 86865042898974) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 918844283468480584) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 8707709957593427836942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572064459407374) (lf 113260637388878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 900814488306368556) (lf 55531042086981) (lf 55531042086981)) (node (lf 778271) (lf 950362884595482632) (lf 778271) (lf 778271)) (node (lf 3318163) (lf 1044931881311469616) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3244349) (lf 7010609518202224869418) (lf 13356032135)) (node (lf 1417261) (lf 8855355968876922372112) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 8321941556) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282196226605860044872) (lf 792721504474628104) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 113810124972175) (lf 3162479) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672337) (lf 131948911968280) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724066449) (lf 1008922871206674486) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983758) (lf 9002776796880513089548) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691175943) (lf 123158389325870) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150620029098) (lf 1008893184392478750) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 1144024264971616328) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 6567779561946705330196) (lf 17114783987) (lf 17114783987))) (node (node (lf 1319057) (lf 1144037463741677664) (lf 1319057) (lf 1319057)) (node (lf 6912860231) (lf 8265069181109560524844) (lf 6912860231) (lf 6912860231)) (node (lf 876647) (lf 116009483894820) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 936853186835775550) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 8707628904894762926116) (lf 1138823)) (node (lf 1026915284114751620) (lf 711647909585862672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 8321925166) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 1004400584444756004) (lf 1876069) (lf 1876069))) (node (node (lf 5033287691) (lf 3359055) (lf 8781496952580097933360) (lf 5033287691)) (node (lf 59927477723149) (lf 1143993478646038544) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644899552838074382) (lf 112158508154932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 9002803816279254106120) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389073414974177288) (lf 3506557) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 1080977167783411736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728659) (lf 9371846811632964010042) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 8707908114877520871436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579275) (lf 13087244340) (lf 10671579275) (lf 10671579275)) (node (lf 34638576082975) (lf 954849990474891294) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056413) (lf 1080977168320561230) (lf 2056413) (lf 2056413)) (node (lf 8389500989) (lf 855774099891798052) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 8560136017098110894116) (lf 2483134469)) (node (lf 1908903) (lf 1080943082922688528) (lf 1908903) (lf 1908903)) (node (lf 8560226109437932765320) (lf 1080976068271767598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 1004406082808283184) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270128132100) (lf 3473751) (lf 9002893911361545863218) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 900814488306286616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523155985) (lf 131949449314356) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873069) (lf 8707800026287440527368) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114909770817673) (lf 107214866432024) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987297813) (lf 139646433427480) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 1008908579434659898) (lf 729159) (lf 729159)) (node (lf 111830139851395719213236274) (lf 8707610878401625505806) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14832607373) (lf 107214866972730) (lf 14832607373) (lf 14832607373)) (node (lf 1548465) (lf 927836086473179180) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 1080987063925211232) (lf 6241820749) (lf 6241820749)) (node (lf 8523817057) (lf 855777398426681386) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 8781713119864653971494) (lf 1006706695)) (node (lf 58827831877675) (lf 8264979093723850162192) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162629) (lf 131949717749806) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 6936606350433440595976) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3228003) (lf 8781695117560772362300) (lf 1171471)) (node (lf 34637770743823) (lf 113254932578328) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901283135817486237712) (lf 109959484866614) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110621361578709332567834670) (lf 6567779557548658819084) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801122323) (lf 89620801880094) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124558541550600218) (lf 927828389891833886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 954873080219074632) (lf 2023575) (lf 2023575)) (node (lf 16443654372) (lf 8781713106670514438158) (lf 16443654372) (lf 16443654372))) (node (node (lf 105014031999119) (lf 1008922877850550356) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 94566321930284) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 950349690724188172) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 846774597218435122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133315338247) (lf 3178821) (lf 8707709972986590625834) (lf 40133315338247)) (node (lf 59926672416811) (lf 927820696129224720) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 954865381221548084) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 882793497022201864) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7600770206283894702214) (lf 3391859) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369155862660481040) (lf 900822184887795736) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 132506252353737) (lf 1144030862041055286) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 8560081960708442816524) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13745439023113) (lf 10939760686) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 7379535385880762466334) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 954875279242330188) (lf 778333) (lf 778333)) (node (lf 8121131097) (lf 6494019607249497178132) (lf 8121131097) (lf 8121131097))) (node (node (lf 303139) (lf 10939760760) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 954857687056285740) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 96767761342512) (lf 1892581) (lf 1892581)) (node (lf 3358995) (lf 1062957274937262148) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 1071984265401319528) (lf 90117)) (node (lf 1368227) (lf 139651063988348) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1008900882853265452) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 122608164274236) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143286557491204) (lf 3342661) (lf 8707908131370195288106) (lf 9740205143286557491204)) (node (lf 59927477723179) (lf 954842294161932304) (lf 59927477723179) (lf 59927477723179)) (node (lf 8117504253868195217548) (lf 918844280247222324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 7674584199774221926408) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 1974449) (lf 1080966172666970136) (lf 1974449) (lf 1974449)) (node (lf 8265082710607389065360) (lf 131949449314358) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584211025) (lf 7010609501709550452748) (lf 7584211025) (lf 7584211025))) (node (node (lf 1261056275853262856) (lf 123151745187875) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1423171021246464044) (lf 837756400431480862) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1007711) (lf 9371954907919625748556) (lf 1007711) (lf 1007711)) (node (lf 8523833459) (lf 6936777493816350752788) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1335435) (lf 3227941) (lf 7674638258362913259556) (lf 1335435)) (node (lf 10847144912193109418018) (lf 774698303832293392) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912455614601) (lf 139646432886830) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 1062965521542905892) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3539279) (lf 8781695110963702595632) (lf 13624254603)) (node (lf 130303739125925) (lf 837756396002066456) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 113258019799092) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 7231970428395444469768) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520417992845) (lf 3473791) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089973376418857106) (lf 116556286296088) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632852) (lf 7822347331036307374138) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 846764700405825550) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684894363) (lf 10939727926) (lf 12684894363) (lf 12684894363)) (node (lf 69823216672799) (lf 1008893186271871006) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 1144027563506499662) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 1071946882005975076) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3244337) (lf 6936741474914936373286) (lf 9463472261)) (node (lf 1351817) (lf 1008885487811067920) (lf 1351817) (lf 1351817)) (node (lf 5302231115) (lf 113258019799086) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 1098976173398679602) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758472331) (lf 3490139) (lf 9002866895261339729980) (lf 13758472331)) (node (lf 26941189349391) (lf 1144008871808172056) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412305) (lf 139646433460276) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080994218402152652) (lf 6272559594774731063308) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7674638256168252833928) (lf 13087211544) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 774706005379743774) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038938879508502) (lf 102262903865402) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 9002803819577788989454) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282450497676) (lf 109964250021960) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 565315) (lf 94566321864748) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 1144037459111149664) (lf 1843421) (lf 1843421)) (node (lf 8121098337) (lf 1071950180540858410) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 8560081977201117233194) (lf 4765048839)) (node (lf 90068884532267569981440010) (lf 7600959357463881646096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 109955995058228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 6936615357632695353352) (lf 1908841) (lf 1908841))) (node (node (lf 43432789794827) (lf 3228009) (lf 9003074061943710777406) (lf 43432789794827)) (node (lf 61026049777679) (lf 8321925144) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178595529) (lf 112158508154934) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 9002749775282748817420) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408787) (lf 1008913530458210348) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393267) (lf 86869740519454) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 1008916276016054344) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 801728704534691860) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 1080987068958376032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 7600959372857044434988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8302034753247350751392) (lf 1004406080392364044) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391755) (lf 882808891795603516) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 548871) (lf 3424537) (lf 6936723459416915230756) (lf 548871)) (node (lf 10773132750418740527108) (lf 954842291477086224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 94566322470956) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 107762877718596) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3375433) (lf 8707664940288851722288) (lf 13490004101)) (node (lf 59926672416805) (lf 1008885489690476560) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 109959216431156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 6936741458422261956616) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854089) (lf 3506553) (lf 26939175854089) (lf 26939175854089)) (node (lf 63225610018867) (lf 918844280247222296) (lf 63225610018867) (lf 63225610018867)) (node (lf 8855446076609772716176) (lf 139646433427510) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695729) (lf 8707709956493916209164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080595979) (lf 8053489699) (lf 2080595979) (lf 2080595979)) (node (lf 1548475) (lf 918821193724297246) (lf 1548475) (lf 1548475)) (node (lf 1007691) (lf 1144026463994871884) (lf 1007691) (lf 1007691)) (node (lf 17114816699) (lf 9002857866071852417044) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 6936777502612443775012) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 774698308798349328) (lf 11879637157) (lf 11879637157)) (node (lf 128107668906181) (lf 1008908577555300398) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 1004406082137194534) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3424597) (lf 9003083061446384140336) (lf 11476885643)) (node (lf 130304007577741) (lf 954849988058529816) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297806) (lf 116556286296116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792233005) (lf 8781496930589865377800) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 878288798419763216) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299827) (lf 123153356161048) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206549) (lf 8265096210403906191418) (lf 134705007206549) (lf 134705007206549)) (node (lf 8892402629997261095088) (lf 1044923084010487822) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684894357) (lf 900827140340645946) (lf 12684894357) (lf 12684894357)) (node (lf 17114325151) (lf 9372026940224896368670) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 9371954912317672259668) (lf 1663131) (lf 1663131)) (node (lf 1148555359906676926) (lf 846768000148668454) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 7010609516003201613862) (lf 10000375941)) (node (lf 1908913) (lf 1143993478645448720) (lf 1908913) (lf 1908913)) (node (lf 15772262603) (lf 116556554731566) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 1062965523153518652) (lf 7047274567) (lf 7047274567))) (node (node (lf 11611021453) (lf 3408225) (lf 8781532987974186729532) (lf 11611021453)) (node (lf 61026184060967) (lf 8053440536) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388905489) (lf 954865381221548086) (lf 44535388905489) (lf 44535388905489)) (node (lf 1067481769849749676) (lf 792721504743063564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 878304192522305566) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1008893184392413214) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 8265060189303468556360) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 7231970431693979353102) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399830) (lf 112163273277516) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 1080958476085526572) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 139646433460344) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 855780696961564720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 7010564482205951082538) (lf 10134610055)) (node (lf 1053936882281627786) (lf 900799098633388048) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 123151745204276) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196226605860044900) (lf 7674512142180183867400) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 113809185431691) (lf 3195245) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189365777) (lf 113254932594712) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595473) (lf 113257751363638) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080995317913796814) (lf 6936741460621285212172) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080579607) (lf 107213927448620) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610987) (lf 918821190502891550) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 9372026963314640552008) (lf 6510288921) (lf 6510288921)) (node (lf 7986896951) (lf 1098966279941685268) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805829777) (lf 123156242071648) (lf 10805829777) (lf 10805829777)) (node (lf 8412670172895966150788) (lf 900814491527741484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 1004407180038225934) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 1071960076145508412) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 7010528450110397169700) (lf 1204357)) (node (lf 11611185285) (lf 1143993478645219344) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 123151745187886) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 1004396186398179364) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3375437) (lf 7674692308155511570480) (lf 1006739467)) (node (lf 33538124849165) (lf 9372026932528314974224) (lf 33538124849165) (lf 33538124849165)) (node (lf 100948774286038799349235726) (lf 1008918473160097844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 6936768480020026228744) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3375485) (lf 44531361882121) (lf 44531361882121)) (node (lf 92484965266054652776169490) (lf 1080976068271767576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1745107) (lf 8855337977568157040698) (lf 1745107) (lf 1745107)) (node (lf 7584161841) (lf 8560172032700990390284) (lf 7584161841) (lf 7584161841))) (node (node (lf 1269899) (lf 8321925155) (lf 1269899) (lf 1269899)) (node (lf 34638576148527) (lf 9371873817837565493278) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827037) (lf 8855446074954330406990) (lf 1827037) (lf 1827037)) (node (lf 8389615677) (lf 792723705108496420) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 7010609514903689986084) (lf 2483101701)) (node (lf 1450151) (lf 837748699420803088) (lf 1450151) (lf 1450151)) (node (lf 128107132035209) (lf 109959216431150) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 1004417077522071594) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 3359063) (lf 9002857882564526833714) (lf 42334217707533)) (node (lf 130304812884109) (lf 86869740339224) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 123153356161076) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824868412175078228012) (lf 7674728314962298044424) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114908697043081) (lf 89619862355984) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661720085) (lf 131949717749784) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406036) (lf 9371900854828492554298) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 6936714440123032567822) (lf 1990771) (lf 1990771))) (node (node (lf 12684796045) (lf 102265521111098) (lf 12684796045) (lf 12684796045)) (node (lf 1564849) (lf 94561490026540) (lf 1564849) (lf 1564849)) (node (lf 6510321749) (lf 116556555026516) (lf 6510321749) (lf 6510321749)) (node (lf 8523849841) (lf 792727003643379754) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 8707709970787567370278) (lf 13221666949)) (node (lf 1400875) (lf 79173159141392) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 123153624596526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 1099000917242314812) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472325) (lf 3539297) (lf 8781587031169715273788) (lf 13758472325)) (node (lf 34637770743847) (lf 102258474123288) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750363153) (lf 102262903357494) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856700463) (lf 6125057699778824273932) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7748434236364146507923) (lf 1008913529518686238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 837756396002246686) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023647) (lf 8855365006862502707272) (lf 2023647) (lf 2023647)) (node (lf 112434528969722038816768052) (lf 8781496933888400261134) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88521357615247) (lf 113262784872526) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 954857684640120876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 950373879711924232) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 1062946279820984368) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 7231970447087142141994) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 7822347307946563190800) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 139646432886836) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196226605860028488) (lf 801728703729385480) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 113810124955787) (lf 3285391) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369155862660497452) (lf 8053506072) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132506252353741) (lf 1080980466318344246) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 6567833600744187363340) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 131954482479150) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 1080950779504148510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 8265069198701746569292) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 6936714443421567451156) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813457) (lf 131954482544752) (lf 15100813457) (lf 15100813457)) (node (lf 6912794631) (lf 927836089292013612) (lf 6912794631) (lf 6912794631)) (node (lf 942187) (lf 122606553661476) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 1044939577892864062) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 9002776810074652622884) (lf 1204359)) (node (lf 1368103) (lf 6862900443329807499280) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 139646432870446) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 950362886474530852) (lf 7315726437) (lf 7315726437))) (node (node (lf 80396297311661228071944203) (lf 3408207) (lf 9002857881465015205936) (lf 80396297311661228071944203)) (node (lf 97318390292621) (lf 774706000279355416) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967755) (lf 954876376337989684) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 6936777487219280986120) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750796) (lf 3539325) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031319406406267060242) (lf 113257751363608) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1744981) (lf 7822338323837052616762) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 9003074034455920082956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12550660251) (lf 139648916504628) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 954849990743326750) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810587) (lf 1080977168588996686) (lf 1810587) (lf 1810587)) (node (lf 8389369917) (lf 882795697656070180) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 8707709969688055742500) (lf 4630618117)) (node (lf 15637733513) (lf 79172890640400) (lf 15637733513) (lf 15637733513)) (node (lf 8560262138234951729288) (lf 112158239719470) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 1062965522348212272) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270329483268) (lf 3490135) (lf 7674701321951836094524) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 954857684640038936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 131949717749812) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 8781587002582412951560) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6493974569610265067656) (lf 123156241842200) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11363716799950764785700) (lf 139646433460248) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 729111) (lf 9371954898024021098554) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 9002758783581515202574) (lf 16577896691) (lf 16577896691))) (node (node (lf 846764701211852940) (lf 918844288233209928) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548449) (lf 954857684640055340) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 1080987064193646688) (lf 8389369941) (lf 8389369941)) (node (lf 8523751521) (lf 882798996190953514) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 6567833617236861780010) (lf 2617319431)) (node (lf 32438747488267) (lf 837748703581650960) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535388872717) (lf 1144046255204073518) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 7674476113383164837896) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 3309923) (lf 8781713131959281877052) (lf 25840603766799)) (node (lf 61027123585067) (lf 116553870114840) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858317001) (lf 1144024264971190326) (lf 114912858317001) (lf 114912858317001)) (node (lf 110620845065368920025317422) (lf 6936714439023520940044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46730922074117) (lf 107212987924510) (lf 46730922074117) (lf 46730922074117)) (node (lf 94905178124557991190806554) (lf 954849988058710046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002143725928598) (lf 954873080487510088) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443654356) (lf 9003074035555431710734) (lf 16443654356) (lf 16443654356))) (node (node (lf 8191075032088930599054) (lf 116559172272212) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 1144008871808253996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1004392886252634124) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 855781796473192498) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209159) (lf 3195205) (lf 8781496949281563050026) (lf 40133852209159)) (node (lf 33538124898341) (lf 927820696397660176) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629957) (lf 1008908577555300404) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145189) (lf 936836692550746120) (lf 16175145189) (lf 16175145189))) (node (node (lf 927820697673220230) (lf 3277173) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450157) (lf 918836583665713176) (lf 1450157) (lf 1450157)) (node (lf 123709085524113) (lf 1080987063388209206) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946225) (lf 8707655913298387664908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261021641035644936) (lf 13087244334) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064504365) (lf 7822257243650597011486) (lf 33539064504365) (lf 33539064504365)) (node (lf 761939) (lf 954875279510765644) (lf 761939) (lf 761939)) (node (lf 13872496543863466164312) (lf 8707628896098669903892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 13087244408) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 954857687324721196) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 116010289201200) (lf 1925349) (lf 1925349)) (node (lf 3391763) (lf 1098986071956291652) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 1099008062188847212) (lf 548869)) (node (lf 1400995) (lf 79168327057424) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 9371954890327439704108) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 104464342736958) (lf 1990887) (lf 1990887))) (node (node (lf 9731907719) (lf 3162439) (lf 9003074050948594499626) (lf 9731907719)) (node (lf 59926403964941) (lf 9371900831738748370960) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 954873077803057204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 6936723444023752441864) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 3408249) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 102262634922008) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 131949717749814) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584210993) (lf 7231970430594467725324) (lf 7584210993) (lf 7584210993))) (node (node (lf 1261056275853246472) (lf 123156241842228) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11658900734477227950124) (lf 7822320294045380313118) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 778267) (lf 1080976069077368908) (lf 778267) (lf 778267)) (node (lf 8523833403) (lf 9002812830075578630164) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597579) (lf 3260709) (lf 8560081973902582349860) (lf 1597579)) (node (lf 10847144907794593103878) (lf 7527046280379342618640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013061) (lf 900822184887795758) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 1062972118612672548) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403045515) (lf 3244369) (lf 9003056039848619868208) (lf 10403045515)) (node (lf 103915460059277) (lf 900806791724777496) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532684431) (lf 1144027563506122804) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 7674692286165279014920) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97316511015053) (lf 3506559) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089973376418857106) (lf 116556554731544) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974708232082422267924) (lf 8265069188806141919290) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057660081) (lf 855771899660582926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094669) (lf 13087211574) (lf 10403094669) (lf 10403094669)) (node (lf 69823216607263) (lf 9371954882630858309662) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056403) (lf 8855446078252865290324) (lf 2056403) (lf 2056403)) (node (lf 140204578824383) (lf 1098968479770247204) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000343173) (lf 3260721) (lf 9002776811174164250662) (lf 10000343173)) (node (lf 1908901) (lf 1080943082922737680) (lf 1908901) (lf 1908901)) (node (lf 7181279307) (lf 1144027563506122798) (lf 7181279307) (lf 7181279307)) (node (lf 1892455) (lf 1099000916571226162) (lf 1892455) (lf 1892455))) (node (node (lf 9731940485) (lf 3539291) (lf 7674728343549600366652) (lf 9731940485)) (node (lf 61026184060971) (lf 3490037784) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843434513) (lf 900822184887795766) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080994218402152620) (lf 6493920523659648335884) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1204243) (lf 13087244312) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 774706005648179230) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777875) (lf 1144016568390189114) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 6936777490517815869454) (lf 16846315699) (lf 16846315699))) (node (node (lf 990895282853150860) (lf 927853686511222860) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 581699) (lf 1144008871808188460) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 131949717815408) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 1098971778305130538) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 8707655929791062081578) (lf 9597689991)) (node (lf 102815948431499) (lf 8265042144118633463824) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114897932) (lf 112155286749236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755017) (lf 7010402333927667777544) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 43433863667727) (lf 3309929) (lf 8707908145663846449220) (lf 43433863667727)) (node (lf 61027123585039) (lf 139646432870424) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858284177) (lf 1144026463994478646) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 6936723446222775697420) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408773) (lf 94568939716652) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 1144001175226843166) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385241) (lf 9371954905720602493000) (lf 5973385241) (lf 5973385241)) (node (lf 8121147507) (lf 846764700808478740) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805829777) (lf 123156242038880) (lf 10805829777) (lf 10805829777)) (node (lf 7822338331541218279556) (lf 7822320301741961707564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764448) (lf 122606285078542) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457291) (lf 936852087324147772) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 6494019616045590200356) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 1008885487810838544) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453641) (lf 1144008871808794668) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 129756533358700) (lf 1925315) (lf 1925315))) (node (node (lf 13490069641) (lf 3408201) (lf 9002812845468741419056) (lf 13490069641)) (node (lf 33538393350157) (lf 9371954874934276915216) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 109959484866612) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 7010528434717234380808) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898505) (lf 3539321) (lf 44531361898505) (lf 44531361898505)) (node (lf 63225878454323) (lf 1080973869248479256) (lf 63225878454323) (lf 63225878454323)) (node (lf 696403) (lf 139646433460278) (lf 696403) (lf 696403)) (node (lf 7584194641) (lf 8781496932788888633356) (lf 7584194641) (lf 7584194641))) (node (node (lf 3959676955) (lf 10939727924) (lf 3959676955) (lf 3959676955)) (node (lf 12685107373) (lf 9371864810638310735902) (lf 12685107373) (lf 12685107373)) (node (lf 614427) (lf 8855392031758801862734) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 9002866873271107174420) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3211559) (lf 7010564478907416199204) (lf 1089541)) (node (lf 1368229) (lf 774698309066784784) (lf 1368229) (lf 1368229)) (node (lf 128106595131529) (lf 102262634922030) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 1004399485335765034) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3473749) (lf 7010609522600271380530) (lf 13624500363)) (node (lf 103915460010125) (lf 1008893184392282136) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 116556554731572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630988) (lf 9002857859474782650376) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 114910844559503) (lf 878304191582781456) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 123153624596504) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 8855392020763685584954) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919390896) (lf 1062937482520002574) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832378005) (lf 1008908582051905594) (lf 14832378005) (lf 14832378005)) (node (lf 140200551866527) (lf 86869741076510) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 1080980466855444564) (lf 2056347) (lf 2056347)) (node (lf 1148553160883421374) (lf 855775199403425830) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 7231970444888118886438) (lf 11074117765)) (node (lf 15637815433) (lf 954842291477331984) (lf 15637815433) (lf 15637815433)) (node (lf 13758980235) (lf 1144030862041055278) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 1062972120223285308) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758505101) (lf 3440993) (lf 9002893916859104002108) (lf 13758505101)) (node (lf 34637904994319) (lf 8321875992) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1008908577555300406) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994217999302828) (lf 846764700271607820) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013707411) (lf 900827138461597726) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399019) (lf 86869472034846) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 8855355999663247949896) (lf 1777815) (lf 1777815)) (node (lf 68727597867061) (lf 7674692289463813898254) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960982613777399822) (lf 954876383787122766) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 94566053478444) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 87970057707528) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 882802294725836848) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 8707664936990316838954) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 7600977371862391160848) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 131948911968308) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040712) (lf 738678308946083848) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365063) (lf 3244397) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695688749) (lf 116553870131224) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556937) (lf 113258019799094) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374734) (lf 7010528436916257636364) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3691192343) (lf 113260637044782) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 927828389891850270) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 109959485259848) (lf 8120901705) (lf 8120901705)) (node (lf 8523800631) (lf 6272631656766815633428) (lf 8523800631) (lf 8523800631))) (node (node (lf 123705863954577) (lf 123153624596547) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 900814491796176940) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1071979316391034894) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 1098981673909780540) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 7674611236765148987428) (lf 1335429)) (node (lf 15369347237) (lf 711647909048991760) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 131948911951918) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 950356289404665892) (lf 1597603) (lf 1597603))) (node (node (lf 2885787659) (lf 3391821) (lf 8560136023695180660784) (lf 2885787659)) (node (lf 59927477723173) (lf 79173159682064) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465358) (lf 1080976068271767604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 7010555456314998652936) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 3416479) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031319406406334308386) (lf 112158508154904) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728707) (lf 900822188109135930) (lf 1728707) (lf 1728707)) (node (lf 7583965233) (lf 8707745985290935238668) (lf 7583965233) (lf 7583965233))) (node (node (lf 1532059) (lf 10939760692) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 8265096195010743402526) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 1008919574282502222) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 801730904363253796) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 7231970443788607258660) (lf 4630585349)) (node (lf 15637815463) (lf 954842291477266448) (lf 15637815463) (lf 15637815463)) (node (lf 8560262142083443769540) (lf 109959484866606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 1071979318270083114) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 8707718984583891894322) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 94561087356952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 123153624596532) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623227781164) (lf 9002893888271801679880) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 114909770817677) (lf 107212048400400) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325524299813) (lf 1144046255204073496) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002017000365523092) (lf 8855446063959214129210) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 9002749776382260445198) (lf 7986913395) (lf 7986913395))) (node (node (lf 14832279693) (lf 107214866939962) (lf 14832279693) (lf 14832279693)) (node (lf 1564833) (lf 900814488306303020) (lf 1564833) (lf 1564833)) (node (lf 6510321741) (lf 1144030862041350228) (lf 6510321741) (lf 6510321741)) (node (lf 8523849825) (lf 801734202898137130) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 8781496947082539794470) (lf 13221798021)) (node (lf 32438747504683) (lf 1143993478645465104) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 1144037459110920238) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1071979319612260414) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734477) (lf 3162467) (lf 9002947960054632546364) (lf 13758734477)) (node (lf 25841409253391) (lf 109955995041816) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 954873077803057206) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438094895) (lf 6272631652368769122316) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 1080971123556745246) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 900806791724957726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023623) (lf 927851482454802504) (lf 2023623) (lf 2023623)) (node (lf 112434676543674628493180980) (lf 9002857862773317533710) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 105014166282383) (lf 113262784905294) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 1008900880973873196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 1004417075240370184) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 1071953479075741744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3350935) (lf 7674692304856976687146) (lf 1122313)) (node (lf 33538393350187) (lf 8265069165716397735952) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306960662733) (lf 900822184887795764) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145191) (lf 846764700003172360) (lf 16175145191) (lf 16175145191))) (node (node (lf 113810124955783) (lf 3342703) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124826914795126800) (lf 8321941528) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 116556286296118) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 6936768482219049484300) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 10939727918) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150619963546) (lf 86869472100382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 8855365009061525962828) (lf 14564368585) (lf 14564368585)) (node (lf 139654554599654) (lf 8707601874500905631764) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1843361) (lf 131952335093872) (lf 1843361) (lf 1843361)) (node (lf 98531217785703672605851654) (lf 927836089560449068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876611) (lf 116009886548010) (lf 876611) (lf 876611)) (node (lf 3457297) (lf 1071961175657136190) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 6567833613938326896676) (lf 1335431)) (node (lf 30239724199943) (lf 7822131135164449013776) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527527676485877768) (lf 116553870131246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 1004406082002976804) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3440975) (lf 9002866888664269963312) (lf 9597722763)) (node (lf 130304007577771) (lf 86864505847832) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858300559) (lf 1008919572671742004) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 7674647250169005228040) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750792) (lf 3359103) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102266595197074) (lf 113258019799064) (lf 102266595197074) (lf 102266595197074)) (node (lf 64327135043605) (lf 8265060181606887161914) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 6936642382528994508814) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627475) (lf 139651063988276) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 9371900839435329765406) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 9372026966613175435342) (lf 1827019) (lf 1827019)) (node (lf 68727329366077) (lf 936838893184614436) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 8781496945983028166692) (lf 2483200005)) (node (lf 1450149) (lf 79173159075856) (lf 1450149) (lf 1450149)) (node (lf 8560262142083443769480) (lf 112158508154926) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 1062972119417978928) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940491) (lf 3539287) (lf 8560145037491505184828) (lf 9731940491)) (node (lf 8707709976289488437388) (lf 1008900880973791256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 1144046255204073524) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 9002947931467330224136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7674638247921714299016) (lf 123158389325848) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11363716799950764785684) (lf 774706000413687838) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 680007) (lf 1080966173204283450) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 6936741461720796839950) (lf 16846332147) (lf 16846332147))) (node (node (lf 990879889287708812) (lf 927851487487967304) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1450145) (lf 1008900880973807660) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 9372026976508780085344) (lf 8389369933) (lf 8389369933)) (node (lf 8389599345) (lf 936842191719497770) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 6936768498711723900970) (lf 4764803079)) (node (lf 90067113590792198824411146) (lf 837748703850086416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551661581) (lf 8322482222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 720654014831771656) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 3342691) (lf 9003074060844199149628) (lf 43432789811215)) (node (lf 61026049810447) (lf 123151745187864) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573325) (lf 1008918473160097846) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 7010501415318493364236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 1144021518340046878) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559979) (lf 1008893184392462366) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 9371900862525073948744) (lf 1777753) (lf 1777753)) (node (lf 134706416615636) (lf 738678309751390228) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8191210140627843104918) (lf 116561319755860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 8264979109117012951084) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 950356287794053132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 1062947379332612146) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 9002857878166480322602) (lf 13745036271621)) (node (lf 24741897609229) (lf 8265096187314162008080) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1080966172666970164) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 1062937482117349384) (lf 15638241481) (lf 15638241481))) (node (node (lf 927828394321764490) (lf 3309941) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879686289) (lf 927843783054671896) (lf 11879686289) (lf 11879686289)) (node (lf 132505178546321) (lf 123153356161078) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211049) (lf 9002803818478277361676) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573011789929414664) (lf 139648916504622) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723570860085) (lf 8264979101420431556638) (lf 68723570860085) (lf 68723570860085)) (node (lf 761931) (lf 8855446073854818779212) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 6936768486617095995412) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 139648916504696) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 9371900847131911159852) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 96767761440816) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 1062963872007028816) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 6272640672762163413028) (lf 90119)) (node (lf 1466531) (lf 79168461275152) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 1080958476622889004) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 104464342835262) (lf 1892547) (lf 1892547))) (node (node (lf 13490004103) (lf 3293511) (lf 6936777509209513541680) (lf 13490004103)) (node (lf 33538393350181) (lf 8855446040869469945872) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 1008916274136809524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742795) (lf 7674593206973476683784) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175854093) (lf 3424633) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 102262903357464) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 1144046255204073526) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584194665) (lf 7674692288364302270476) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269787) (lf 123151745310772) (lf 1269787) (lf 1269787)) (node (lf 1423205656064114732) (lf 900806795214782494) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 680011) (lf 112158508515404) (lf 680011) (lf 680011)) (node (lf 17114816755) (lf 7231970434992514236436) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335443) (lf 3309861) (lf 8707655926492527198244) (lf 1335443)) (node (lf 10847144912192639614982) (lf 7822194185559232315408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035269) (lf 918836583665713198) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 1099000915631702052) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3375445) (lf 8781713125362212110384) (lf 11476787339)) (node (lf 130304812884139) (lf 918821190502694936) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297862) (lf 1008922871206674484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 8560136001704948105224) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114908697059469) (lf 3539327) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661834789) (lf 1144030862041055256) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771093) (lf 927843785873408058) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 882793497424855054) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684845197) (lf 10939760694) (lf 12684845197) (lf 12684845197)) (node (lf 12819325087) (lf 1080950780041494558) (lf 12819325087) (lf 12819325087)) (node (lf 1728667) (lf 1008922872817385556) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 765703206855852070) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074084997) (lf 3326257) (lf 6936768496512700645414) (lf 11074084997)) (node (lf 15637717129) (lf 79172890689552) (lf 15637717129) (lf 15637717129)) (node (lf 5167996939) (lf 1008922871206674478) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 1004417078730031164) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3318163) (lf 8560172059089269456956) (lf 95117487743109)) (node (lf 34637904994343) (lf 3624255512) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395977) (lf 918836583665713206) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 738678309214519308) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3422724115) (lf 139648916504600) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 86864908632094) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827033) (lf 1144016568390221882) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 9002812826777043746830) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 918828887084269612) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 1144046255204139120) (lf 1810645) (lf 1810645)) (node (lf 3187075) (lf 801737501433020464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 9002803834970951778346) (lf 11208302727)) (node (lf 837764100167843978) (lf 8855337954478412857360) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 113254932594740) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500738633) (lf 7674485120582419595272) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723237347941498886) (lf 3342697) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 102258474139672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 954876376337989686) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 6494019602851450667020) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116558232961156) (lf 107213927415852) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276715) (lf 837756396002263070) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 1080973869785677896) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 855771900063236116) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319071) (lf 123158389522528) (lf 1319071) (lf 1319071)) (node (lf 8412634141899923931268) (lf 8265042159511796252716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 1004396184921784334) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178765) (lf 1044938478381236284) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 6567806592340562624548) (lf 1106053)) (node (lf 10773348923200854310916) (lf 79172890460176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1144008871808827436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 129757338665068) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3424585) (lf 7010609521500759752752) (lf 900799099506311300)) (node (lf 59927477755949) (lf 1080943083460100112) (lf 59927477755949) (lf 59927477755949)) (node (lf 61028331806735) (lf 1144024264971190324) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 7674611221371986198536) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 3187075) (lf 44533509398543) (lf 44533509398543)) (node (lf 63225878470707) (lf 109959484866584) (lf 63225878470707) (lf 63225878470707)) (node (lf 942163) (lf 7822320309438543102010) (lf 942163) (lf 942163)) (node (lf 7584194609) (lf 9002857861673805905932) (lf 7584194609) (lf 7584194609))) (node (node (lf 1302683) (lf 8053612596) (lf 1302683) (lf 1302683)) (node (lf 1548461) (lf 927828392710619166) (lf 1548461) (lf 1548461)) (node (lf 1007643) (lf 954876378753957966) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 747687708834709540) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3227943) (lf 8707664933691781955620) (lf 872488965)) (node (lf 11208532105) (lf 79168327237648) (lf 11208532105) (lf 11208532105)) (node (lf 128107668971721) (lf 102262903357486) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 1004406082405629994) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3490133) (lf 8707709977384637136946) (lf 1155085)) (node (lf 130304812884133) (lf 1080950779503951896) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 1144030862041055284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 7674701293364533772296) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520417976457) (lf 1008913528579162128) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 1144037459110920216) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 954865383637680186) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 1071944681774759950) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12684894349) (lf 1008913531397734458) (lf 12684894349) (lf 12684894349)) (node (lf 139650796044446) (lf 1144001175227400222) (lf 139650796044446) (lf 139650796044446)) (node (lf 9224371956932425629850) (lf 1080980467123880020) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 1071947981517602854) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 7674692302657953431590) (lf 13221601413)) (node (lf 1908873) (lf 1008885487811084304) (lf 1908873) (lf 1908873)) (node (lf 15772278987) (lf 1080987063388209198) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 1071972722408276028) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 3490145) (lf 8560226102284798001212) (lf 112711552868493)) (node (lf 61027123601455) (lf 139646432821272) (lf 61027123601455) (lf 61027123601455)) (node (lf 53331750395921) (lf 1080966172666970166) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 855771899526365196) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 918841536971112478) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 86869740470302) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 918844283200045128) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 8560136005003482988558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613777367054) (lf 1008919579315667022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 94566321913900) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 87970057805832) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 936845490254381104) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 9002812842170206535722) (lf 13355835527)) (node (lf 1053944578863022218) (lf 8265060158517142978576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871693) (lf 8053506100) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282196222757368004680) (lf 765699906710355976) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 113809185431687) (lf 3342701) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695688721) (lf 123151745204248) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178579145) (lf 1144027563506122806) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341966) (lf 8707628891700623392780) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3691241495) (lf 123156241842222) (lf 3691241495) (lf 3691241495)) (node (lf 7010609527555859234970) (lf 954849988058726430) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 1144024264971583560) (lf 5973286937) (lf 5973286937)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100813471) (lf 123158389555296) (lf 15100813471) (lf 15100813471)) (node (lf 5302198343) (lf 918828890305691692) (lf 5302198343) (lf 5302198343)) (node (lf 942181) (lf 1098959680724262932) (lf 942181) (lf 942181)) (node (lf 3162383) (lf 882809991307231294) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 8560054952304818077732) (lf 1597573)) (node (lf 15369281669) (lf 711647909451644944) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 8053489710) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1004399484933111844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3457357) (lf 8707709976285125509168) (lf 2885804043)) (node (lf 59926403915789) (lf 1143993478646005776) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 112158239719476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 7674638242969750470664) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 3441021) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 1144026463994478616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990867) (lf 900822188377571386) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 9002893890470824935436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579283) (lf 8322048052) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 8855392005370522796062) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 1008919574550937678) (lf 1810635) (lf 1810635)) (node (lf 8389566525) (lf 846766900637040676) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 7674692301558441803812) (lf 1409392645)) (node (lf 1368201) (lf 1008885487811018768) (lf 1368201) (lf 1368201)) (node (lf 7969930299079227113608) (lf 1144024264971190318) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 950362887279837232) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270329483274) (lf 3424599) (lf 9002866889763781591090) (lf 9887797121270329483274)) (node (lf 8707709976289488486564) (lf 94561624227864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 1144037459110920244) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 8560226073697495678984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114910844559501) (lf 107212987154456) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325524299797) (lf 8322482200) (lf 64325524299797) (lf 64325524299797)) (node (lf 778329) (lf 1008908579166224442) (lf 778329) (lf 778329)) (node (lf 7852679219) (lf 6936723447322287325198) (lf 7852679219) (lf 7852679219))) (node (node (lf 14832607381) (lf 102265521143866) (lf 14832607381) (lf 14832607381)) (node (lf 12819243169) (lf 918828887084220460) (lf 12819243169) (lf 12819243169)) (node (lf 8389402717) (lf 1144030862041382996) (lf 8389402717) (lf 8389402717)) (node (lf 8523817073) (lf 846770199171924010) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1105927) (lf 3506485) (lf 9002857875967457067046) (lf 1105927)) (node (lf 25841543503883) (lf 7822257235954015617040) (lf 25841543503883) (lf 25841543503883)) (node (lf 59928551710789) (lf 131949449314350) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 720652915320127496) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 8707908141265799938108) (lf 7527046280383705464964)) (node (lf 61026049810471) (lf 112155286732824) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 109959216431158) (lf 62128917192721) (lf 62128917192721)) (node (lf 110621361578709332567834702) (lf 6493992581253686394892) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46730922074131) (lf 107212987891742) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550665754) (lf 918821190502875166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 927851482723237960) (lf 1630359) (lf 1630359)) (node (lf 134706416615636) (lf 9002866869972572291086) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 105014032031887) (lf 1008922875703066708) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943859833552900) (lf 94566053494828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 1098953083654496264) (lf 2089183) (lf 2089183)) (node (lf 3514795) (lf 1098975076840013872) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 8560136020396645777450) (lf 13745036271623)) (node (lf 26941055131661) (lf 8855364976076177129488) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 927843783054671924) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257865) (lf 855771899257929736) (lf 15638257865) (lf 15638257865))) (node (node (lf 711647915559436422) (lf 3482023) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1369155862660497424) (lf 139646432886808) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 132505178579089) (lf 116556554731574) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211053) (lf 7010555458514021908492) (lf 7584211053) (lf 7584211053))) (node (node (lf 86871553228934) (lf 13087211566) (lf 86871553228934) (lf 86871553228934)) (node (lf 9224218816401005428890) (lf 86869740535838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272265) (lf 8855392030659290234956) (lf 15101272265) (lf 15101272265)) (node (lf 8121131113) (lf 9002749779680795328532) (lf 8121131113) (lf 8121131113))) (node (node (lf 15100813457) (lf 131954482577520) (lf 15100813457) (lf 15100813457)) (node (lf 13893181639) (lf 8265096202707324796972) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 122606956314666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 1098982773421408318) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 6936768495413189017636) (lf 1597575)) (node (lf 56628540203047) (lf 8264852992934283558928) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485861384) (lf 8053506094) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 950373881590972452) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3457359) (lf 9002893910262034235440) (lf 10403029131)) (node (lf 103915460059301) (lf 86864908501016) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 1080977167783411764) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 9002812823478508863496) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605734408) (lf 3383707) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133053390676130) (lf 1144027563506122776) (lf 133053390676130) (lf 133053390676130)) (node (lf 102762974726248130400632900) (lf 918836586618650682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 738678309348737038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627467) (lf 123156241842230) (lf 12550627467) (lf 12550627467)) (node (lf 34638307647519) (lf 8855446048566051340318) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056415) (lf 113258020143182) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 1044925284241702948) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 9002857874867945439268) (lf 4630683653)) (node (lf 11879620745) (lf 837748699420852240) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443753096) (lf 1144026463994478638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 1004406082942500914) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 3359067) (lf 8707718990081450033212) (lf 112709673787531)) (node (lf 26941189349415) (lf 94566053412888) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523123217) (lf 8322482228) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057627309) (lf 720654015100207116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850316) (lf 8053350424) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716796102272647188) (lf 774706000950558750) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 679959) (lf 1080966173472718906) (lf 679959) (lf 679959)) (node (lf 16443662515) (lf 9002776797980024717326) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282853200020) (lf 1008916280780783688) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 104466222547104) (lf 1080958476085477420) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101305045) (lf 123153624793184) (lf 15101305045) (lf 15101305045)) (node (lf 8389599329) (lf 1044928582776586282) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 7010555475006696325162) (lf 2617368583)) (node (lf 90068884532267570048622626) (lf 9371783738148436525072) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100344827939109294114947140) (lf 139646433427502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 6272532570977943535624) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 3178857) (lf 9003083068043453907004) (lf 43433863553039)) (node (lf 34637770711055) (lf 131948911951896) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595533) (lf 1080976068271767606) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 8560027917512914272268) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801122309) (lf 918828892922937388) (lf 46732801122309) (lf 46732801122309)) (node (lf 138001528627387) (lf 1080950779504132126) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 8855446071655795523656) (lf 6510288981) (lf 6510288981)) (node (lf 134706416615636) (lf 765699907515662356) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8191210140627843104910) (lf 116559172304980) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 837764096744439852) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 1004399483322499084) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 1098976176351641650) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 9002866885365735079978) (lf 40133852274697)) (node (lf 59926403964965) (lf 8855391997673941401616) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 102262634922036) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 1098966279136378888) (lf 16175145161) (lf 16175145161))) (node (node (lf 927828394321764486) (lf 3342709) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16174686381) (lf 954865381221548056) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 123153624596534) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 7010564465713276665868) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275853262868) (lf 139651063988270) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 68723570860077) (lf 8855274911780210950174) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007709) (lf 1008918474770874444) (lf 1007709) (lf 1007709)) (node (lf 8523849851) (lf 8707655917696434176020) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 139651063988344) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 8855446056262632734764) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 122607358967856) (lf 1876163) (lf 1876163)) (node (lf 3227925) (lf 1071971071261786192) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p28387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17dc341831b01721154361431b8de60bca10bd133048a3adc1168e870c9a45841328e9d047a3a5c100895f0022004c016804d00aa085c0288e5b1d6639ac1e1861f06520cc47528ebd06363a3c8a7914d22460c2c41c845508ba1f3475c88d90bee1a0c365431b828e3acc30f83c30c9a121434a826d0d960d7422a8eaf0686088c415882d0f8e1f2c43c884b07ae0c6c28d87330eb912167598e5b1d72121422e8bc692bf44cc1228eb7045a3a1c326916104ca3a7410082190c3218ec320863f1d723acc75e83c30e6e0cac1988ea51cd6459474781b30d9920be3e6882e8d9b080410c86411d6618ec75c823d1d2e396c242845d12be1b328b2d1550d1220ec46ec5f70faa2372899c23d1d2e0804138916522663a3a8b2c271048a3adc1168e870c9a45841328e9d047a3a5c100916322ca3aec8b382190bf6186431d86410c7e09b475c8eb31d7a0a3c34283c30e6e3a942fb835d11ae3abc3e58343105a088a8b3d16504e2091411e8e97009a085c72d82911d721a5439786c4a2cb458c13882012239458e138823d1d2e080400880a10432396c31d82911d7145861328e9d047a100411691188cb31ac4293c45508ba2aa47594401847a3a5c10091611d5e08b41228e8705960b2475d8e670d36029c137826b06ba08541508ea506520cac7358ebd054601ae6e98dd5076a0ea41d381430e621ba407b86050cae01ac3ae85270a5a156c21c83c900de129432c8400a2c308f474b82c7064708b4743426584020c8c735805104ca08642fe90e8a24b449474751558d12097a132c23d1d2e09c41328e8f045a091488c8eb722aa45428afc6c322a71a4434985aea2a309c411e91511d2d3a567478271047a454c74b4265864639ac0a68201063a0a8c75c8271029a014411e8e9704020d9c1328eaf1d2a18440158057045a09147438eb7058e1934385822522bb0bcc8abc82b121e20fa74ac20121d10c8e74a8e8f06460a7c10a8ea5066e4562191c20122ae17ec2fe863f1d7a0cdc752836106460084136515784020864008801322ae0c8c305826ca2af0d84752833722b63af2401c36110053a5611e8e970402455c74a913384ee09e472d8eb9009a44ca74ad157048a3adc129823d045a44647438e97040245742fe863b0c82085c74a83211d723acc22a80210d121c2c22e825f1cb620d406b87c7020620fc17a515d8c9a080410c8013005a013402a83211cb63acc305912308aa11743658eb8a2b7080431f873f0432004c190515784a608f474b8271042a08b41228e8722323adc32691571d721a2430d870b04be20d43e388df11d219ac87c874d22b33af439f8758a2af09c411e8e970562396c8a69155906a1f1c41f871305e5454e11682451d0e446475b864d044620b43e5883722a3453412f8e5b0d120ac475c514f84a608f474b8201045a091474391191d6e1934111882d0f9620dc8a68e5b009a086431d8eb90d1209e412f514d812a09dc12e514b905a45264888836a28f1ff40b05145828e0c4a8a1c201002208628a0c19506e544fe04a82810706097489a886ea27b080410c513b9cb6013410c5139878e015432083e6a26f182c36248038d2a09b23e8c7d1100544d64878834a26718ec10c448b803209aa242c48b0b2e1212898c575225f171c299512d920221f2895c73f064544a647691219202208a5e3cbc7065a3a0c11e8e97045a4482893c69f015a09b2892c3611d49257e053895f043217ec1355123812a448c3e3882b106a088c12e830906960c7474e51238fce02e2890ce8712be0ba45db9119223f0b241658e671d76029c88ec69b04d53a5630c863b1d721a24385825f0d6220d448788e8944b0c7418f80130bfa0862366ce5b05d2399c09e810714491b2636485fb0d99354e0fe805f05aa08926a6c6030d85352648f881294c7073c07fc543102e242445b40fd81fa006407f4a619d063a941998e6a89ab298c26a8a61099212cc53b4a639a92298453384b714c535266a48d4d0972354a6a4c4d1098a352226ac4d5099612fc6ba4e8d948e2b8403f8c8a94c329b453884bd14c139963bb8e649d13016c32682249ccb1c1c3ca8dc49cc302b42d74e5f9cc2397c74682c31cc9397e16682c11cbd398674a8e6105b23a2288dc0a70d2a09ba2efc5d30bbe1e9c2d484a6912323dc44851199d0e3a5c15f8e8ea22f174c2bb84fb0bc544565aa8b610cd22d7a889c0ed220944462e984dd089212a2882c18f03b510ae2ea9104884310ac210855aa21f1a6c375510d8d3a09aa3bac55b0b5e1d0430b87890ee9442e3c7878d0c2d10fe0cc802a887310fc2a4843895530f1c296863d07d52a7606d8a9c8d2f1a6434b85ae953b2a7406f8aa88ce706440c9802a8ce3245445445eb8ce617ac338446188861182884cf9b047a3f32450cec7047a3b2a3ebc7d71141441e2ea83f70892136c254510587ee12b2881c78b0f5544062248480a1ff3a4c74282c71d411bbe34d826e8ddb1bbc30186eca1fb060c87dc813123e201a1b8c26704d6065434e869f0b5d0d961b280ab04d90dbe1b885ad06dd43e634486aea1ef191c34586daa1eb066c0ee50f386120d1a37fc16d02ba06022bcc6ff0df2435a29bc50d0a6e15e429150f1831e0772877c16f0395027e04f80a30b5d43b630785fb21d7014410c50e9829a0c82873c1f9041d) (q (ReplayFast.packedGroup 6 0x12942ad8681084215d4759851d182117ce31390e68bdf15d42ad434d83f2082a18dc62121cd0abe0298aa8855b0c7418f801b0c0a08a2004c22d0011088e3ea88fe833b24044714037833e0674015400b80da08a2004c0370fa2002c11e91191766088c75287d1006e3a3c743823d2232091475b864d055e1f143e388e900123a5c10a82ad05623ae4385861b0d5e1e748ac42ad855a088e11185ee855f00dc11e91190fa2002c5d980371d1e1a2475c82af05620ab672d8ea5006e08f488c8e8f03fa002c1568eaf069a44fa156c3b51cf500262f78215006e08f488c8e8f03fa3a1c1228eb70c9a3a7415688370f9620b4112800910721f34426800b04463a941a783190e661cdc3ac8ebc855b00dc11e9119063600dc74781fd22a217cc1a780951d4a0ab472d47c583fa20ac41a8225000e0982395c7a10db11b3648887e88cb318d489e45f3806e3a3c0fe87d122a209841a786891d4a0abc75c4223848a3adc01b823d2232002c74b82af1d721c2c11145ef806e08f488c831a870b1f14006431b8fa2002c5d9431580da09ac3018228853f1e5c1c240b9859e0bca035c6950d8900de1008037069602e434d826f053e0a841168e87014e01aa14fc0b90d3600dc1a587d1040209b400880a10d9908663e4800c8173091475b823d1d2e3aec380803706961f44005820101722f2c395863b0d2a0864008826c806f08b47438037062a02e615180b8806f00dc74e822d1d0e0a7c18d435d8c761b1218dc315054201aa14fc69b048a3adc1168e87001608f474b8201014e09ac37782a306ce3ae4757870b058e088e3988c14806f08b47438315054602e434d82a1006e01aa05cc23d1d2e091475b8eb90e1608b4743800b1d761cac1658c1480d7396c005823d1d2e399c09e8107059228ba01bc22d1d0e091418a82a31d720a7c75287d1001608f43988799006e0e143ff890110e100de11e8e97048a3adc1168e8701720c541518eb90e160a7c75282a1042a088c1a18eaf03f6002c01b806b1d7a1e7465d40379cb639ac0a380370632058439987370a361d7c75e43158fa2002c11e8e970402447c5d943138d2a09aa111c0b9048a3adc1168e870c9a07ec3e8800b047a3a5c1008315228a0c4c2f785f30e6e39ac0048ebd00a2089c31f821910560a8c15087c71d72396c474870b0cb102e61228eb7045a3a1c32681fb047a3a5c42587cb105a02e475782c70686088a05cc22d1d0e21243e387d100160c6c05c835d1d4a21bc1c1431b848a3adc42487c70fa2002c11e8e9717660a8c75c870b06351f4611e8e97040209c43e885fb0c763ae414882791cb63a3c050826a8fa309c411e8e9704021f44752828d22752896380866a8fa309c411e8e9704021f4475c82912275257e34e85ae91fb240447648efa2ae0bda46cd1530d951f463e88e5b035e39ea43fc51b0a3a3acc408c3c70fcf11f41f547d9878618a428e83d68fa309c411e8e97040209dc747869522c609aa23dc20121d511ae23d846b0b5d1d7648788488d6b1f6440845f58eaa05843e888fc8a4f1d5422a851b0a3a0fac7594485878e0faa200c3c307ae1d5443f88f311f50c3635782f311d609964888840817308f474b820105960b2475d8e67014e1bba005c2650172002c1a58201061a18fc10c801300a244ac7358e9d06523a942008e8f06a20ec47574401840202e4005834b0c7e0864009912b1d3a0144735804d1cb60154008823d1d2e09b434a8eb905221212186cebd061a100474e430d848a3adc30e822d1d0e193413280b9001608f4100830d06120cc47358051043218ec3208eb91d660f0c2938e8f22321a2411185f7105a244446b4527a1da014405c800b0696080413680a122c61b32200c2650172002c1a5832384022892132c0b900160d2c11e8e97040209c41328e8f06463a7411682451d0e446475b864d08023a9415682af1cb63ae404a86890c361c2c1308835063e1f1c39f88df11d23af4335874d21f110061a5831f063a1cfc0a68ebd066e39aa191c2651d1e09c405c800b06120d3c75282ad055e396c75c80950d123a3c11e822d048a3a1c88c8eb70c9a088c8a5826084cb084c13880b9001608f474b82a3053e0a8475c8ea51cb60df41328e9d0652100419583091cd63af411682450a4e3a1c75b864d0446186c38588330d6a0c2e3ea88ee84cb02e4005834b040209940a68e6b066e3af439f831e84cb02e4005834b04020c7210bc90f105502e60fd8322801745841328e9d047a3a5c11682451d0e3adc3269133042e085410980b9053e0a8c1508ea51d720ca4195861b0e1639ac75e830b0eba002c1e185f5044a3acc4158aa90f8e115447486b086170c2c3f3475d847a3a5c1228eb71d721c2c1168e870c9a1d743f3d15d04451d7611e8e97048a3adc75c870b0c3608b4743864d06863abc18d87c7105623542fb86830d0a3aec035822500be399a035c245047a0804053806b04dd0c6e41f82f28173085c89982451d6e08b4743864d22c2099474e8e8f1d2a454418588370f9620b4112800b01723ae430d9164817308b474382451d6e19348b082171d1e454441b87cb105a08940058007000220e43e688d9106a1f1c3f382651d3a3a541858213042a44cc11e8e97055e0ac47528e5b06520cac7358ebd06363acc554845501710c6e41f87e70c3e) (ReplayFast.packedGroup 6 0x3340de51638392163424951618036059a3ffc56b0b96060c60887fea2b3171c0628165037945462e381bf038205940b1914f817a00aa8a6c867102923f60b6882289db174c2e084ed0bc521f647e887c905720ac20c514b81d203b401551458ba205ac0e5513f9016060a447c909111d44ee0578462a267032401545218a1a1482898c3ef0839213e42787cf801a231c3e750ef82d605fa5d9c5d1074643ba457c5d1073e43ba44cc3f717651fde46888ae8a7721dc3fb4313923e22620c2c205062505ee0c2853b02f514be289852e8fcf144c3f3483d91ee20f2897c4490b5d44ae0b58822a24b16642cd8372a247128407e511f819a050a88ec513226144661a3911386ae43e642e8867922a219a87ac04301ad216e48f885aa1e705d404e802aa1d7201c1f788b3923e22cc2a14ebd8ee21dcc30b4ebb83ce175c44083ab0ab21ea275cc513225d3ade2e984f90aee178244fc8f7113d3ace03f81829d5f1da48794e9789fe179a74ac3ab1d1f17643c585530f513a1e3648fd29d07145c2d74e7b8a8205f2735c07f02f9396e2ec8e5a9ccf159c26985dc8aa7154c2ac8e5b874e43d2293c5130a4d207643b881c9bab205c1a3885f9212217a6e9c17f18232334405c90910152f1e2a18807123e22ca5d9c6e5094d2aa62eb83ab03ba16b43d44a6182da0e54530487f8b9606342ee88c9123e05ac1cc887e9103175c1d590f0902722044094a618ad6172c0c688a9039524763c487870c2d1d1e28b87870e8d23fe2e584c70bb923ee16e909891e7175c3c583ad0f5d14ce28985328a5f0f6429748e38c5e1b12467c5130a5d22ae46888ce863b053418e48a9a1f605fa446c6dd0dc2185a401c55f0a1a05ac0ae81cb1006148a440c91f119121fe40981ca90e705d488948238aca1434411486390ee218a426c91f1239212e07480c5005521260c687810ba205bc184839506ae219c48a8815039520de2e9883690730c2419e48378b86179241ac41f105722a448a888c904b242445548238a4605fc40dc8a9122a2022407c5d707521ea2401c8a9122a2052400c8d110351ffe2b585dc841f010410747e98aea171c29847e78b8a0f6429847d5814244723e8c0811056243c3ed47cd8cbe19742ad47cb8d361ba23e4c61d0eee19aa235c46b0e7e00a430b47c791a2203a3e2c7b705e50a9610280a1054a09b23cec69501420aa4136426584ca2082005c65500151d5631b86ca8e6702ac2d7429f840e0a7a245c65b0d36122c11446b38d2a09a22f8c2070639177e2a4854b0bbd17b647988728a4f16fc299446d82ce171c0e042ad814e09aa0a2c2ad028911ae103873f06411086463888087f718bc36143eb842e207a1c1c5fd0c161b2a1b0c46f08fe16ba156c3bd1cf5097e23685ae829f1bd40a7420b87f600aa0a8c3c30a3a0f520a2ce97028a0ab41a5820700123a0c0a8820b045208e432d8eb71d761884380825f1d1e0d841b38ea51d5e0a1c167838284bf081c0048e8303f209cc162868b04be20e44808823041e00f48748e6a8417081c00d832082a30d2c10386050c161cfc1148ebd003201b411c8e671d6e0544747826b06c20d9c1388ea51d5e0b34389838282a30024741862b03f20b0c139809704ba20e4480882302a208341078ea50672082a156c145040e0ab218fc207063d0fa610386030c1608a400d832487070544159c82104ca0bca14fc019004208a43028324828b3a5c1038e87028a0b2488c82cb058e399c75d8eaf014e1a6c1b3826e828b3a5c0048e8303f20514487881f02a23a941c182b3053e083a159c0091d0618ac75e873f05650e0e10380091d0609c414482730516396c7478eb90142200a159c6190eb10a7e01e820b807239ac0d98e5a82a3081c0048e8303f20de414381511d7a1cfc1058eb90c4e0acc106420b840e1cfc0048e8303f20a7c10582b3a1d2298214fc63700123a0c0168041007a00e47598e6b1cb60f1c29687e682a307e431583350419053e34286ae828b3a1c74b820700123a0c0a2831d06421cfc75e87c500123a0c315834b03f2053c74783611d4a0cd41068823120221c414f414f906a20ac12f825d0be2001c1124145906a3a5c10380091d0607e40108013005205140a8814f029a39ac01e85ed07060c7c2fe860b0e661d143a1873f1d7a18ac19c82111046209448088f311da200447d87c7056609b42358ea5054e3ae41f487950ea90fa60048e830c56374c6ea851b0a3a3acc1f483eb0842115475b870b0d6111ae0048e83067218ac2358eb90f3a149c359446b80123a0c19c803d1ba637540b0851b0a3a3acc23583ea85670024741803d03f20ce43158211104a23cc40088351d2e3a3c13080951cb62ecc15982b710fe0582159c0091d0600f40fc83390c560844411890111da0acc75c870f0f2a43e23e3c0091d0609c4139826d1d1d0e0e0048e8307061f16143827322490e0e1a580091d0639ac01e81f904be3a3c1b08ea514c20e0c10545ed80123a0c0a68e6b007a20d44158e871d2e07e42f685f1044a001c02f8e670f8a0d2c3e38e8f06c23a94530828704220e0e411890110e20e0a3e3c1f904e609723e2c009029a39ac0a78021040e0c7c2fe86050e861cfc75e87c71d721f1412847c78d061a241378e8e8f8b002474183390d06374c6ea826f1d1e1a2c75d87170dd6))) (q (q (ReplayFast.packedGroup 6 0x28b425884c3060619fc39786e50f7e2fca516d211119235243df8a2ca4270e2c0ca83a90f16440c3d4837506e61b743b8826b240300841904be998121efc60343a5874a48025f1c4d309862fa43728be2a42316cc2ee520f8dca129a906c5b3118d482e0fa91eca41305745e452079a924702902c55903c5480e1cf920181b6073a8ffc91d0f4d47f61cc81cc945b47cc5eb8bdf031a0e548a24a2b945a1efc51548af9a9222ba5d9c16b02ba05fc41188070b0235245d951fb8c7619f6026913c8cef19dc33e8616917b22f421083d2a3f319f41ed8434a3ef1e2c1b9458d81ba163424a51f5831a072208cc119039202bc0c381c2a3e7079c5a151f181ba07228f7c5c90b5d46ee0c691ba945707c45154abba3de2aec2b58bf6a3df15942af8abca3db47b43e187bd180528a60f88a28a3db30043e08c0aa3d7220c41451e983e2289a8f3c63907cd06663b4877a81e7066407981daa3cb03748bf51798a3e45e423251e38b7211848bc851ea3c3221448551df8c0a1d6248dc35710da246a8eec73d0eb11ebe3c587aea3b746dc0e151d987ee129a8ebc6e50f4d47560c6844310e9474e02783e4a3a303740e648eb87de23aa8e7c0ef005547360368228a3430fbc8d0510189be44028e5c8df0cd5472640985dca38f190424251c5899e17728e1c5210ce2232c2ee51c1872a06348b8458d8b1a07228dfc3f70a0d235e2b988d6a37b155425748db87b2236a41ac3cf0b7220d42904dd39ba617728ddc39d228946e60b68180a36f013c1f351b582d603740be918d901646328d9c09d01ad46c62ac81dca2ab13e48aa481b82ba206c8d64e7b911e106a20fc41f083a147473d46878d0e1f3a8d7c5770bc946b62dd815d0ea2148a8d5d13f231946a6024808ea34f01d421d51a580ca023a8d1c16b23430374468519f875a46763c587a8a3371ea43d383910d9e073c24a9199913e206204fc09f01ad1b7e22786df094d465e23088970a85465646288e0a3271fec338851ea3230114047518f8186460a8c6c817113a23428c5c385103d462675e87a6a30f010c06b8019011d461634b84a308a5460e2268482a30305b40c1517f87de124a8bec04f090a18e4398517b879e148422f9179912e22b28bbc21b04a145ce4398127017a03148b9482b8b720f3c4158520a2eb03140e25173a20a458e0b9802aa2ab15dc2f44e678c7a0f9a3b0c3ef092d1d6e3b085fd0eb5247e2e185e6922b439c13282f892231634249490f82e6054a484c8b3114d241e32d82288f9f1f3c45e49018ff222f247cc63307cd206e40d817c91ef16fc2b985e091eb0e143fe48f180aa190489e48eb88861242473c6d10921236e1fb843491af16fc2f248d5808a01242984893896e1a8c22f84910626224a468c5cd22c5200e2d98802880318a42004371840a0dc243fc56b10fd11ae103846a8dff159437f489989c62262463c5cb1ccd083e316820e862b081418a414f8c36053a359c2050d65122e102848a90ef07f48aa41cd8ba2073218bc1ff062d0c660ff8318844b07ec112426183fa098212ec1fd04b9098e0fe826287a70f0c1e943d587860f521ebc3c307ad14962868524841b07e410644938b9a124a291c50d0a45147e286851e83a317440e841c98ba207220e7c5d1039d1e8e2e787a28933173424c44978b9a125a248c5cd092112562e68494842307e4108486d90ee21b242cc87710b122e646888b8910b234444247dd92021f7245dc91111750866488821890f7244443d482192222082462c91111d5026e47b809a912f23dc44b47f591ee1fd2443c909110d22de484890690ab242442a4739922a1ce245ac91511691f8e48a87e28fa724543e94895922a2252429c91510a521d648f88b68293247c0a44865923e21923f2c8750fc9230e43a88f4918321d4473488390ea220a3fcc8c70ff11f7e46387de8bef243c2fb43f5921e0fd21c2c90f070922fe48788f08fdf243c3f7473991f21ce22fbc8d50bed22f646d85f69177235c2fb4591918a164245cc8c30b2122de45f8590916b23042c845439172150a444c8bd0a85221e45b8542910b22ec2a147fb916a150a1fac88507e91fe644383f48fcb22241fa41498ff205223f1c7fb0291026e3f2809a8fa71f8c04d400d8fa60032113c1fb044d45c60b781cb8ba2072a8b7c56b0bbb172c2ee452f8aea1714297488183ce220218ec20706391fa628987e88fb300fc3ec400b8406002a156c20505591f5610287d490e7176443951058bb2441288dc20522354436102910ca207175c88146ef840a1bba1f1c3c707c50d96102836482a714640a94229840608a2133c20504cd179e2e985e68bcb174c2f245e38ba6178a2f0c5d30bc114d628985348a63144c29844538796114a1f2c3c707c90f9e1e383e68953175425445e98ba617a2137c20504dd09a6102826884db0814136426b840a09aa255c5d50955129e2ea84a6895b175425644af8baa12ba3d7c5d70f5d1e9e2eb87a68f57175c3d54e9d828a3a72192c20706490c861038320a1d3081c87441e18bb20782878c5d921e1076e2ec81da83bb17640ee41df8bb2077a3d4c5d70f511eb62eb87ac89db15dc27647478ee21d1a3cec2050f39449e1029126a2db170c74bc5d303e63a5a8b5c0cd0381078e2ec81e2a2d316cc411516787de0f3c20d51658b92) (ReplayFast.packedGroup 6 0xed41d38391071606540aa81c10096025c5ba8de519861edc3dc8167003605543ad8ae3196a32ec74b8eb71492023c646883517b701fc73f4b75995e17b45708c6f19822d8460b85650efe486a2f6c7b10e9633845724097832a0e2c1da81c10096059c0a685190042006c1d483a70722055404b875b0bd921de1c0874d0ac616ec29188b1104a216448b834105161e7a438cda71d2e36b22f6c195038217b406580f710e21d347f68fdf0f320c9c80282b11f4921c63e2877f0f6a21c45918ab11596283c3a880db1e6117b6700819506e20ddc3be85ed0f8a1ed44388b23157e1d441c08fec90e321bc67a8b991892369c90d855d0bc921be2dd875123d2208c422c16b16e91f166da8b390f1f342c3bcc5bb23d117b63a687b11fda1e6c1c08bdb158647a45fe409787160ed41d483b3074e0e440aa8de51c061df41b5875b04ba025c7e28fed1fae09d45fd8c0f17862b045a28bd9070f158c90d409782aa0e441d383a9076a0ecc6f28e030efa09743ad836b0f1e1e340ca838b03820d2c04b8fec84bb1de4914874f19ee36dc5cd921b1895025e02581670036008406580f704e21d6c0a68029004e05541c385ed108a025c7e3875b04ba1f143bc92290e9e33dc6db921b17351f167a382c320dd025e437913504e20cac1938097045a0ac410a86170c8a1f147ad8f3f1e863cec15f88768f8b17b44228871105e1f148338d5320911f1612e82c90586411212ec7c518c1025e80d90291e6a025c161825c9c0706541c581c10096059c0a6851900420ddc3ad8e030542389c722832b1ca70c9c7d24e458eb63f7c71fc3351f29389e3ad8fed1c2338447ec4e1989ce179a708c32f1f2d380e135837121da380c7298e1d065e38fa701ce031c8a0cd470c4e0386560c9c7134e019c22380c1958e00a45b0aa40c24de5832a0e2c0e081551bca032c915cdb31a122cdc5d68c5d152a15940b688a9240537960ca838b0382012c0b3814d0a32008400d815524560ddc1b885d51b3e04045d68c5d01ca3792915c77d1b6634246e58b37175a31742b2921b8eda05b40bf88071a92216c42681cf06920b8c3d1516785f60af285cc75b16461d4490d4db183ba07040b98d338096059a677ccd70a4633963fb885689e72c945718b3b160e2bd43dc87b706122cb459990b903ea179c75b84f3161e0f3c58a4cdb8ae21ef43d887bf1b6233e46998dab1d6e3a5c66b8d5d150a215c03f87c72371297e03f8a5e94ab341c6808eb71d2e07d42f38cdb14aa12c427984e700fe33948b38cee86b705b428685710f721edc91585230a4a16042dc835b1a7234fc69081f50e7313cc2f3435b8786173c3b48309072e33ac85b885d10c2216c42f83b110a6219c39c888512062484859833f06b61dec3d1837b03f218b4345864b041e2374414522b8b9e1da40b6850d0ae2229c458867110b622cc35a89050dfe1dec2078ceb1a7234fc75b8d1699d70e5c7574ce18ae216ec3de87b10f7e148c65e8c73196e22c475b816d1d2e1ad46478e6b149529462b291ad115a22c444888590d6a294437f8cd71a8a1ecc3da8d3d1a6e3adc74b8d1500fe296a66bc37d107129462b28d0b0f661ed46818cfd1d6e07d474b85e719ae294425884f309ce01fc670916719d5486e570921b166d48866978cf51b6636d4184816d0f661ed41cb876d068e36b46d388611d6e3a5c3e38d59150215bc9105223a44a48a441a92230e9e1d3467b5229a44e32bc3a58ae2a44f1d3c3a68b24a447489441a92230e9e1d346db83971a6148969128caf0e96330c52487b90f6e32d474b8cbaa44b1d3c3a68db715061ee43db8da91d2e36ba911c16d0ef220d43a7874d1b6e34c43dc87b71d5e36a46d788611d6e1f1c6ad922180fe46e241ac7770ef232bc3a58cc30f721edc65a8cbb03ea3adc2f388351919487e2f283b10a9a07728c9cae1197e31bc660856502da16ec2e7876d0f661ed465c8cb31d6e322c8c981f50bcd464e28684f309ce325c65083cf07de464a90ecc6f0e9631c290dcb0506fa2ce457983970612486685b83b121652c2658487b1160945268a48840906b12c4279807f106a3262657ccab195e1ec46564ebf9d7e39740888f20a42b0fdc271843ca41706548fb520987be05943f451f3902648428f4c16d0ea2208a74ec4f702793036008808e862b029c18a4c0585de04725f7c69b04d50d7634a835c945307d45144be9a332125a5f2c0a104d52f460bf834710b6201a55dc3cb0b5d28ae5158bd0945328a455d8bd1980630143d88c00957728a4515ca2b181e1ee46054a2b8f7e1ed46064a29a41628a455e8ac10f7e2afa514c1e714522d045a287bf23e528a655d85d102d62fbc5158bf71452300c5ea8be7180214342dd876900fe1d2c0c1880710121f1c45986711216147c516c4070ef528ae5f7816b157628ac5fd91e917ca16dc5f14a2b82d607c42d98be914562f445168bed17c7134c03f87fe945b28b426987bf17d52f460b585d7071606541d4878b22061ea41ba83730dba1b942a7830704d6006400880ad011e16bc2e4850317c6484474e88c900fe35245e8920317692fbe0b58abb17de2fdc6018c010b761d2c9048822a42723040064bef97de2fec3df8bf897df175c0f88be91456484c90a8be117b247046a488c92422133c2618bef17ea485e2248898a42b)) (q (ReplayFast.packedGroup 6 0x42dc780903107260a5c5de46ff9a3a1aac5ee439797aa1aac66e404584ba1d6c7a3809702aa0e5c0228cd115e633d463785650b761d441be91ad1162209442c89170682160c1d581e71d7616646d8838f0dfe2f5a022c397012e05540228c7f1a5e1de458246ff87723aec3be87890f3e09b413f828b20cd01161cb825d20de3d1c0aa86ff06122b846558a5502da15941d5818f03ce22040ef854d0ab205cc0b3804500962c246d883b902fe17943d6880b1966233490887c1096232e40a186e501f52c262cc87a894bf0e4c12a901320be0a2477646ff872e1e043ad8097063a055437f8e2714aa0df452f8b23173206341ca8a6106ae369c434880b0b8607d459185e50aba05fa52fc37d0b761d4466b90b310ae0ec43fb90b70a460e542b28ab094ab389c5708cab16c216ec0c6839514c232cc2e181f50bce46bc52a8817039529566458ae10aca202c41281810a423a341e784f5192d1bfe12e8f47012e0c741d5818f03ce22040ef817302ce012c0288a510dfe2f3460b82670a6d294617d838f056a446c15e46ff872e05545288abf0dfe2fe2528c39704ba0eac7a38097063a0554133853718922b2c37fc5650ea248c21cbc25d1e8e025c18e81551a86342459b8cbf06120e5c6df8a61175a0eac0f38ebb0b321e246d8838f181609b462e8537872609548354397966e36cc2b2825d02aa170c0fa85e50bce46bc2a5854d1ada2aa49158e971b8a12c427a84e91b0e367c1adc3ef0a6d097604b815504ba0d6c6a18dcb1b66342459b8cbf06120e5c2b2876d02da2f422f6c67f09fa10e21adc31d02aa0d6c37f8a550bda31bc3a88a510f6a170c67e4a55995648843da85c31b4d1bfe85c8ae08bdb16ec1ad81550aca17b43a887b30f6a1e5465c8cb30b8607d42f391550e7238642588c8b192e394c65045ed86b605542dd85650a4622c442c87b509e6170c528919289e732cc66b8d3686b71d6c18e8155198235146da8b391a160df41848751216606dc528425d812e055412e85db0b8607d491185e50aba0d6c3d887bd0bda16ec279852315ee22b44488a548bdb1ec46578cdb164d13ce3de87b103ea170c2f285770aba16ec2f685231162216435a8cd71a322c246a086ff22da297a1adc25d03ea170c2f285770aba025c0aa92230eb60c743b38d4706b636dc59d8d0d198635c40b683091c863cd21adc25d0b8607d42f28577012e0554911875b20de1edc279835b1a0a33648b68a5323222f6a1adc0970eb609742e1815524461edc27981f50bca15742bb8d470f0a1d9c18e835b195e37961848fde89e707d42e185e50aee0c742798b3300a61ce41f2435b8b9e05b41ad8f351919351e3b38cd31a8e2c1c68b8d3102da173c79a47678ed21d9c686425d8eb6025c18e81551a7609743d887bf2466340212ecd3b1c2220d412e8cff165a370c6d4816d0f0a33ac3a7885d06b619c42d8852284bb1ee46f2825c9a7734ec6a387b91a7134ee3d887bf1a7548ce70887b10f7e32dc6d58b2f0e9a48c666b8ce5235948be833877720c545868b09231245e41741498ee6a46309cc14482871dd548be13d827d1de945868b0901f1dae0a048065161a2c23b541469010a45309cc145828720f145ee13d827f212d458613b82751db53bc613982891de141be0079160a08b01447ecc63f22793d6e60a8c7d04aa2f2a6d8c18f1b613d1e008802102cd3d0e2d9912a9e7733c43a78c6a9c2315a47084f358a1a102445388b10ce222cc35a89050302103c3bd4e7381aa0af2729c44322f520ae1f7882a9c8b05ac4549144945b014c24245378b72110c415870722f5102628685370a4a10240c088070d6a22cc4868a2c8813102420a88b312061dea71fc07f2369389e0b7816d156138462b18571164120e61bd88389c0701fc1848e7299c333cc3db8cf88bd71ddc2f5480399c2200a700c16d0e9e45a2670ce11065638fa607c63b056244f25a8c16b02da31cc1d58b5097fb05b48b448fd91fa1f0c3dc8cbc91fb32c43db8cb6915f05b475748039fda394c7ef47c59b960e8c5d6458395e633d44378d088aff0f3c290438781b63d5a0d6c7670ed234020a6c0dd1d7d025e1c58097115e0ef40f881a9035a079c0fa814d0f16482c3d4874321d1097641a83870f722ff20a6c155029a059c007801101ee09742c1858f0afe303c3e2922b106a0e1c3dc8db716762ec43a78802870f36a459688fd19fd05361c5819502aa006c010814d01ee0dcc3be825d84ba33849158de50f722ecc6d48c53165a33fc1c38ba29bcb36dc2d98dc299c316dc2dd8da70f6236aa12ec25d181f33846f28c0f0f6a31441d08cfc99c348ac41a8bfd17671ee462983a119fd09763ad87c5245620d412e8f57213a3c440838b7595321ee454547c596ea2ecc3e287b51b4e2cac8f48cfc97671ec43df8ce11b5522be04b838b032a0efc17d88af0382012c0b38021029a0dcc886836e915f06542cc912506ea43a40a6860b02ce0044135409782aa0e441d383a9012e16c42e188af176637963d887bf1b5632dc670cd0123d22cba5d9cbb3181f1f146604bb38f6a32cc6d3886f165522be5d98db31a12372c59b8bad18ba05b42b2921b02fe163c4578806976720d45d98bfd9b6e343459d88fd8e9e23f25d9c7b91b522cb467f8ba30ac61d3c5d94835996a1ee466140978752) (ReplayFast.packedGroup 6 0x2bbc79d85bb22550cfe19f8ad1243a3d0a19fc74f0f7e3d0c57a40e199ee1efc6784097808a3844029875b012e0c740aa835b01c20cfc3df8d3114c22c9219fcca71b5234ac37f874d06fa285a070c0e10b761d2c29187bf114e352419f91c118f50cfe3a585bb0a4622c442c87bf19ae47a458040e18a1a05bc2e8876910ea32d44f48b2d13da34e43a78309031a0e54757885d10c2214c33887e30f8e20044428c5310720cfc29291b903a20384107803500ba462a43ac8751902298457148758b6605bc3a78523114e216c8b48b070ec30e54757435b9c220d6c204cb9b0f7e2e521adc35b16c62e8c7008ab286b716ec3a585230f7e22c45be8a1b16b9053602980450eb6025c18e81550b86179c8d785e5096215740a6835b0e9a102474b84f509d21d8443a8a190b76148c3de88b116fe286e42c8cd694331ef45cb48758e9a28243de85d11a5a36346bb87810612335c0c684430b7a390443a8850941305bc2e887690e9a16ec29187bd1162216466b8b031e6a344a3b0ca09143233146658ccf198e1d846644a198ba2063450c87bd19e528663c0874d0a1a16ec29188a710ea1ef466f844319d128265b68b6916de2dcc3b08b6a88130534022835b0e9a170c2f2855d235e014c3ad906f012e0c740aa9191081228245b38aa114322da45b7878106fa01fc75683b9071e3a64505c877167d28263a687691bca2de45518b7b143605b479a807f1bad102683785c3235e46440a6804506b61d343ad8097063a05542048a0914160df41848a17872a4862505c74d0ef2343c5ed8a56941305ac3a691af106e281666a8bdb149922a60b5874d106f16ec41144098ba20534022835b0e9a170c2f2855d012e05542048aed15ce14342dd8781031a148c45388750f7a2bc470c873915d6110c5744409829a01141ad874d0b8617942ae809702aa10245058a090b7633ba204d06f0b8646bc8c8814d008a0d6c3a680530eb63d1c04b831d1cfe3f7c3de830916060c0c70c8fd701f2042c798435b829a170c2f2855d235e014c022875b20de025c18e815506b646442048837160e2bd49138de4906f20dc67b8cd914a61d3c5ed4837906e34c46ad8e03150520de3b4816b0ba21d3c79a8de51a2d10265bb8b83170e2acc5108b9b061201fc3a78e9e86b705342e185e50aba179c25891af00a6011404b815506023a5c27a84e9106e0d6c2048b8b170e2ea45cd876117210d6e5928b0f162a2ccc1ad8b1c906f33dc6828cd919c633b43b0c669105510260b585d102aa1da42048d171a621d3c79a44098ed205ac0aa818d06120e541a3885d10c2214c33887c7100206040e8807501b204ec06584091b22039462544098ed21d3c41c840917d905362e185e50aba014c04b8155029a2d8c6408c7115c6190e0c6839504bb05bc4549170829b09742e185e50aba46bc02980450f42025c0aa814d0ec23a5c3218e9714091d862f2855d0bce12c48d787611c321ce441b8b5b15b6321464d8a4107de38fa41bc5bb0e96148c45886b5106e2a7c5aa8a1716a239aa41bc5bb0e96148c453850d0ba244ac5698ad915ae1e048ea4761940a190e2dd874b0a4619c448281b7222a44ac56a866915bd06de3bd87bd0ed231b20a6c1b704ba170c2f2854b0a92179c02980450eb63d1c04b87ad0f5216b4377814d1c3244442748643077e070417d804b01ad190e1c78a050e961ef460a8f5b16be291406d8f3e829b170c2f2855d0bce12c48d7804520de05540a6824923220efc74b84f5071e190a0a6c1b7029a0c0409d81b3077d053604b8f4704ba170c2f2854b0f5a1bbc36781b70aba179c25891af00a601140aa814d077e0c0c41b8761140b1ef465447618b761d2c291912b114e0c4c3b048378f7a2d7a0a6c155077206cc0a685bb0e96148c45383130ec244ac5aa8a17168e01fc72f476195aa281456c8ac5153a1d820a6c13b16b6326c0a68a40836f170c2f3805320de3d1c0db46438c861ef46548c9f191232542dd86ab1ca5190e3de8bca836f040427480f680a709740f388810a9a20dc12e8a55012e3d1c1d581e7031e077c440817302ce01440258a5104ce06dc022891900a61efc5e44053812e097402281e7031e0eac0ef88810ab205cc0b3804b00a229440db8f4704ce295448c8e1100a6005c00a831d0eb61d1c0aa916106f23aec3d6877d0f7e329c2dd874b0a461ef44128cb1122e22343cf867b0d42190a48ccc8118e224645e74a5583ce0eac1dc8ebb0b3236c248cc3ab14be30620dbc09704ba0eac0c781e703be22040b9816700a2012c528854d008a1d6c7a3831d02aa06dc75d85990f1236c42f2826d06f20ee4708891914aa0e5c3a785b319fe34e41848f0120620a248464a5597f616cc601491992322f645fd8be106121d3c2918ce5067924661cb874f0a4622c442c83411de23bf413e9066872f34c467b8c4b061214da0dbc09704ba079c440817302ce01443ad831d072e06dc40147eba2421faa1cbc09704ba0eac0c781e703be22040b9816700a2012c52880530a9a01143ad8f47063a05546d883791d7617943be87891c2209b41cb89190b6e16ec6958cf117ee1bfc29b8c4692331d343cf8919122e1fdc42a8523067a1efc37fcd2b061233c21cbcebb0b5222042a681e70bca1d341d5818f03be294418e86a109121efc1cb86ff0612)))) (q (q (q (ReplayFast.packedGroup 6 0x345718ad70e721ef456f4219a35e3234641873901331ef4644400d872a06340b785d10b86158c2868769067e3cd40ad8157240e240c453877b0cca199c334868d0b761e0428f83c3080e1fec443888510ce22d440b886103a20d1c1a4805f013207fc187800d0432190c46e468d99321ce465d4643905a1a0c346822506b20b241bc81bf032609bc83f83b320cd06de8d785e70ac614343b48b63153e2d545ab874b02da1ce426e911516b206dc2e683ef23c10cee0228053067a0d5c0a685630ed20d6c2e1833f0e9e0c24321815d02da1d6c6f7833b1e6a214442b885b0fee3abc8d68395235e2e1a343c5f11ec5190e3a7814d0ac60d6c2e1875b0bca152c34385b90c860f3c28f88a7104a216c43289170ef21f1e559876182de1d823bcc309067e0df43c087b10f8e1e7c1c786ab15362b0c0c6839506891a1e2e185e50a96179c184874f0ac614343b4835b067e1a1c3bc837d0f8e1ef43d887e3154e2c5c0b7818d072a0d1487c8eae8fc717942a585e70e7213745578b19166a17440b7818d072a0fbc1a2886d11111de63b48ab3162a17440b7839509ba3abc58e886107de2212343d1af161e2c2c39c87bd1619190e184874f0b860cfc2dc91af161e190c1be86ab0f8e0e3c55c464386122c3c552837d0f0206341ca891b0f3d05362b1850d0ed20d6c2e1833f0eb6190c0a68b53147e320456985d102de1ef48d78c7d18ea386403f8c7721d646020a6c7690e9e05343bc8aa30ba205bc3a785630a1a1ef48d78b0315f2386439c8afd0d0e0fbc484477982ba1de20a6c14d160d190e1ad85c3067e445c74b86430bcd1a1e2dd91ad0a3e2be41e78afa8c8712c427a84e90c8632043de8c7c8c87158c3218d211a2e2c1c69f8d290cd2057441546438ac61ef45818b7f02ba28221abc053067a01142e1833f06ae3a5c32185c31d2e1d6c3438ca90f7a32b2343c5c31d2e0d6c19f83090d0e06fc0e28191019603342f887e30e9a0df43e347e38d922fec6d78d7b06f61a9c85746878b863a5c2e983b1071e179c2f284f509d21514343831f0be2182c3a280210322114c2d746878d920c243438b9b17f636bc6bd83950d4e42d2343c3090e9a28641ca90b686af0cf4029804506b6170c19f835716b62dec5558a1d061246bc2f28b850a9601fc3438b9d0eb62e6c3a6837d0f8e0ec41c787a90b5a1e1c0de831f14323a7c39c91868f8f06fc85981910be11a1e022835b06ae2aac50e85c3067e014c19e91af170a01fc0b6857116f62d6c67588610f8e4602232c309072a0df4856435780a605bc19e8769008a170c19f91af08ca343c1ab8c848b07200443044658b8617942ae8053008a0cfc2c18a4118f2119456d45838b8617942ae85e70962014c0b7833d008a0cfc2c18aff14ae01fc8c088071a920c4c8d08d231c32190e69687bd1a61160e029816f067a1da41abc309031a0e541a38861100245c21a2c37907620d5c3be87a8867b014c022835b0b860cfc19e8d2f16462e648d785e51ab215741a28a8108cb470403f8817101646021a2c33d008a170c1ad805319560cfc69783451b6a17942a591af1ab2179c2588b99072a0c2471385db1d2e13d427488711af2363c1f7846507620e3c3d48db30d921e1c351831f2169119619f8d2f031a06fc2d687a718921b3c0728464868b2e641ca818d06122c8c713876d068e21844009144867b170c2f3804500a60cf457085650b860cfc63f835b235e160c74b84e9068a32822c1cb6115c2389c74690fd23810d160228053067a32e42e191af19160cfc63f84b106b62d841ca818d1c4e0fbc1a2846501ca305a232cbe903a10d163698c16867b0d6c2e1833f0eb605640ae8565067a1d446a1864317590cf62e1833f06b605340ac433b9f0a0cf42f8837902bf06440df41598a1a389c4a0893f160a2ac459b8309031a0e542e885bb0ea21e041be835710d221ac432885510be200445c891319ae0cec1a2834703a21e7c0af81590ed61dbc04c805f0c4e1a1a029c05319ea2bcc637815d008a0d6c2c14053808a0d6c0298aed0ae22dbc2e1833f1996063463485e7235e179466a854b08ca06fc0e285ad0fc60e441d98c1d10723a5c065812709d233cc5e98ce706f60bb40728f4090732bb40b58a4d039601fc87e47e3877e1ea41818ce088cb170c2f2854b07620e3c3ad8cf70f6233e423285ad0f5111962e18c690e9a46bc57681bd0f7a33cc8b68739230e28121adc5c3031e487c0df4053808a170c19f8053235e318c23283b10bca31c490e854b06b606f42d687a90f6231ca232c5c3235e0714631921d06b702bc2b185c318e20d6c63287390f7a31b21adc5bb0bce12c41e7851f23c622b463388971c3211943518c6c867f06541c581be812f16e41e7917880a71d3c022875b00a6025c0a68af4812f1d3c04b8ae7029b05747b540978e9e1e041be8097029a0cfc18187bd15e10cfe1be833f156e0e3c7f6433f86fa170c138833f037e071484d8193032217c4859832d207e0134607913d21ba17ec13c826d20f90cfe1d8833f213a0e64563433f8f7a2bc48b68a0705d62b1a0a6c74f1f160ee41c78f8110ee2ada04bc15d1151014e3a78b7716ce2a843c0837d02ba3e2c1dc838f14163e02022c04503ea0532022c053008a025c19f8b770f7e2dc219fc045012e03840aa833f19fe) (ReplayFast.packedGroup 6 0x2a0c59285b10b6a070c2d78d7b08d211248fc8d91011e356c261807f02890f360b687c31b5e1b946c88c4b0986480c409916e82b3047c0ac8cf51b6619441dd83b50a4236cc0f38b9903ba34bc0f88a81164605b43c5920b060e3124901839f079919460ac80451b6633d408f86510f3e34bc184880907561482404cd2f19ea20ac2f88fdb072631223cfc18f1b66276c4ee838b067e396c1d38169037616642e4817506e6077c1ba83211af2029c2fe860b005603445fc86cb07021aac7f4465182b201146d9875b19ea047c5cc81dd1a5e0e2c328839f1891194627983a90a431ed46da44f39ece3f8419b8ff6879b205c42f83470ec61db44078db483bb0df4424419987220efa0acc11f02b20e2c3ad81dd15e62cdc3a883cd076a079c0f887b516721e2c90587a90ee20c8400d8021141e2ac40cc8aca879b011408f815903ba0f3459b87510eb606541c5833f037616647f687b506660e0459c8fa5157e0ea41508374879b2cdc3a8875b1ed62bcc3ad83b503ce3e34558839f1595077602281590eb6047c2d9855f02ba0774684816d22d213cc0bf8809101619c446685210bba12c41e681f124550f361e6838b067e3d942e483351b0e3d741e78245048610e46b644f393f227ec0ca838b03ce396c1d38169067e06ec0ba81df0b9202746c3802b0ca2031454a4341818a453a0eec15d0ea213cc0ae886e82b3047c2d9855f008a07743a8875b02b205748d688b1104a216448b834117fa3342279c1e71ed50d061be878119ae3e2c1a0879f07720e3c7c0828b17ad05663a88af302b213cc1d586878f6a2ce2279c1e7160a2bcc184868d07262b2a0eec11f008a2cdc684815d02da13cc0f3818f1a860c2441b83b103ba05cc343483783ce350c0c7815d037e06ec2e48d870ca22a540658c0b06f63d92328c5b30abe1942279c15d175a29846a1411f801a011408f8cfd165613cc6d3815d10de36fa279cda70aca05744f289e703ce063c3ad8dbf0ea246b4458885909e60e2c72d83a702d206ec7c5817503be0e0404e8c0101a200aa3f1c3ab110207fc0ef8173109606f237fd1eb07a5065e0cb890e861f06341be8781061d1a3687890b702e617c21c3c39502de1d840c68861100207420b4c1731cb5047e0068045023e2c84577874f02d22ab42648b0107161d6c5968387076a07c43d88b2f0f16482c3d487710642006c0108a0d155a2b240ccc0f703310e1e0068045165a1d6c1c5819503763dac7f6833307023e9455e822d047a0a847d88fd715920afc7e24169927a24ec0b487e31602079c3ad8837165905a60c781e707160e9c72d81bb0eb6077c0ba81731ed63fb404e802b066601347d2411f801a011408f868d0dfe1d3c0ae875b1ed60ed41c3816908891bfe4eb89d9172a06541c581e7074e396c0dd875b1b52077c0ba81730e9a02740158fed01a20e045fb468d8d1a2e540f386ff1a561d6c6d4874d106f0df47ef8fed0be20ec4415c17321e11a363a7868c82d305a40b68b7103ce43c2346c15d0eb63dac1dd8f8b070e11141be816d19990e1e0f38ba2823f0034708816b023e0e1c3a7815d02fe201c222885b1a721d8467f438799e21324695411f801a011408f875b0d1a1e2c1c583a9241636a43a68cf122061ea43b88321003600843de8da506060e1c292c1f1077d0e1e53e86e5188e03ec0ccc39f070d047e0b5874f088a33fc0ae816b0e9e208c2c08e1102fe201c6a488090ce214940e486b5121a20343fa85b90b62111428685d10ed2066479a88b3023e2a2c3fbc1f1067d047e32580610c3e0f0c06e83f510f2237c1e9866d007601f43888713023d1f8e577830916011f1e57a8309160d1de633680810e731f7c472468d9b561ec46d446678942141a328c4cf1ba5190e221849489f71ee46db400d83ea0032264c7610b064702222c15d106d107e27386e5094e101e2d487aa86b705b4422435782ea458a19ec4c908860fbc47340998b82026219dc7c7160d0c3e184839522261d8210cc1ff0bca152c2a68aa883ff166c2cc83ab236206de1d587a8829b170439c40ff8aee13ec2f4409989ea179a029c075086d0036022835b00a60cf41ab814d067600343ad85b908aa170c8d785e50a9602641d8838f01fe06f42d687a9036e0f3c0ff874b16c62f3c1ca922501663b3a0ffc5630a1a1da428f88a70ce224143bd81ff16c61ec45b241ff8ba205bc1ca88b321c2103c1f280491d6106de64687b1191d03fe022835b00a60cf41ab814d067600343ad809907620ee42e191af08aa02bc8e980ff16aa32341ca874b1fed03fe2b183cf01fe1d2c5b183951fdd03fe1e785e70962025c84f91e321c21c3c1ca8b5f1c322d6204cc5c30bce12c48d784550ac606fc0e28187015e474c04c8b63036e2d5204cc0af0b86179c25891af0ed217440b780ff1d2e13a40ff8099191907fe2dc85630a1a0f3c0ff874b19460fbc8cb41ff879e025c86691e30f32328a0dbc3cf0e9643343cc809681ff0e540b785d10b72158c28687692382205440b8671111e202c42f8887068e0d24031865103fe0c3c07f83cf0a3e1d2c3bb8ae3149201fc20f40ff878a16e42868c8d0e961e047fd88b507a2110c2228900801b05343ad85630a1a1da41ad85c30bce46bc0db85d102de00343a58c99191a137465191c107de03fa006c5c30432)) (q (ReplayFast.packedGroup 6 0x5b43b48571190e06041f783b1110e148470248398b9a12c464984f709e232c464386d30cd20fbc24b889d116e223c443877b0832143c3de8400906f0eac1df41818b8e05948ba40e9872205b44c4898501b203b407880e903b2075c64e802b0daa1e8c49089231016217c44f8347060e054c0aa818100ea050c2588825092e110c1f78c9309e2321a3ffc989130a171c3f181c110e602140c38b5d0276050c2e880d901de074464e8c13102e206444f88250b0e110c4438c9307de1ffc64348258962125424986d307de32c427e8c869047063c0e0479990561e62409c6d509d63272407c141049e1cba404c62f04a11f8e33991508f33452c21f45bb8f6232d221fc82b03c2077c0ba843e8a430e841c98cb71d1e31ea1e8cebd0f5907162e390f11056063c2a6817503be06f4298809d009e00aa0ddc089010a00aa070c04d181d01160dd859b0389003600683d101c214846538c6b02da32cc65a874b008a2d743d88cb70ed238443ad85bb077a0eec1da81f114861f8c63d91c1072a205c84e90c3116e202c3cc837f0ef6060c8718bc90cc6044408f8f110426303a3f1ca4316ba1d2c88187bd19621b9464e80fd182603743cfc39f1ead16ee00680e107a2329c6598cb50e961d6c635804516ba14840b685bb0f3e3fb42e887b1196e1da42868e110f7a32c418183bf07521e643c98c7b200a47040c6837f102a205c5e488b5116e202c44386bf0ef6060c2078c930cc6321c22187c719391e7e1d8838b1fee0e5463d404581c200341e88045196632d43d88cb7110205d42ac81e70756063c0ef8989130a1ef40ff879f0f5a32c40de86e507c7027407d43d181c20f8c65f83d10f6a33021e8c0e107c60f4452381f10fc603841f183d1148e26344c88cab18de14842b580450f3e2d8490888c91a92470463f83a907160f323ffc4f1223d1f8e07083e307a2291c65f83f10fb71f0465c43f189620c044c6899107e2322c25d84c71942325c27dc6e508921cbc25386750cf615548ff43f189620c044c68991011a051433f87c70e621cbc650868f0c721b8425a8ebd123a325c3d4847d076a050a1e8c5d707c603841e884d709a6133c2618cb91916325c90b8ca087a303841f18cbf0f82148407083e3195631bc0b6856b24222334405817f02ae232c44a88c90626352408185b30ffe3a3403e807700ea26344c8875b19720c0c33f87c719420f4436786e1182e480c06f8b61092a220475d8443068a24741ed8c9687a332e44c5898f0e5e1ca427786a1192e110c22f84630a3a0f44058811121560e14852864723950f8e29080e10f7e32b463885b302da0f8c52483f117c632321f8c7bf01c214843dc8cc3195a1f0c65d8c7102da0f8c52483030ed216cc2868993132e15ac2e584030cfe1a343ff921100ea01dc03e88c9119623346a483131166225445b880b07da05fc0ab87c719460fc43ed84ef1932110c3f187290d42117c231851d07a202c427d877a8fc71b3c24a80df18311f6e21e854d183222049018b628f8f138c372872e8d1b12c4261872f0dca328a1f1c0e10f7e26544cc87b9198601140f883e30f3e2d8a1f1c0e10a421efc3e18cbb18e21da40b6830303e21a341f191c1032a3202346ccad0b6614342b585cb102e352440588871192060c8b78075081a12c464681430cfe033434643e383e2011407085210f7e1ee46618cad0b661f0c65d8c710ad61d6c8b28c990f8e0f341c58c8110ea0e547fb87770a3a3fcc7f7867b0cfe0f8a3e3c5d707620ea40df8c811832165c43f84c7096a323444c8ca28f3f063c43987e28d1b051427e917c8ca30e2c1df45ed8f16203a291c8c110511486070800d15c22b743df8ae289f7484c33644f383d60e9c1df44698cfe1cba1cbc19b03bd0d162a6855708750cee1fa87db010105661ff80ef0951047e0b6880b10be060c1a4807522ed038600681591c2203843a7811f06760574022875b068a16cc7b5882303e21efc0b68a52868b16cc2918671119622c435a8f6b02f648441de81171f010cee234811f02b20cec0f387bf15ea2c1c2648ab2867711a41cb811f01c205643a7875b0f861ee43df8b3316762bd458387c706060efc279868d216e0cec559831f10ba06343a18867068913ce1c98acc88d30e5c070800d02b2384408f8045032a0e2c1e6846909e60efc19f81bb05f616642e4912506ea028413580d70c16004c19044f383ce48444648d490f7e2bd45088ab302de480c5664469872e0e2c1e68159023e11a426787bf142111a61cb838b079a056408f84690f7e284426b84c309a62ccc58e8b0f0f7217542248899167511a63df8b14879b0c04292439781c2056408f8045072e0f341d484098f721efc59d43cd8f721efc57a8b07167613241d58ab2872f0ed43a7815d0eb63daa0a2c08d0bd903860068159023e03840a242a586520d1a070c2a507520eac070840909921efc69842a58f721efc6db414582b2047c3df8cf7028a056408f804509f60f341c7838b17f634c42648b9b031e20ac75d81ff0be21e240de82a5072d0f36022811f02b2051427d8cf70eb613cc1e68b9b073e312a1e6c18f03fe06fa0a2c159023e01141dd87bf03ce07c427d87bf19ee2e6c2648d31032a2a0c59289df13c2175c3c5920b22061ea41ba869b0a96153c2aa87711d7a0c8400d8013079a) (ReplayFast.packedGroup 6 0xe446a4885b109a480c1a48b5d0596022a03ec0df0aea0e443f380e91926110c03e892510c20d2416580c7114620749018b5d01170eac1d38cb701de1e8a03ec0df10021f5c901849516ba1b541d58cb680ef01841c8805d14862b74635816d19661da403b834910c22004901808b16b901de03083b3076a0ec47e4800d00c6321c2ba805d15ba31ac0b68cb30ed215c403b8903100e060c03a807d0cc6139203eca4300fa3f540458b5d01b63c8407e83f7094210f2045c3ab0b7632da03ecfd10d9e1bf416b80ed19623ecc90a872901fa0e9c88d407780c20ecc1d883b51f92018c643839100ba290c56e8c6b02da32cc3b48d4910b62134901834716ba0eac1d38cb711fa31ec077867f069e1e8c7d986cf01da446c394406380c20ecc1da839100ba290c56e8c6b02da32cc3b4857100fe4604403880d1a92216c42687f524060d245ae83ab074e32dc07785cf0f460b2c1718df91ce20474459824f08163f42030c05d14862b74635816d19661da42b8806100ee38147038063190e01fc8c08e77100e092411b824f11663f2c7d68ff307de0b2c164840b193a3fd479284a11fe1018e03b806100ba290c56e8c6b02da32cc3b48571131226140068063105601f42e390f1031e0714904817502aa00ac0bf809d014e201c0e08fb910b60ee41a482bf1f9501f621f8f2503c20f7c04583451cee092c0858fca80c7100c7038e05148605b44c3851b16ba036c9018f25102e03f4405885f110e12340bf818306920d1c031814700fa087c1fa914680ef018402e8a4315ba31ac0b68cb30ed215c44c38983001a146c1dd81e716ba036c9018815102e202c42f817f03060d1c0aa814700fe01f403b8307190e05842ba87e70ffa324c1c280b10316111c3e9825304b60dbc63d415390c6228a08fc4510055031e24b849507de110c06340e9897212fc063cc93190e026e2ba87e680c331ac1cf8b5d03ce31ac1cf852116b901766358989130a031c04d805d073e2d740f5879880bb026c02e80c706022b74635816d19661da42b8898713122614006851b03e21e647e58e051c0e2d7407483491f5a21841168239046e20044428f991fe639dc0e7806100661884108864b081e03943f2882881d30b2c1648ff51e4a073c093812b094220647678e77193a227c01788390886209204dc0c706022b74635816d19661da42b8800d07220ec41da809b16ba03a465b83a918f647040c68815102e219c42f834901de054c08f8cb482a73f2415f8358823f0dfc5e480cb0ffd03be63d8781196903a65ae839118d61e841d780e90efe32d2074c57102d2486a04dc3b507220174063830115ba31ac65987690ae226244c283ab074e32dc63d8785013603a48b9813a81db086c36782cb109103a665b87690ae2090c127811f124223f440987a28137049c074405d818e0c0456e8c6b196600340f88153072201745ae83ab074e32dc63d8785013603b40eb409b996e1da42b881410486093c08f892111fa1e8c367880e80bb054c1d881f100ba031c1808cb315ba26244c2800d0136050404287e281370e44635816d0ed215c44c3898301b2073c40a881710322074405885f124e05fc0c18349068e00c403a821d05960afc0a38143015e075c077833b06960ea465b87a30b1e162c3c1809b109e0c6219dcc9d015e261c4c1851b18f606340b080cd0ffa324c1c284430fa5075e1d88989130a1f8a0a9c1f1018e31ac4c489850f322d741cf805d15ba31ac0b68cb30ed215c40a9817f100e352442d81cf05920d220a9cadd18d632cc2b88769060201740f88153001a05a60aa85c70fed054e0b68c7b2382205c405885f03060d2403a82cb057e05040a18ff51f72027437740c98aea10f202ec30115ba32cc635805d03e2050c2028fce80bb031c6358989130a01741c8839f07262d7463d81eb02d2396c879843e80bb031c180810315ba31ac0b68cb30ed215c44c3800d01920ec41da8dfd1bf23f3c20281411ce202742068c870aea054c1f6805d087a10dc11c82450cfe0f647d48f931962324c10f8033096e0cea0a9c0d902da26244c288871112205c35a8863039e05fc1a38b5d02aa0c1c07681d903ae054c015440d9f9237e46fe8417081a221448584e58ef61e5c65a44059bf237f40b687690ae201d4127808d23023f446438807081622ca064c1f11f95031e0f88089005a00441808add18d605b465987690ae2003428d884501920134063804f19262f24272814101b2180c1768cb1028a321c42584b3193a03c42028b5d1c1639e4704839f081a298a202c16d0ed215c420984052302373c6e68bc690973e7414582731ffa48b47de46039ce23f3c7c98fcd082618b41ea91eb042113960638bc90192324c027804d01120044007812709ca180c27e8cb10d4e0bb474346039792321c280884b04a208a432d88510c0609ac42b88551ce210547e648579cba1054793485585860b447e148519e563f441689002909708e4390871d1092212c78f828b1e59212e16882c91f5d21267908fa905c63f52272cbc9192632cc27284eb190e32c433486a705da3f4c7e8862f0d8e180c34048458022003c09d8143108a04042758cb10f7a32d2422c13b01b2050c016816d0ed215c428d80f1193a20e42218825113a202c0bf8155108a15d427e83df0a6207fc47e48458b9a))) (q (q (ReplayFast.packedGroup 6 0x114414a858686d30da42d749178c960ada1cec39d23a1244e8488f4b058641ca487c90f096a131c4de490f938a12ec4dd490d89d62422485cf170eee3c4a484c3cb0792483a481c9030f82185c2c789fa89cb171c29841cb89ca072a482c1950b5d240e30b89e70b1f1f0c3de89ee86ab16fc298435386aa163c1a94901814e2fba44ec901113a38bc1438e12913b09d444e49019c72385c13d8e2c91ff003c00c80d6912f225c47f8287052a38f247fce17051e3892408c04f0c7220422bdc5d50ba615ea47ec00f0022040247ac97912f6185a473c2dd1ca9237606f8b9091b736e46e288b98f6a371a458c0a124591f4e02f87d283f707ec74448a9840a09b4306802a913b09cc70e48979c9a38e41458e1c910b22146f948898142099a442cdff04e637da43bc8771bbe378c1438dda90ef21dc70b828d1c3921de14482931c7121d60c6914490e31f7c413409584ee0252437cd3b1a8521b650187b913dd21ae5ba8a9490cb1ee462e48638d0a1ac2172c8631bce0b9471a486385b60b646f6485980b6213a113c05b044d20362ea85d9013a203242bc68b04c12036090880c8e031c0442ac6470cd9214602f82e3109f193c112484d8baa17645a48c2901ba28ca425c09d01f121263dc8dba908b1a6c32d86f0907317542eb869b0ca61bc241ac0a70ddd20962af921090470894409c66d101f2304419480d80ca03e2400c5d50bb2029c03681008fff00cc87347dba2521ac204ac0950fb51f9e01c90e68fcb10a489c47db8d160b1417a914904c11f5e02f864d0fa70b2417a915704491e6606580448f070fbc25d84928e871b4c26084948dc71a3c36146c78dc60ff425346b58b8a112426f86bb07c2120204bc561012d1a3677a901f052e425a325c26904de028415e442d809218cc21683e68c071a5431d82a30d8d149618285248b9740a41498efc8b7716ec83b903904e642522ddc5bb04ea0a1c80b45bba04a09ec831458b8b1640e478482892129162e2c58ef9050e3b7a2c5c293051a40922c4c6e50a061cc2228c58908a23bac13f8eda88a30a1422845899e1640ec13e90788b0f161c14082932031161e777827b1dc115ee23c85068a43007400f8ebc89f714ec46944e58abe47ca248cec904f63b1a228c2972021111e5e6830917bd10fe80d904104f240a221bc69b04d10fd61848d3c87e332cc69b830919f90d3e1a783f1211609cc81743f184f209fc80e434fa0da416c145900e869b0d3476c82731de50d3613e82772039096e774905b0512403a10fc65b2399051621a824f086d01760f38822805b0514074805d005a2d843df8b62805b03a402e821f005a26443df8998843f03a402e898d0f7e2652016c1e701d201741f8843f005a096c1a68303043d0d365238c17069a2f341758fcb07260e8463f8e8f19810d361c783be805b03a402e825b02060c040f5834f002200b460b844718fe0fd41c9827104263f2c65f8f99069a44843e0884305f1111e0f58e8f03ad0fd65e68c1718fe099c1c983f4887f0fc4074805d0756075a207c495081b15f42ee43f181d201743df83f1075620d21f8c0e900ba1efc3e18cbb01d201743df83f1106910160f383be87eb09547dc43f1801a0fc420286370c720fd2202c40508171eac3d6877312390fc618183f1080a1ca43d586751239101636e86e11d7a24740db43f18606003433d87290dca0fc431f864107eb171c440854d119d0fc6074805d0f7e00341f881b7233a16b40f383cd110207140ef83bf02ea03ec1c781b3014e24621f8c5591101096e12d8c6e87bf19fc90a43cd831e4564439879907621f8a1a7c991131a1e6219dc587110d094e472866c8317140c39884a10e510626028853482d3014402a8530828b03a402e81690f7e05120c1c5c7119d05160b4833b0ed203a402e85690b96003457187b919861f0c65d83030306062464685750cfe1f1c651818b07b213bc3f38145086a10e40aa8a4907da01d434691b48317326412984b50bb906260c48c9904a623fa0c4c995133205bc2e5818922de16042bd857d0316328c1f78887102e22748e09145092232041a2c3910d9e440a0c5c4df09f506264ca8999096212ec27d8ca28307264c0b787690a3623244668d49101603b40c18189073e30620c4c031228a073c2c4818b031201644438161078a23d219dc16901d2017412dc7bf18e1094e2db85b5193108762e3833e83af33043da8cbe82d303a402e8ae103ae05a410e91451a92232465f85b70f6a1f048b78cc107e232e210ec21d18dd087e3ed8cbe843b0e7c60b41d782d203a402e8ae10ad631bc006858f031a31fc1c585c7079a1fdc1c883a902aa305c90d8cc082d303a402e8ae1038e0d6c637800d148e08740eb81690aea15ac40b8d49101623240bf916f02aa16d43f38c9683af071c0eb421d8962133c26b84d30986325c65c8c8b194219fc2ba88da81d307d407441d7948e2d845708c8b1d1a15bc0c188071a9205a69018c1681df206444f88170ba203741f788870b0e124a076c57102fd03a646b800c818f06540e040b18c6e1d62045c31f0e8a1d0c3d4407d8ee201de190920a80c71d6431e853080c316642cd837480bb304c56e8c6b02da32cc3b48571001a0174521806100c6321c2ba807705de32c433f808b100e05fc0c1815500ea01f490a8c9c8117) (ReplayFast.packedGroup 6 0x19fc1c887ad0e522da44c944818b6a063424085b5126624d45088b1d098e12d4535844f14f52c7643f8a3c8903133c2ee88c91a9247045ae81c901b63082227c6e5089e22641db840681df07c43dc87bf0ad2176c0778a99167634ec6c5816b031a120458e8b491b46112426f8b0b1ae201fc89f881710ea0e646304b0b8b922c2a5a4c16b0f721efc2b480dd039220646a48b9d113e2324367916f0afa0c0c3c184699ae213bc2344b1d8b9212c426184d31b4635c42248b0b87b2026c0d4848289031ee43df8b3b03e22a646db85b309022bd643f8c6089031ee43df84b10986134c6d18d7108920fdc88384a701b21b3c63084810732206441e83030cfe1cc435f8a2905cf0bac12a82e6890306340e681c9073205ac56640ef801a1efc0778d2104bb338c2648c9881df07c43df81c7072a03bc5cc8cec81df1efc0f881c7072a09745ae8569172e0374240854b0aaa1d8c3b88b0b15ea336466980ef23e92bd606e8af5160e345c03f83ef231a1442585c4ef16912bd62648ae314c2055433c44818f7e07c45ae81c7072a09745cb80dd0ad212045858cd915ea334c03f818d16c12c2e06e84810f7e15a458e8b071a2e01fc58544818b8e0f6404d84ef0a5e06a424184810882466a58ec0dd0ad2470440c8d49113e232420786cf076a1eb212ecbc704b90e565ca8555173509762b48a7b1a522c74269818d1aae026c676839502aa09725cdcb9b23ad2f1e2618b97972e294a5cec8191a92227c464840e83970e640e54b9b89be16a437284ab172a24243d6806f076e03dc397802313d92e6665184c91a512e5e52484c914b92e5622484df241d2e1606d91fc96ff13ac9074b7b8b5606f23a3c74711192de60578b6a96eb264c3d44b7184fe3eda5b7c2971fa5230e461883296db14c47338532806f00dc1b94b6b8276050c06c84b10925106e1f784b308352da631c8637119d2d9e31c86c4930f06541c5898696cb16ac0e04b6182d643f40e4453f8a7e07425afc06500552d760b5816f15e92d6e019821096b3310c06e8a3c87c30f8429a4b5380da03da2efc5df0dca139c2cb8599094e15543d348eb896623aa1c6c38d16a52d5e73d88cc96ab17245a9c0d5038112062d4859923ba0f842404b518d7e035424344818c6e12025a4c52f07b21d6431884348ac70f3c2b185b90a3d2c9659285ae968f0a8454e4799871a1e6259fc4e711ed2c963c58a0f06ea2c8e34f84529643442c2d74b198996110c8f24b178a9e1e9a506c5c303e62822293c5730a4d1d3e3a78a0d1975082e1e4820a961f44ec0e145e18c7218bc21a40ed82aa03b22efc6e509ce38642ef85e0961b174422180dd097228140e4853d116a2052585c3ef23552c267308370960718bc34047d183f6016c3e84af38b322bca57fc16515a52bf60b5825d22e20ca46ea46d388420f5225bc4b701ca1b4a0c9c6ef158a064c2d74afb8c02184c3ac4af98286128409d4af38b5a070a576c5f923bd2bae2ff86110eb11d3e506874f1b5d2ba611483fd0cb612ba573c5f91a99248e308860d0796248a570c5ff0c0e1a0248cc607079218341e58918945b17e45164adf801e035a56ec09d15b7019407b4ad98d2a09ba56bc7190f4d01460288aa095ab027407b4ad38b8e14d488e8aa723b52b462e38535223a011455391b6959315cc2938e6706a92b1e0d285ae958b02b41374ac38d2a09b251fc201040a0ad247cc3a9147e1792213c42711f10dde874837695731cf43c84ab78bf6182c3ac4ab1954a02c2030c061067d2abe14d8a9c95570aac3644aa98e7e286a553c6370c7214d2552c5fd0c161b0a550c63b22792a7e1c583a90a492a7605080d6953703ac8e74a7581b204ea531c5c7141744745054a5f9a921fe2227c6e5089d1f1e2e385ae8cf3171c031c0631d710f16320867c84a70f14129444f91321f1c2d4844f0cf2462252ac3a9220529460f8838f0f31291e1cc88748b131624394414b831e43c40ef809d0295291621d91bf087128fe2a5919c943718fc3ac4a1983e2282250bc7f9073e3752507c5d70f1639841ba4a0d8e961d346544a0ba27214d21acc25506b128260ca80cb071a0702369c6d30c85281e007801101ed281622180dd03924664249416582c6059401549ed8cea19ec48e49e9837e34cc0e049e5a04e26f483249df832603040e044d184da17ec89e443f887e1344145827321091346854827f20cd133626884cd096e29d24edc50d0b7222d24ebc7710641178e27485e30a92153425485ab03b515fe2dc857e829705d40a5802a888b1d4422249c5814e099a40dc565103502a62cb80a8937b09cc8bd47f982de480a288c571230105262888148878b0f143fc49bb8b92463a4cbc565235922662eb8898841f07e4107498d8abe16cc8e148738b8626321aac57306a908660f78218895b0794439411f895a12ac1ff811e93271dcc3b8891d111a1eaa2f7c5130bdd264628985c7131f16bc054c0a9230926360f991169127110c2de8892931701fc6024925878e18442ff85c71249261e2e4916a9303261c4c0874b1331261e3a7874d13c1261630685ff12361b144c1c3c70796172406684f70905246e2e4891a92830e2c0ca83a923ed24fe2b985bf119d24ee1e786ab1e2924963ac88ce92471e442d7491b878e0f2c066848892331ba425742098412)) (q (ReplayFast.packedGroup 6 0x5f420780ef1a8616dc08c83db1a4e047426191c887b726d44d9844f073b1f0469e411d936a26cc2b5816b0bae040c2e485db1a4e037426181c9039e17740c383911192234c189853b234616341f686cf0f561eb42d285a90f0e1e242a585590ee61dd41ed91f90cee13bc21d8d3d0a1201d45ef82f1023904660b5817d038e040c20785c901de345436084d3118e29e446488cd11a6349c6a4880b0a761e3c0aa83951a7a0e7408c811d071e0bc45ef439d81b630b20e5d1bd0f5905f607788b903962a4c2b5839d039625243c184ef073a072c4a4818d0b9203bc2e88dcb1b6a15043c0850d104a205440c8d49116a20f446484411036130c4889107081a0364367817d18bd20962348c5e8f0715ac3c188151a9219c4464881b09a635c46ae8997191d206e41285dd0b6e36da3c1c16b08d230dc626878300fe206c60d439d839603bc59c81cb129203bc2b5887f02d613bc4c589fd073a43ec029487f81de372c6b785b709a621fc62f49bb8e5e11c439441cb8f6a25243c2818d0b9203bc2e888b9167627e40b5856b2376205440b88191a92202c41e88c9149635b427780531b6615042868825116a130c2208911220e103462e80d90d9e05f60e58b511451014e1ec9209013615d44dd815502c6082c029817c9497205c405856b02d63aca509c4d301ba0b9a4a4c40f01de35143da840f01de350a4a3c73f0ebd0e761ce8da123762c6a3c7cb050d8205ac2b5817c873b03740c6839d039205ac59c46c19a2a01fc58245b381ba036c62042e787de0b9a2c0c6bf0911073626181cc881f16cc2c0840f01de2cda2c0c58101de22e22c0c0ef0b92065420781f116421b02207c5b314961ed42db87c1032a17242078b35164e07c42af8a1315ee251c4a48ae51622160458f84c30f1e1772572c8c70f1f23246a487f9159d103e52587b5081e03bc6da815d0f1d292e2d98a4b0f6a2a4e0778b3894f3130c06e8567118e0fbc46482e706262342525c5b303e215ac0b587b50b6e1f040778a4b02aa29e4549817f1016233458c916f1316130c6ce4a7981de06542e4856b163a1b02525c09b0f6a16dc3608be31add29261488eda933b18dc3af43e19fb20f8489e499b87960f1c24449959b32135c53c440f83e2103c2d9c5ed0ee216ca35aca8f0f822a522d9c38b0752482c0ca85c90b6643a40e1440f881e2b943da8ae2881f103c35a8cc30f8232f235ac7bb0f6a32ea207c56b032a17242078c1b1496330c2db86b5119235243fc8c728d6b266c4ce85dd118e130c64785811949103e2b5816b0f6a292460c89951332036c1d288191a92227c464840f19461ad42c08cad241a323259dcb390f6a2cda590c56b02d631746e589fb13f2036c1d288191a92227c464840f12221ad42c08541118e35b2207c6d50986103a58ec7b513fa16dc3da89ff1a16317c3fc8d491192177446384c31ade16044884b198b6e1ed44638d6a95272a4c3e087bb15312a4e54887b5152522e658c87c111712c666e287bb1b9524466d087b51b3d1b0654b87b5152916ce1d4838b0b92035436045418b6e16cc6d941cd8626352406e81cf039a15044884b0f809a2d1a3d7c56921dd1b063c581950bae0dd458487d50a9e1eba231c6ab08c514262e480d50d82121c24483db0a112aee28a8aba9617437483e827921352bd62d9851e8d8f112426f8486886b19fc21a46b58a26175422484df0d8e1ad253dc5d5225d285e0728a7a9317112426d8b0a90eb11e423784a68f0746ec2348c608dbf036c4c545838b92035436082bd0c821222234c18d1709103622484db23b10b9e40c8d49113e2324206849283970e6417340ef83e21ee43e187bf01de2a446e48b3302d6072c69f838b0bda0ea43b1920b1a0a0c1c50b8c58839703bc3e187bf166607c454885690b06352446481cb1b0a0d162da91c483971efc3e180ef166607c4548818d068a366c2c18817101605ac2b4846903963acc6b4458390ea0e6462c41cb8892063426d8b0b1b5e072c62c44698f7e1f0c07781f115222ccc0c683451b36112425884d31ad22c2c006434582d61f0c3df8569098603740e4881710323524405889f119220942ee8daf0afa16d43c18d851ad2026c0aa90ee81df07c43dc87bf0ad203bc0ca834515320e2c59d84691b461b7c6c585b5099e1774466880b0b0601d403f8d7107be28462ba800c8dbf17543df87b9140628040ca85c90892137c36385811ae2134c03f8583101623344128db70a261ad635a8b208b071444686458189be112436385d507ee1b7c24086bb07b64402240c61722163a0a234c16b0f7e1ee42b484c308d2362c2da84430bba232446588cd1a920c4c44a880b06062c642c68d710d9e19fc006872921de171c3508155161d11a6261816b0f7e1ee42b48b490b0217744648d4906260c0c2c691a10d9e11a21a2c0ef03e21efc2b4838b0bda0ea452a8b5d24161d8c36786e5060e12041a28ced142e310a1a2c4c301ba0d145ce88c9039216042ee448196ba294c51e8a7b073e03941a38583039d0d1606e8d490626073c1a2858c81df07c43dc87bf0bb603bc2da800d0b8e120454c8b3b1a76133c57a44818b6a15a42408a5d160e26e44db84cf02d6177446488cd06063524189880b142234a42278d1700fe14446694a11936e26e458c80dd0b1a345c0e786cf0aea) (ReplayFast.packedGroup 6 0x10043548a728beb147401f85f494e7013433e8fd90bfa19047eb8fcd0a3a00fc2fa8fc714af0d8c19245f5828e1cdc19885f4880306cc7b0804d14e619f47ec85fd0c823f5c1928fcd1f8e147401f873706621002191c1b304e21aac5398f61009a19f47ec832314ad29ce0d98f61009a0d8c33e8fd914af3f1c3208fd714c63f34198851d192129365268291050a3eca526cfc104ee3f4a525cecb1da209e47644a418c5a0f54453d1eb041d101e2e381bc879b101c1e6418980aa0622230c3ef08862de42304407914e0c4c47541cb880e072a34cc6d50f4511a623484cf2391114e34c8452946b0f3c513c6ab1ff120968a68358888b341450e8b7315e205ac4128cf315e211146364825944620946814a2383ea235a50eca1d19f634143df8d02943b340c10c8d070f6234124dec54d0bc926862e489a087370e6c36a87850f451bb625086ec871b17241c648ad8b922d9424445618c3e1582448c19b0f160eb41ba40078c9e1a2c16b80068ea341dc82882d51e9d1d3e112880f0cd51a767d98fc904f63e4a24cca970f6a2a2219dc819113e205c2e883ef01ca0cec24c4669a24e1a54399826c871b06541c6462b9d96041473840a5814a063c07c45638ac63e4a2b7c2852019158e7d9827d1d9515063158b5a8a731d3c6e28cb90ea236b2273c6970936114a26ecbbd03ea2ad427384ed0b822ed42b78539177e02642f38a230962137403f8bc1177219a41f791311116352418991a30d3a2cf229cc14d09cf2f0446b8bbb176e14e48aa8bb5079e2ad42b28541178a2f0c3a58563114e22b41898891143a166427385e90a961e9c36786e511d62ee2273c4e71379287646b8bbb176e14e48aa8bb5079e2ad42b285e71c3226f627f8bb9144601fc20d4539978614e45e04579937a15e486786f521a126f686990d90e12436a3cfc79f245226f482e479fa03e40ec13c90108d1b1ec462945378f7a314a20fc2cb0db5052e025814a82e7290454081730a6e2a141d48a830e9a1d6c2f68555149a1ef43df8a7f14fa107c10c8a3514e603f450e80e50f3d05ce52b8173143a293452081dd150505ce0b98a850a6f2a043d88a8282e7295c5208a4d031e079c1848881075605cc34685f103fe27a41c78a27138a14dc51a43598f020dfc1ac45e58b8607a42f24a4982da05fa46ac0e104a112ee2b383ef09762d5c2ee45bf8b7e235456448bd878622f2369c2f3108620bc4284533954e14d4299847d0aea46da26cc45908260f4a19bc6f9091e1362199c8270a3a1b4a193c3370666292419a83271f090cde5258337207e0cc4815433786520cdc8184a4b9ee23dcc1958f7694930ccc7c1832f1f150cce19c8333065a42ca514cba117461ec45d24a13965e2cb43d88b2a8813102459d45878b0e1ee43df8a988b0f2a343d88a8a88a311442c3829905063b52431c6fb10c527f637c886293a3274401e80411f0d27467b9803f206921c63158339007a084241dc03510e20202130c8331076001e112800704c1073e072816f039d26ce2b78eb2934f16d4267916e93430e3c06a805c89d301941f141ed89d207b24cbc025002e035a4cac023002a035a31ec63d236d263e00d802101f51f8e3df87e293172ebc3da8bac93131efc4d34987935e26844f389ef13120c3c4a949498f7e25ea438c871041d24463de8d3491a72e7c3de8ba2918f2eb45d087c1174d21fe4128cfe907b029c13748258f7e1ef467d481b9a0633f43e08d088fc71f0c5d447ad96961efc5a744fb89f6046a3c7c3ad0336467488185591202078a3c1c025004600640f881c88eeb1efc3d887bd1b791dce3dc87bf1985052e0d4814a8e87186c32684170e1219b236fc61f03f60f4c43d882c82bb18b4410887b02ba084233bcf9704e63eda2f1c6770bc51b064c792048d3b08642a08bc489571a7413643ff8bb2063c55d40b5894e12ac1ff80f68127024c05a469f80be0b24112468d831e077a33bc6770d1a0a1c1448f0a8d1b19dc77d82930d1919de14a829705163bd22f1c5e30cee3b5c14c868c8cef0a3c52445e3a04e3b84146903a8b673e947ae851d1f35163634e82688aaf144c28b875e87db133c8e487f883db03c41f681ed0b2e166c254855703b515fe2e181f50bc915f63c587a682bb05741ea4561882a0f4a2afc3670ddd15063d88bc28a771a7c13545398f7a2efa24bc819173a227c29c84968a131f04598444f803a008c07b4441920627ca1f6c1ed0bc502a62d580a887d3157c57a43db83e2261a1e6c5610afd0e5634f8ac4853f0d9c14f83e904dd07260c087e282fb07941e6411d8f622eca08ccb670905014e2b5816b02fa071c08180ef0232063408e80531316441c1ca854101b2072440a8d490ce223242ee84d71b8a36b44cb8cb880a7046408180ef07b6014c1f684c313290fb66a488c91032227c8b7857d0b6e37146cf80dd0e863172029c0ef02320f6c6a488c9102e202c40a8671023a15ac0b584ef07da17742618d9f13a2014c6c7899719410fb62b585b70a8227e402943db82d60f6a08ec11902fa071c08180ef07da0e5408e8441103235243fa88c922de16dc6b68dc50dbe3172220c46918ae10363e08c5c87db05ac1ed8d4911920fb46aa8d9f0b6e231a1f6cd49119215ac2618a1322de16dc6b643db831a16cc0e4411d89ae134c6b341198ad6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c37281310a9615544c98bf5073e19ec07281cf092e0cec258825717d90c465ec802d047e097c0458be106123aec0f387891f8e09a47ed813105823ed212fc78b0621094e8f68a2b047e1efc4b28967180e0c0c55f8bd704a6440c2f6878b0d9e1b94098854b0aaa1d8c4c98bf30cf6097c5a183119d2a066c3c783bb06e9097e0b6856b073e03940e78497067612c45f582578bc21cc2129c7bf17ae00b4515823f17be022c0b8844703ce04c41c98fda847f00b40fe8a2b07520eac0b8c17117ae2f7c5a181dd181505c60b88bd516822f741878c0282e31efc5f0817117b1089e2da85dc84432bf488c41fd801a0ed446b417189922d12098cbc309ba1efc5e0411b8c5e1c5c362409f816a03f202ac473084d00fe31991b6806300fc018828504f20a0c11086a104e20c8c02a88a10cfa190488440558236186c7c98ec71f36013c09880551f3a11cc06b81b90366028c04e8f1f03fa08cc7c7864d05aa07ec41988c1013e100c0b8409f87ca399c2938b6d0a16140c2a4871f095d015602a87090262013c6f98df10c361a2420b82271e3e027406b81b9034e115404f82331f1e08fc3a18fa311be238434b8217118a07ec35682d31f321e541af87a515723e9211fc6470cda237c10b82d703f504c630d8131024a04dc7ce87091cda3c7c113c41704a60526326866d101e354a08dc1490235027e027825f013d052611e8fcd078a3b2a01fc031050a09e41108271007e046c11e8ecb062e3f4208dcf9304963e7a01fc03104f2088401f841503f901561248e6c807f0ccc01882850442015401a803f044e046c13c823f0291046e13c811b1ce101560188279044201543268311047a088402a864d04a5015601882790442015412b83119f2608b47d44257847a088402a825384663e3a113cec703663d720b8c7070cd9015602a8171006209e411081fd8292092408dc2431f2501563128031050a1a2413c81fd044209c412b82d505ae0b4c08d81490e0e19b4470887b07a6115422c822700aa3b2c0998fce844f08fc7638f1f008604c48d941499cda08f4738411b8c4a0f0c02d833911be238447282170bee0e1443d87df044e143c26c856107aa020c040816d06221dac35384570aca055c08d87f10fea0c4c0a484950b0a094c2a1433980b618941e1866f0cda1d0c3538561117a21e44418765042e0e143f08227010602040b6831102360d1c42f87f2866700c413c828304421a84191c211047a3f220b8c64d082a00d431286df03f61a9c409403184423e440188fb7051e08f47d9403186463eec1108f910d42090c11e8e6f149a00c40b88a4a864708847c8831984e223c20a8c5c5031100c613882211f221a845268a4b009a3ecc7ec8fc50c4600c421088e502a10c5e31a867c82a308b41228fa71f7e193420a870b0cd900c6018827104423e443508a4d149601347ec8fc50c46054420a86591f7d098e326805f10450966214808e844721f4356422184fe0a2c7d986a1077206f2108cf911f420a0c7cb41bd837a0a545b841bd9f8209ec7f441738c9a1d3a0b8c1b31ebd012602491e682c305847c882931f6d0586140827d1f2d051e55b86ca812318ec23d8a6280f301e476482731d8d01e614482771f21015603c825904e23ecc765827d1f2602440a380551541051e138827d1f2618ec23d8f610d962adc7eb8fcd0a3a171c0b980b31af632443a68d7881233b2c13e8f9304e218ec23d81bd0d921b2c305868f1faa1d64765827d1f2609c45508fd71d9609f47c982710c7611ec53186f3032a3d840078055008e3f34738851d02e602cc31581130fb2346c7908fcf10f209540528721117e123487b8fd080f309641388147110a058404881710372069c03c88d882e31a7413a867680f302440dc8078812337ec1398df080f306cc048863900f23e6c1398fcc81233d841398f5c80f318dc317861904e200fc03c8fd71f263f4419c80911ce2150420a83328123010c06b801910e200fc413842102a2100c047407984e21b2431b862f0c3217f41398f9f1f4a0244736804301ae027c03c80210662295c7ca4091807e1bcc20a8151084223942f5407984e206cc55386390c6e09cc2d9817305d63e943178f9f0d921bcc30c85fd0bf6035c04f8091013a3c7c0878f9d0e323e8c3bb868b0c8e01e43358f9511be0d8c45f872b0f2105860a3888504e209646fa8fb31f220a1c7db81b30372069c7af803d22a61b2c30c862f0c6e18e47df8fc51f760ce41088827084205442018415230e39ba0a3c0e104b101e639b8629078607f401f81470a3a05840b987fd100a0bac89a875d070a17dc441822304c60c5c0b882210ede0fcc3ec81510ea60d442b680790996199420e888b10b60d2212cc271149a292c19184011c1e38347e081fd04ea09cc7f48fa1036606e40268f69013e035c7ec8021013a401453185f51e5a471c7ee8ff9028e1cdc19883c30c52147401f817302c2042c3fe88051cfa1d744418223048e0c640a887532002096433285f6880309c4147828b04f23e446fb8fb71bea01340d981b901ae3d7c04f80211fb2298c7e286230bea3ed420083310d5619f464886410a3a3eea2fac3630e8a0c92200cf5f14c63f142fa91c71f750c8e1388a4d14963ecc7e98dff1bf609fc1418f931f9201340d981b901ae3d8404f80210646) (ReplayFast.packedGroup 6 0x2be1d38553072e25dc06c81cd0d9e1b5447989fe80f70b744f389c900f627742e380e31412259c0ca84b50b6a250c2b58443044e232c44a838b038202bc23189fa81c70fbc4e482dd13ce12d44a1856b03ca089c4ab88c902d6352418988d101ca25da03dc3ef13920b744f384b50b6a250c2b58443125217341e0850d079e0c440f2898d044e12ec4ab815b02ae232446588cd00f605e46a48313112a19c4447888711a223ac22f83e908321cd432480e30d0a188c3e7431193f60b744f389c906220f343da86cf14aa27fa188c9c9079e0f1c30685ff02aa1e644b386cb144d0b764e483c70c1a17fc50681f310e627ec20d89670d96270451a89dc81bb01fc4da80dd03ea106c10cc38b032a170c01489e881bb24c41e280dd01be25da06ec025003e03ec06e41cd93f616dc8b788c90626086206ec0dd12ae24c44a189e7078a130c03f89b513f616dc8b788c90626073436782198c8627242e483dd0f1608620e6c1e7072e3cbc4bb83ad0daa27fa06ec3c500fe26d44f38931128603744ff87b513f503760ca84c30bae1e2c55d85b122de23240e689a5073e25da03fc2dd00fe279c06e895713f610d410cc7b513fd037616e894301ba0b744fd807f13ce16dc1e2856b134a47046a488c90bba089c26189c9130624c206ec2dd00fe183430886150c0e17fc220407f83ea0b741e28017004a007c4a183ed066613b44e083110432255c04c8931011e03e403f80dd1cb90c461e282dd07da27cc0fa833309da270425e85c30ba60d2c30686110a2a181c4ff86e70f22248c36883ff030e255c0b58fff062213d4498433385ba106c4ee81f50b8627ec1e2860d0bfe272436189f30d460f1c8d78ae113820ccc1e786fd21c90fb60fa85c305ba0f1422b916d1d6e05341f689c083ef07dc46b44478e962762213c7b113e10f963df893485bb0b741acc41b00190b7627d89ef0f0224f427c8427031a0d2c1e285cd088e451440a8819103a219c44f8359138e110c4ed85bd13b20f942c88925125e14f42ba81f1060a26fc25988eb05ba124a1acc40102620d644b844fb884e1efc4d484c9133113e6074858f13c6137630686110c2a181c2ff87bf120627da265c0dd1e61111e1cc8970884f109c223895b09961efc4a981f5029a253c4958937078e005c30885ff003e0fcc20d894d011e25443ab83cf00fe1d2c75a44cba2da12fe4a987bf12b512b64ae87b112b5125e2e3800c886b22042a68434867b21b43d8833c892b1ee45014461a0ea4184143901488af063c2ec834b0a2a170c228c2191245111e1a58515088e174c2e184510432063c491445192aa1ef44ad4447884e254c3e18954884f109c21ac9250019109e1a5800d0a9a22040c785d90a2a171c491441d8aea060a1f6c3ef139224c44ab84b307d90b76306802504de25c416e82d11f650d561aa9045127d106e2b98924880317241e383cb01aa16021f9c3c7079215dc27c843487db06340b58a0483c703ec0f1420982620824228436386c6408480982771db90f960b58b0c844f12d411343dd8bb2066c55d43c58422273457589d3078e24fc4e787bf13a9084628d800c837b06f410843c38b4a167c2ad43858d0a189c35791290ffd0d8e1b1828904fa417a1b1cef704e63bb2156c69505590d7e27d85dc86a30e2c1b7433d8f7e27c219dd15311c50cce1f783cf11250c5e0ea8ada83df17240e040ff875607bc62f83ab01fe07bc62d87bd18c107be07f81ef18ae1ec462c41ef8f661edc62e40ff862e07bc07f85c31c3103fe0c780fe83b7041c72b40ff862e07bc07f81db0a9a15fa07fc0ff131e0c5c1d881ef11ae170c4f44323813a2b7c1f14317875607b619d8c550d1a314207fc33301fe31441d5833301fe31543d8832281ff0d440f583ab03da0cf407f8c1f02da315c18284ff22aa053462f8c4111ae17a46198c3b0b9e1db4624855d062d03fe19e81ed06460d440f583ab01fe1ec461140ff8ae205b43b488d701fe02641af83050f6231146268c37187e173418b435f8f62316a19ec32307560cf43d98c5e867b1ef4191c3ab18c20ccc1918c52862f12cc1f7850d0b720f3c3fd88b30a862254445889f062d0c8e2e7835103d607b446b80ff013230846218c4b186a30f40b6876d0a1a15942dc83ef079e12cc3fd88b30a8619c4445889f0a3e106419e877706450d4656683ab159e1ec45654333876212b40f583ab001a0ccc3dc897d12fe072219dc33b0f6a219219dcc5f06731efc6304333801a25d44bb81c8864745b462b4317883601d4230431187de1b4406e8be923e1097e06e84bf07de05ac8c689b282d305a47ec425783aa03f2129d129041d08fe2da83ec8443411c7a082d520b9078628c85130b4e27a20b8c3a30eda05b43c2830902e1077e0f38650839f07840ef85590b5a06da0e2c4e323b104c6074813082e306341104131847e28ac1298c0112c62584601802d001a2af45ea816d02e2097c0458bdd038a0e4c09841c586fa0c243a68eaf215a21741dd8853038a055466b417184a630045ea8abd23da2ffc006802d12c2258c515823f02e22d0488185ed0d9e1b94098854b0aaa264c5f8867b073e05b43b48571039e205c19d880b17ce14441ee91a684a747b4515823f04a6302c4b58969181215a4181802d15822f643b4816d062205c45a291030bda)) (q (ReplayFast.packedGroup 6 0xc5e094831686bb00d41ae434b8c420d2a02ac04f00a902a62ce80a88bd31b8436e86e500ee185a096c12d2245165e16486d289cf165c27342638c42098a0a3c637028d076e75f862b0216076a240c48f05c610d20cfc19f089a12021aac8f106a917865a680df171d02fe05f813c8967110c25945df9ada026c6c344af87920f2c25745dd80ee13ac2bf44b3896645fa254c4a900ed173e14b8ecc8b9b006411445cb80ca1472153c2a70d6515062a087a68b533d0447d905c89db13b47a04577856e15da1f4c3cb07d1149e32584ca81eb4144383905281e703cc07a802a894f129c2d485ab06e50f461e88b74895f12bc03b40bf817e44ca0cdc78b03350eb62e181e90bcd066e0cd85d9075a467c29391028b2302b41b441f3914e07ca0a6c1f50299163e190832688c311842c7828705123c3a2c7c5cb2135118681f9029051a3b8a1a6c461069a09ec2c7434d8b2240da12dc34d04b516fe0f881408b730b242dc45bd826a3e5a2dcc8ef092516de02d864d0ef113e630e877709f116ce83d82d11e790a161e582848b633a2c83d85a788ae410a2d2ce591e1a115c772459188c209d4811458fa0ea09cc84945858b02161413d82871f6516167c982751f2116067cb8fb704e63f222bfc3c90796129c03b4577826215ce3cf85730aee09d414790188aef409c141900c8ae71e7c914829513c909e613c81308ac7028413644278e5a194c39842858792158c03b4279850a09e42b98277084d15ce13c9079051a3bba13cc28f052209e4775456f8e621ca42fc85fb09d61bc22abc5571edd159616490428ac713ac2544561808e2a8220cc0310ab610647e9455b80623f0220cc2731f41073620c81cd1f420a2476844199f262dbc765427d883209f22acc26904ce17ec8a1416982d2233a13ec27d0ab20a5c2b745599dae09fc77345578a8609e47ba45558c7e19f22a9c27f1efd150e7bd8f7905163db20b3c8d702cd15062d487a5095d09f620c902720ca09f477d453d84d60b74134819f0b5d14ee5268a4a843309a410c826a8a4f153c360451f80ca1284095851c87a7189401d83d28a3b029c07d451585ae144601787d08a131424595450d8f821432287cfe90f2a3fb21e8c7870f1222341e8450d8f7e32e21f4c3c900ee097c1f486e5095d13fe5b484ff0e5112fe8589087058a0b4425f44ff8c6618c446744fb99761f0c65f44f980be1934164874e89eb2e043df8b7c89db411c171909889bb0ad48b0813089b318ec40444cb856e1e7c098411982321b2225fcf45107a41a225ec2d105e912ee3ca86ae896f006437744b58b4a2c5a256c2c510ad125644187ed0175124e326869e88c71884326866c88bf144c006445785962162228c71b0d1e1baa223c05902160202220c0430a2a146404e8b5e866f043422c8336886b193c42888c30db5109e13a8f0a850b109c1428ee705063bd2142c299050a4172213cefb20ca0a0484b441988320a2414882772031106620c8ee104e63bba20cc27905163b521ffc6370aad0fce2fc85fb0dd10fb628987c687d3007c01280f687cb18bc37143e1841e17cc864436986d60da219bc35d082644b4452833680f301e42b143dd87ba428c38390a687bb1bdc37e90a087af2d6406d8a16879b0f344b8894912ed0f3603b83cd0bbe25fc4bb87b112f50f364b9897b0f7a25da1e2c41507a9078e30d8647029e4654336415d807a0572020c04103c50f062b88a48862f029c18b41df874e077a0e7c3ab039d0e660208a40872f15cc2df435d8c4a13621a5c2890fcd07ce31681f286670a8c1ae411b8d1e046a189c12115b90c4648c80768153168c05440ad815a2c8a16ec0ad0a750af6484807684bf243403b41938d36064a113c5c507c1088e28a89228433067c50741f380820f5a0f5c399104907962f182bd0261078e31686ff041d0326027881108fa03248f341cd85160a447634179a11240b41448efe82b712d453b41578c4e1ffa072c62504460f5a071c0e320b20b4479c40e385960b247ac40af815e3ebc1628fa6815f0b2c15f8fc280ff3eac7e482cb1fd501ee22389ee80ef01fc03d80e500ee02bc071842713dd038e05787bf092901de03f80e300f601dc0778157043a24940aa8575121e1efc4e589450b6a45bc60887ae82af01ec03b80e500fe055c308807b0bfe1d5c071807701de071c1e28025003e03e40ad84cb07c9056e4c0807a80ef039403f838b00f6184401489ef0f6227c41d4807682af1efc3dc84dd153e280a072c41b00fe07d410c407f80f601fc07289af0f7e26e2072c0e522da03941f980e300fe0f144d5892d04be24e2072c07f136201ec3de89b881c7038c03f80e502ae26bc2e1818f0bb21454228415781ca038c03d815713de079c3d88e9513e1055e07189bd01c607a472d40e581c601ec3df807f137201ec3dc87bf14060e9c0cd8025003e3a548cf81eb0ab2078a071c07b097e01fc4a5807b0b8607d447c84ac81bb00c47e9407b81ba01fc4da80e312ae01ec0f2838d1309038e03d80dd00fe26d430685ff01c6260c48d838d0d89038e03d80dd00fe26d40f9840f13cd02be3c585d7079614540ca91ee80f727241e2807f136a037416e89e700f627040f88943078a15ac11388c9062612d403f89b5015e255c06e83c5004a007c4bb810101ca12dc79484fd13e5) (ReplayFast.packedGroup 6 0x9c40ba866301c6086c33182710282053c0ea903b2072402c81b861b082e1c044608847017206720eac66304e2075486890d7082e188418d85230e010756138862702ae20a441088c1108202e40ea819d84e20284065819d16a50756828904f082e0a420cec2f9022e42ec0ea8fe481c7020c138817500ea45dc071417583ca407c84b9099212a0f74313838502ae1e54414909b11820a4420184150c7a4242071c27101061ca40f280e3029e43647a9903d063601640858033104e3fac3ef81350102100c20a80d10352142c8658ac923a5053e331814f20763d4486b83d304ca0c6a0a7c6630d0a05d481c8f330c36191c16883d3108620fc420819d117e231433586d90f62053a0bac6630c4e055c4148821118221041e98f4f02ea0a4420184150c7a3d2a071c4cb03ca028409380e320aa01b407b81e71fd5038e331827101061ca40f2825701c6435c3108647063620a446087010f92100c20a90dd0c7a432212bc1e5024e132c050900b00da03dc0f38f9683d30fb400640e383ca09c426581571042210405c80e31c5238ac1f940e383ca034413881571042210405c882911820e14313812709960284102880100da03dc07183c700560d5c28c81e9084a1f3411441e98c7a142c0f4850e81c7079409384cb00ea038c093806d0a3a127c400840308761c042a28fe704ae42f2071c0e90a15020e26581e50142020c07183370262225c2108e370c9510860f2808301c60cdc098805b0cc6029422b88310fbe1084868903b022e00cc0408403082600fc864442188ae085c41f82cb02620a2c81b811705ed0cde02d872d03ca09c419b9093203e425c84c86f90066055c3428627070a193c40f882710521e5445f84210fbe0c2c84d835d13fa18c4848804f007e121420188f70102133c25c86d70f6236e219bc05b0cc6050486d90d3207a045c0198157104e10843ef835d0102432c201803e8283115c165882d042e208441f82f5022e40dc0ab90d081c70794041807509960504849901f1c72425c84c90470caa10bc13883151e82038c19b9090885f00cc8498157104e10843ef835d212200fc201800b1e8201640868080828310bc33240e38afe0284319804f007e12140718a9d0856144c0a080ad01f110be3318271085e08e4316449d822e042c7a6421ba1b6434c10d903c885f079404182710cc6002c8059053209e086e0198627022e2452052d0db051640f2041c49d00b60154265862b0262225c052901f2122425c84c86f70d0a086c7a0885105c610d44168831091a1f7c03b80ad085e19340198a9d0a0a012c2018f7d02ba020a217c0a10cea19ec0718e3701f23f2210dc4cb024e2a7444481df140d03e60d881a10b5d038e102910b0955029633180a5043603e47a880e321b6042c477885081f304c4145903d1e66115c165810b11dd029626580a1024e2a74007804b0cde123407c80a50cfe10bc2f285068cdf04c4265866f21b6107c341826a8cdf0a2c81e85c38d0a107a052c50301f202942e181e9037d18ae02d8055099609c4315901f1c7238dc84c803307c2207c10b8851109e3d04170908f04ae3f22315c2710cee1c3c13886770cde1a2c7a9903d059218ac019826507c11a2e22b882d042e208441f815707a63cca33bd0db2076115c01983eb07c119be138866f207a19c622b82cb22b919be13884cb00660f8440f8821042e210422b8e511c9e19bc86082571fd519be16382f2893b1274332c1310472190e321900a893b09c424e8239208e414c82a86fb0c5919660d48f1c893b19641388055099600cc1f08821108208e482390531c5238ac82a86fb0939198e387870521b5196611c900a8ca304d47f4464d826a3f22325cfc903620dc2324cf4105163d42321d0470516414a316d0472016414c82a8f3702ae09941e9462b82160bd225dd0972132426c34284ba82eb3d440ba87951ea9127605c83f3a0963eac12bc12704ae12740d881a106d20ada0bacf53070a3d42096c68f0e360a74359853d0f160fcc3624125824a1c7c250812d0dda0f8c0ba888085371a6c14d8be48c53041c3eb461f8516189c4fe82cb11d223b410b9121109e00042f942258c42193423188df11c2085c41082250002439a256c4ad0006439a25ec0350c3e111c39c8700892b20a4460829080831164020415b82b629c2130c2bf0c9a19b446082608317049c0c5850a883f115c461841e87a7042c25e42918dea215201dc03b0522117424a83d28c4718e48db461d8f162c9230bc6171b05150613880d6896f12dc48341ff8dca15020e7c18f039e07fc1d581bf00ba0efc025809d05fe035a30bcdab079e35922fbc695072a155e399826e856f0adc48b839512bd154e2fe91368a87155c2a182730aa5178e0188fe88897112c13545cf9fd2173c7cb406b84e211ec2f1806b22c113ce2798b330d562c4a279c6a50d4e2c5204bc6ab012d0bf617e838909e505667f582d71f6d02fe22484e102b202fa2b6ce932126104c8484311a0ee42f41699050850b198c33f877b0ada358a078c07701e20a1418845f59d2604147a045eb8d16016c32782d70b47089446186d88b2b09c413982771f2e47ec76641e38dea078a234c5b508d1107e327841e89cf168c273411f8afe047a19bc035066d0f1630f83c483c316540f0431b80660c6a1e9c45d07a5))) (q (q (ReplayFast.packedGroup 6 0xabc7be400b8086189c090815d212210b40cb90950806078c148879511c2426c41082af0be600f47be400583ca00cc0008e930086425c84c86f70d0a407c099800b000a3d0402a8729212a020c033904705c610d4112848d08061412041c62704b2023c8488403092a083a02ac0550476424415b90468017189c22a84730d62094c848400580660004749806503ca04cc02190972132407c31382592122083c41488c1234a100c2198291212900062658001000a020c70d800a8107001426580010516392c005c89704e2055a002c1e502ea000601984cb03ca000413881d5033a04bc7cb828b1fd10006052872d0cc600cc0f284cb0262000481d8e810196010c81e8685206e02840028f33021e123c2408a77201610ac033808e800b40dc07382cf20660c5c7cb4001814a1cb433181e5000a02e400090db21a63d4c005812f1fd5002e0878a7108b2432c21690d90fae08dc82a4001814a001405c81e50cc608dc00090d120a63d44327810f0fa5000613286850282002c216830b056617cc000803d03f20bd4421883f105e22fc42786db091e3cda005c6850106002c82684811e9505063138265209e3d3402f82b3041e17cc862803d085a05020fcc10f0cb23c8a05cc1e50086198c26581210172436c869823720aa0574865842d21b2065c2018225058e430418b8fea832f048402191a482bb07e402040b983ca010c26581210e5a198c0508237017210b40cb815d21ae414c11281f9880646920cbc2cb059e412c18b8faa82bb189c216812101420acc2f98001007a0504073cadb01ce30e20a0d0cf209e3e240b982af0eee435205cc1412192083c4108841017242fc18b8fe88283020c005904d218a0b2c56d80e7875a0572005c20f08b205048274005814a198c0198ea51d523aac0028e6305a2043c24782f5108620fc89087ef0be6000400180e6800b00cc0f28005024639d2002c0330cc602947528ea91d56001474281310afe0794265800b1d4e038c75180a116a601b410280d10056065c0f3882a832f01b4102829f032e08a40b28a2c82bb28e42678c4e81c7104402040058c4e1a140fc864f0596187c15984590be608347518001000a00f44278e69105a0abc46288bb1d5a1d2435740a583ca029426580a101c609c444b815d1c36053a0aec89704e2079426580a10516392c0a740e383ca05d40524083810623a447682172242083c2f9904d00020b2c42740a58cc600cc0f280e321b640f40528eab0c4e010c099815d1ea6084439490d904364154249882d1042095a10dc06704b2432c10788291182023c201866d0c8a08a2108c0550476432c82a820f05920aca0aec1e50066038c75581330996010c05281311c9e40f4331821120aa4694201843308524364865815d08c5038e01981e501c604d40998e7481c700cc26581e501c607560988a9d00860676740828b1d51038e331803304e2038c740819d1e6608dc2cb900a833b038c0198e811c36132c108819d2015038e13886630066079407181d50e52086c13283151ea2414c86b885109f2098c4168fe921ba100c41081a90c7a27441f0431584ca0acc12b426585960b4479b4257841e17cc01e826504ae10a48e9850b072e06a446b430b8c8e193c828421b83ca09c40ea821b046e3aa210dc62704e2086c2f9803d046e099673481a91ce9086e342881f105222fc18588c10d5e0acc1688f4f0c8e1c0451284030f62141424686d683ab015410d81d504ca3d4486482b790a20fac107426585960154159820f0be6095e4e881a91fc5075682681d51e6d086e02a823b1d46398c0eac20f05a20aca0cec2cb00ca079406880a1040a2b6c1e6802b03ce03fc41540e38066125c071415d8a46083a0a0c2cb0565038e2658663040a07940ce82110142038c1288adb101a0752071c0d104e20154071820f104221040ae814084230794050880116a6125c0eac18f03be0ada0cec4411ba1038e0718ea282bb0b2c17941419d0a038e21991a4806700cc071815d08aa407c84b909921261be4342814104e238dc71c84cb02af055c0f2417581aa04c20aec1751c36132c0f2803301aa0574098417583ca00cc06a81310516392c265815d912e055e050814f8b920dc2071c1e5006611dc0718455203e425c84c86850dee05041388e371c72053a0a0c6270fb6055a071c03301c605040f284771c360574098414183ca11dc0a0415d912e053e26581e501420dc20a0c131112e132c0f280a10516392c1b840e39ce600ca041c62710c500ce0f284cb0106038c09881410af2053c849901f212e426484a84170066189c14888e111ca21ec3ef835d2122013c54e81030b6e02043218059062a3d020a7c579014a053c81d9039206e1a1430d8647082e1c0446f8217117e115c32183151e660b4424786da829f00cc14590d121ae045c20b86210e0216dc47286430fbe111c18a8648828304c439484cb03ca050480f90990c9a425c3139095153a012c0278f7d2122105414888e102ba13ca0a0c131099607940528141207205d4799814f206a013c2de8a9c82eb40ec81c861b024e2a740279035082a1c0446f821708ae0c54321414182620794265828b21ae05047a8814f2192013c3288a9c829f105425e41418c420a2c0198127153a013c86484150e02238443d821107a9038e04181e50996) (ReplayFast.packedGroup 6 0x41c7a5419f86ae441202ac2a10fa900fe000803f0b92078c2eb86e50dba1b8403b805503ca05d410080b905ba09ac21b84890c82067a05cc6e500ee1b8436e85c90402175c10a800d1d7a247428985ed0325015606a81310faa02e406a81310ae6034c02a41e3807e00040f185c90d8e05d4422869b029a1bc40f6842709ee07540ae810b1e6e0b1c7a483b51e45078e01f814d01aa0334098815d05d607b205cc3b50bc501561df81a9044e003201fc001007e02e42eb86e500aa07c42928a9f0f4a078c0ba80450dde1e0c7a341e38002032c05e8453001a171c1f68555034a282a02ac0010172015401f41d5a246077c41a40558dba01540ba81b70bfa0854135826900420c844a041b78dca01dc36e82011d7a078c2f685c70dde00840ea418b8be21d1a02ac0e9048a162402a80c18c8218fc20e800c80ab03a4122858908061b9403b86e10dba175c10086f30bd23af448e8517036e03f433e8243161e03a413880c108a603e411680bb03160154017419ba246066c41a41e38dca01dc37085d70bd224741e885170b22064a0eccb0f0dca01dc37085d7040202a4891898f0646063c4488215123a0fb40eac5f10eb61d1a05dc0bb1e7a0afc79b40b9807e080400082450e6202e40cbc4eb0a4a01dc00685c702fa07c41d787f7141211ec87685f90de1062e7a78f3d1ea23cdc344861b04c102e6074815d000200fc1228731040207b417581310426026405c82430105045e3da8d888217041c1648ee48173000405c803e81770b0c2b240b9961e0804122873101d205740f682eb0262084c04c8243016e042c79e82bf045a3cda05bce6305863a2a04cc0e901521284891898f0a0617640ef81e7031e20d41df800d02ea076428985c70aea0fb404e86970f221d0410583c2810f045c0888f06810302e473a403f8002132c34d81e5001a144c2e3803f0bae1b943ea89170752065430e403f805a003426581e50142081401f873101022bac04c84e3108a0944043842902ca1fa204cc03f0e6203a426581e50d3602940ae800d0b8e144c01685030316175424d87d5122e07b40ca83690b5e0efc1b681a90132042c1668ea1059208dc82540999e663d141968f1c8103171c28981e50d36029404c8080814b0284065826a8133013c39880e90142035c04c88450a0610a412840998d36175424d8917032a0da42d783bf06da06a4193403f805a003407484cb0d360794329871d049e19ec33f803f01024774235809900fe16fc0ae40998b8e144c0548835107206541b483728103171c0f280a10a6a06a41df855f100501fe24e8ea5021e398a02bc0551e4500168058f33207213e481f400180ae001400081e3212a03a484b90990dee039c732909b0c7e029450d406b8c9e168a002c001000a015c22a866300fe040c06681f1115a011404c864100d6055c11682f900ce000e42086cd016e000c05d407f8b92198c074819702ea266c116824301ce038c04180a701020ed403f8156832f03a406a81310283038c17581568103080488187ab08160854255405780020914394402f947628f43df8a3680131ee45d840058002090c0f1800500020024081872902ea198c10081f101d208b4006813b028601140c085c70f06058c063883d04ce183455b827102ae072454d82f900ae140442184030fba019c0178ea91d4e3994756402f805e0202033cf0d05963b92004c0e903c61ca400281750cc6000410080e301ce020c053822d001a00242ba9209148a19040a082af02c6082c21e8507091a065c0338ea91cca3a9a004c009091a075201dc66123fd002689c84d50a0a433c8628f0721a2002420a803a841b029c5a941f984ca41541648f5283c7091400041d5a272142c0ea8a7114ce2a1c2638f0721a2117486241d5832e067672c81150011065e0888f0d1e16170c7724083810639640838e6282eb0ae413c403b822200ea0aec58709322a52041c10b02223b02033d0dd21be1a1475690df083e415a01ec067166d0016002824300010016000803d0106032c09880bd0e52013433180e9005a0034073867d0aaa298c2228a550bf60c742688b0b02ae001425f877707e9055e0ab8c58810700f40008635019619f201ec03d000201345a380830016198c122872918b21ca4005866301d2055e62787bf18ad020e0268b47013a035c13880830cc6001a041c00d01d2013404e80d7042a09143948b470cc6020c89c857501ce1e840a081a91f6e3fac2f58faa8283298c052867881cf236c3ba88491b91020e33182450e5203a4071800d009a027406b821504e22d1c04181a90172062c2ba8a4481c72a4454387bf151d02e608b8fe48107171c331853114c6152c8ee87a711b6161c3ba8117010502968ee87710f4d020e3f4850b209e43448699075218a1a241658082800f3a2c7558e85057e0bcc421883f105e44d400340838c4a0c32033c687165501560858e74807b08b40004033813a079c07b400b8b660b141618f52800b41dc16290d88003132c0f280a10066000471c8e371d260014138814f03ca010c2658a9d025e3f22002c00100663a4c0f28131000a424c06a909721321bdc342901f03ca002c7a08481208e00f411d9094807b425c84c86f70c4e191c0719091007a23843e482912136100c31e403da12e426437b8627104223142f984bb007a)) (q (ReplayFast.packedGroup 6 0x55a019c24d01cd000600080410456010401f80330002037c11a82fb09160432020c0010602094c01f803300020bec072824104c60434126826501ea010421b8bef128217b401089d681eb199c89185c900b90396129800105f604c401f803301be0414126826501ca10dc4808136807f00fc07a419d8cba173413340f581ea08f40004149a24a031a07ac03322ce094c01980df01ea04c421b8901020a039c0ab8137875205240ec412583ce2b6a07ac03322ce094c01980df02620414073815701cb29544e280e4808304dc07a4033800208f4019803f84660002019c033018603542e48001033a00fc14d8889221a095c0ca8b091c961bdc727403f833a000401980d504960994098803f04760494020870d20f206f416983b70411092e0ce800104960432126c24d117237043d98dbe849b1edc3e187bd1b850676000824d053600cc06a819d0261093601980d504a609344448a5501cd0936000825302b2055a086c10d0499095e72686f71ca1093686b86f721b100ce000823d006504de3a8870720f20b547a8410d8dfa1c1c86d4033800208cc1298001021a00cc13282fb026204dc092829b047504de09b850b02b22abc904800c80670434129800104ae098c14d82fb0602093409888ff006609e613c87c30f7a2a2a13cc6b515110996132840d18a109963e18536843728ec3e18a36833b0ef40de410d84a6000407382fb021a094c073819d000204dc0ab82fb11fe086c3338ad50756065a10dc2fb047604c20cec25301ce00040ab830101c60bec098810d11fe00cc02180d7013a08ea086c29b14aa2222019c041043604340ce80330379098e13190d10e0e433a131c70d0e22435a12bc25721a61bdc86842578e061c3486d42538606000211dc217076e06f2112c23b0449066e745819b1d55089620b8ea2842f089410b423b8822104c753414985be0522112c2251e6e0b4c79e422585be0b64821421b9d023aa413f8e8a842f3d2482582d520e1010602090d0841341c4819827f217d07a67868ee505ae3baa0acc197076e05620eccf511d820a5c7994149a06642fc14b8f0281cb03940a4829721b60b8c7a841d58f4e15f42c64105820a414a01fc03f20a506de1eb8b4e833b3d44799827f1e79066e16b8e8482b305647d541978336065c82a82d320f5066e83890c105ae412a0cbc2e105b6410a0bac3fd0a05052681e82e31e65041677282972015039678682e31d81037e15d82088173057410b84d31b0608946bf40a59312268a04cd04f1d0a043479b4041a0ea09fc81b403fa01609fc8214001807e00040209097014a026405c905d048a4254383815701820ed47e440c1a11e0b4c06040b99c721a6c12290951cca426c554863f128209bc1ca80ab0eb647741f6409983da026407387070e1a425484986ed04620882052c1e50996425c12980998f96039c3298707212901ce2fa8ef480ab04347a04041807e000402080550e62029405c809900e6086a05cc0a50de638dc84b8e3908aa02e482e81750d120354239800d048642442aa851b1d2600d484d879501c902e62e486dd017209a43c5853c8133015439880a5212e425430d80410de61624201809920ba05d40ec8f41029203061169046813303040db405580821b9403b86dd033a19ec75e85ed048a066a020c19d00821cc4052819700821cc4052909503da057404c85c909be13bc02a905d02ea035423981312122095411d912309d2077c7498d3b082a345202ac05503aa01747a080df01b62e442f087b11725026639880a5212e06740828175009a026411d410580aa075477a8f41020a036c74981e90fca424211dc22d044107a622e8fc903ce2e345c487b11715029671c84cb03ca066c80f80a10faa065406a84e703d20dac1b683bf210e00b40d4832d1ef9010633d871d0cfe424c12290970996079480f869b0faa029413880d101aa05741f3909108b201040f984d30a3635fc30b82258f62360210bcd4b1a9e1efc6a8419d84020814265419b89961a6c29340ad815a16442ab4081810e067201fc001007e02040cd8217019a079410dc26302e9085e074821703ca05d411d821b044a194c31a910f09b61a0211dc21702ea1a6c0f282010b92266c0cd80e3028204c410a8ebd0bda20d41378395010600642448487085246a210bc0d502621f5426582570281066e11d80d5019a04c407480e705e20572040c0e9000200fc10b808102ea07940cd826383e2090c09d83bf04c30ea441a419b800200fc10b808102ea07940cd8257848a086a117c27104d1066e2eb80e302ae066c3d283a9072a20d43778083015608bc1f6810b0a721d6c7aa419b848608b4006808321fe171c0cd8086810303a412b821b04a60204039c04d0402175c0f880cb017a090c116800d077e3f64478867d0f4a298c0c185ff034a05942a4854d132201ca040c0e30486003413083b50102199c02b42618b8e0efc0d48a0b0c7e1d648ee87710f51095e122825389961a6c29383a90bda25041df854b0ee243a400681b100c5085e01f8001042e08ee0ba823b043603a4073423b8ca61f2a112c70f0e2a434210bc03f042e04c407480e705da07b210bc0cb01d2085a10dc70f0e26435a10bc0e703da0bbc0ae421383e204ea108cfe71f561f5c791419386d2064a105d0c71e961f5c82641e39e0a) (ReplayFast.packedGroup 6 0xafc775402380463bd204ac001000e1c6c38b825080cf019c2c5405f84e641ca02dc3c9079612a2020c0951d81001e000800700b6295488d805f01c6010401f405f800e000402d8a5522360004003869500b6038c52a82690d7a0a8c3ce8205095e3af43d385990b5a017c084872f04a204e40e0405f81c6000400382050d2a016c257810904a21cbc02f86bd0d7e3af43d381111239017e1028695095e042409881850142162c086863700be1ddc230410d8212094439786cb09de01aa084c62f0219039e7a081092125038e02d8001000e1a5414e8a5504d1017e2c5803b0c3218dc2308115000a411c84c8f4100be039a002c2890009025677a810f1e0d019e08a846080b700cc000800700b60a8c31d91430309016e02d8001000e1a5403386bf06061cbc27b84ef04a209ac035c0191819019e379805b00020c0c397825101c609c4033810309fa04e409580490422411c80f90991e820adc84840678002038c00382a90606016c1288067076a0254053812480cf05740038001077e019c03580a722360e9c56d406b80d63f22033cef500ce07b2071c30300b609443978001000e1a5436585fd0c6e038c0ea8139022600b2071c30301c5045677a8ee509f23b02071c05b000e094407180010d2a1b2c31b85ff0bfa0814006802d02260ed41348195012a029c0328afe822709ac008802101560c842368326822319842118174820f16e4760409383e204fa01cd01f00463d048488039041e1fac04940b982ba02e4082c115020e3d3205cc0230172424a04ac09503d9016e127805a81c7028487a40af9c3638dc1448de080b7016c019409583f2025202dc001000e1bcc390872300b609c4154808702ba050c1da81ed21fe02540579055059e412a057c671058e430204ad04721320b848474087812a02bc84980871d4902be08981151d25016e003800100b622c4156813c80b7001c0ae805b0001025677a80871cb1016e34a88b104d6029c039403b812a00ea011d09108b6424a003c0070486008a01dd0990dfa4252003c1590046000412b82410f4202bc04a80070206038401d805a815f411c82e90991d26425437e85ea812b1c1438990d880b70254082403b839e1c1483d82771e19001e003805b007600fc0f4819b022201be13c80e280770564003803a80b7008c003815900020ac4098803b028200fc17782788077088401f40078046090c011820102e6000431d80070bba0f440ac87a10de607ec39784f7001a0ed4070813b00b61ae401d806f0391001e0118243015e05cc0ac87a10de6093411d819702223a2c13b8006832f056437981730f42000401180af03f608ec123872f005e073c0cb813107560fa410d4247817601cc01741fb815e05640b9800100461c842bf824682e71bcc0ac802304a6040c04f82570e5e049c09584fd09ee44e40828173039e025617c8007108620bc04a905520f6436415f81fa82e7411c82e90991d2642540b9851484af09140114095812a169a0e7c1cf05ee210c41785a504ee16c2129c023048602bc0ac815d04a607b40f481110335094e11081ec810302047498ef50226424a02dc24d047604c436581cf04ee1a0c02d42478f421bcc31d8201048e043411d86830d7204c40e7824d04ee016e821907b00b63a2a126cf0d1dca3bac2f58e5884770934823421b8c76080435f86b91d7a00ec3d3849f123a0fe428141ff82e63a4a0e7c22103d209dc0e741059dea041477240af8002038401140a383ce0112011c02302b207c405180af007d028e0ac84dd0046033401181f102b2000426e802303aa1bcc00680a30169075626c862f02661cba0e7d043059641ea057c0af044102d626e81310d9622743498691156e0fb40d28ad0814709c40ea409f817607b204cc5810261008e011824102b21374000809908de11e401f80bb032e02741d5809e813305641208023096a175c26e8001007e02ec0cb83ab001a0ed41898ab109b22b442e381a522bd01a610d8a3880470564120800109ba01a435b86bb0d7e11bc23c81310e5e15fc1a6810d003a008c03f8ad5016a02ec047c96d005e130c4b7407f87561012034c1590482000426e807f0132003403481cf062501a63978043096a175c25780a30d721af40348423085200ec57d841c80773af401d40698a06023c0e580690a4207fa051c043132a035c47f91870ce6028c12c85c7086210742d784ff23b90266127807f82b2090400086f30f42137412884d90e4215fc03f809d01321ae4086844f039f079c0e74099932a08ec205407f817600bc04c807f049b417484c85eb1d25043675e810c84970ed42c0424182b207b40cb8221076a02ba0eacfc91fd63eac7cb8fb70ce2075473a8621049e3f9a11dc0d70096010c26c800d076a1b2c55b8ad082b30c0c0ac803e846b0edc11541718ad605c2115c1611d990886823905d05ae42620eac2c505e6210c41f9121226a12b20cec19d03a908266b38d690f7e357a005c00b0b51076680f8e93212220ec0b9d091082a425205bc0b71d25015603f80551d25020e07f8a1480e7020c0394137a03e07cc848410d93da1e9a082c06711de396422b8f0c80d7041c791405b80b601aa072c0e51d01015602a909280af015c7e440e785c605ca072c20f1d45037e164915d092502ee05d8220808307e4276403f84ca)))) (q (q (q (ReplayFast.packedGroup 6 0x3d3c1619076800f000c0008007047208dc01d8157001622c410940078006000411b865b0d1e080c37582290036007c05f86c903e2032c57c4005845a000e002800700061b9401b80390092019400040398002001c001871b000a00dc45880bb008200e438c86e5008604c41a6808f0002000c01c80370082001c38b871b04a2010c006805b000a22c438c8131057a092c1e8405b8c7218dc35d841d230d010e0008003000e1c6c01b88b10176010c4bc89750f7e25ba021c005000e000c000871b0d7a09c438b8719057a0f441da80428083000407080378072001400380030dca000438d806900d613742e58001000e000c38d806b09ba0014347803704d2061401085ed075201f201bc0070002000c38b871b00d6137438c8205000a0af437086e50bae1a3c13886bd0d7e016c48e8ebd07a202b426e8205057a01042f6800d006e1bbc2948021031501ae0028201000600040038719057a18ec1e8807f00721b94035407f8002001c001800500d2011c01c871b0e32010410082bd0c760f443478ebd0bda44f415180bb00fd01a60018001000e1c5c38d82510002001c00187190072001415e86e5040218ec1e8806900d70eac07e4069800e0004001871b040200143478719057a18ec75e80390bda091c151843680cb1c5c38d88d48073001c00080030e2e1c6c01c80e104a204bc0908001000e000c38d871701c222c403580988073000c0028001000e1c6438b871b00ca02541288129007101960018001000e1c6438d809280b738a46f48e371bc2392438986288093048427440038002001c001804905360aac555847d023611e401f83b304920c4402d84390e22089410440498006001400080070d1e0bec09886c90d8a17e431d8451089200fc02481190b8a0032024c5d7094211d4024812d086e153c2f6403981361372001c069000600140038001007e020c0378081011a003428985c500ca11f401c808904a100e6347865300721baa032c4dd010e20d4053806507521e2c28e8adb077e074c53d408d80021a3c31d86c50562090c04340838106023445881f101370efc130813e811b02ec26e8121019e046c12840838d1e18ec36280cf012901fe5198a31010628bc0ee8a3c80d301a400180050002001c34786c3007e01bc31d84d90102022426e80a700fe2b6a044c07f0625020605d88b1008101a60818003000a0004003868f010201a41288089011a479c57386c9007e1bac138809b024203ac09484dd077e0ea4377409b817622c401b409583e2090c0a1408180020f94003406b84e2010a034c0810001000e0018001000e0014035868f00d21154238847908ea119c006851b0a26025412884dd0a3e00fc037809b043209c409b81e3021607cc799409b8bae1e940c9409584860ccc07a824680d3000c000800700d6142c333800d0aea01a41288429154a02c40c14069848601a2001c005000e0004347809509c21bac32b85ed0c0a17e4278847508f211c422a810300d6175c006831f0a2607c41df87a50bee13741d58243027623f455082710eb200fc29a8155013608240ff80e300060be204dc09b013e426c84390950eee0fc204fc71320a20afc83b409b8f821f0c5d68d091a86298459b40958002001c002806b0102094409c8089026600b41df84dd07521bbc01080ab0be211b455280b1064d0206347863b0d8501ae347865316061bac250910707f501a630180e1017601cc0344039960612942ba8144806f008c01c803680cf2414334405ba09e41d416990ba809308d410b404380ce3f9c3898fc88047008c38a87112129008e8498713219d00160198001000a001c38c87170e3601ac021805b0206008c151824302860ed402481ed0102410c160904a81030afc163907080934254849905d1d26105c06081088047016c0818001000e001403580430d7e09c438c87170e361bcc128808d02520034024851b00460be44219121010202141a58f96810b40e410790c681033b6c1078f048047008c09b405b8002001c38d800500d6010c38c815d010e090c0358001000e1c6400280430e3605740438065056a20d4053805a80871afc05487170e361a3c158809d04a2010c0328121101a00348d285c70aea0c4c49281df031e079c1f681bf0f22184c0b2406b8002001435f8271000e1c6438b871b0de6043c020815d006e04f4046804900720a8c04f403980720be410588432242083c80590390b723cca020c041020a039a033cfe71e463f2406f8faa80b7077c07b4005800202042b08004806f3bd477281071e11001604081310002001c38c87170e361bcc347809522c221dc05782051202016c006806b0112021409f83b5000a18dc8ee80b10e7e1b2c2e280370cd100160338005208e3d0484782df03d901ae00080070e361c5c0068131012a458448080810e321bcc347809b0b8a0b74135848307b201aa04dc1310d9618e431b8067083a02e204ac00700021c6c0408131021a0004003800d0d1e020404a80430186043c03291a50aea14bc04d892515f60592087c00111620004003871b013d043609788b10b01025636585ff0c0218e431b800d0b8e14cc20e8163230e02141a040818002001c38c871b0d1e025431d80e101021b2c0ae800d1d3a44f447885c50312120c57684a30de104268238ef5212a144474940e39dca) (ReplayFast.packedGroup 6 0x22ac1a28b8a80b303a4016803d00b236fc0428d3880b3001c17f838f007a01641da80ef13f627e402083d080b301640168007011a018c59b8a951a12361c62e856b047d018e2b484c900d6097202cc007007a350c52e8cd301de15a40468c2f047e3482021c38f007a003401680431446016403a8b7c80b301d40314043805a0e3c01e804300b207d401fc03f00d10166021800d005a0e3c01e805911ae01a603a806e80b3176c01fc075007d010e016800d000e0bfc1c7803d144601641da80830116010c4c3804107a201b4232899e808317ec10a8040808701d4077804314b615ac0344059801a288c00385c7005a0bfc1c7803d077e0e44046808f00b201cc0b5800106fa333469b8c2b0ed215c43fc8afd102e061c40580ed037d023e03a80190ad61efc0348a5a811b0bfc1c783bf0bae00342e3851301aa2d5435f85ab0b5a459c45682b9032609144dd408988122cb2043c009174502162648cfe80930124264805a81070ed417f838f007a035420086bf147e0ae41e883950b05016602c8a8880872c140778aa2806f014c690400781d2001c0f3838f05f620dc0194007871e00f40068043006e29440fb8155000e206c040c02d010201d45d68a611b7d02060168b3700ea2c1201bc043001a020401b8a2319f902060068a230086231c01e80430102389c00680831b7e350c54a8a612382055440b8d49101623244d989a70bbd020e01e8043000e07740164007800e34da040c509166d01fe583894500e30e1c0dd8a74808700345118043001a288c03f88d300fe00f401684c900e101fe3f1803d005a1324003407380e62c0203ec31d02be17c203ac37d000101ce5968aad15de0c3c5954071922234e2037cd3b1a6d01b64d689af07a1016652c8a8b1486287c1878a4e80ab01cc67e4043806e21fa01ec0e905f600340ef85c714320154019815d00da00f41ad80591b8236fc67e8ba10efe01bc1da81ed043a1fe40aa8817103a202c49389b321de05ec0218d610aba01d41ef8d9480df01546e08dbf0efe33f42e38a1902ba00cc1c481ed07461db43fc8817103a202c42f892713660d1c02187a31ac20c1c6ca86cf09c60fdc25340598b8e286402a815d00b200242b5806f00e208fc0f64071822e361a036c00d0b8e286402a815d05f6077c016807100e601b41da81ed043a055403f87b1174a01f4597407f97462cb403ec7f921f60f02036c05505f6077c2e38a1902ba01c40398195071201b2039cd010f6233fa036c1ed035a000403687b1174a2cbc0b7839f0ff215c440b880b10be0a94877406d83da2e8c5ae87f9102e207445b885f124e01b2038c7bf0f7215a4004805b00de362c11f833880ab171c1d48941233a275c0b1805480df103c1c6406d9b8600cc6df8cff0ed200040f6811d068e0d24183832b06e60a143be878d0f461b3c165872901624272035ca5308d23082034cc2d1a3e08fc668406580ca2ec43dd8ba880cb1f043da8baa80c71efc5c0400993161efc004405f85d20d7a003c05f0f7e001a02fc39d1a8500de22287c1006d00fe2ed8d3b007e350a02dc0350f7e016601a87b51a15015e28684fa80ab152c3b88062806b00d468640498ee6075a021c76d07421a62020c6bd122d008e2678022807f1ed46a2403b889a112a01bc7c31a1100d63dc8d08805f269c6c3402b99b233b42598ce2804716d4059835e803706340f58a4680331efc58240078f8634fa002c0b3012d000e5b5813b1136228c06c88b5103a14fa000c0030466000c11b8019000a000c003806d0406000400d809d047200b4006821f04521cbc302860708f22bb4011802b0322058c56940238026012c2c7401b8036001400180070002137488d81df0419006e00c8005000e000c000802309ba049c00d402380da0ab488d80a705fa0404275801b8472087c39740198032000c003806d00360f8c00082290cbe087c43a8ae68037001c00c8123024e040c00088b1000a000c0368239001a008c114851b0cbe03242c0803510860be480f856d0732424200cc005000e000c00084dd223600cc10f8a54800f001c11b8002800f001c1198002801706541ba4007800e000c1018001003222c400d800b005e00fc0f6805700aa11e4257800d076a0f440e586390c6e1074281401b80020064458800700061a3c32d80370e2e1c6402a802f016e006c1148071019210e4489841514ca010c534403780de015423c80370d860fec31c8a11148900660038003040600040398041095e0574037802f14aa175c005803b072a1a540ce826f0e5e1af435f801900420f4475e8ae904520eac00685030cbe05dc2f7404180e6001c001800102ba01bc0208131091608b48b040438f7e29aa020c6e500ee080c35e83d1075212dc11684dc8037006c84a403b8caa08c411484dd00322b6201cc15b150d00de23c850a800f0c0401b8131000e00ec00182390e5e13f427b8237045a0004016800d008604d431188b1001616ec02080b50bfa18dc56890e90072105461a8c310f7e30ca01bc271000e00ec00182390e5e13f427b8237045a1bcc0818001001a146c02182a90c46002c01b4043800608dc1094041a06a017c848403b800e000c0008719046e16fa01cce811d5a0cbc74d4037806a210c17a8f411d2601640ec4035a24244b40728085063640d401a83c48037)) (q (ReplayFast.packedGroup 6 0x9c444440b584e22b0a059c271067502461388090815b09c40a340ab84e21d52054c2710cf9029e13884aa814b09c416e40a384e2265204fc2711fb102761388aa080a309c4028409b84e21aca04cc2711539025e1388bee812b09c4822409384e2449a047c27122b50236138910c811709c489e408984e20d92043c2710d91021613886ca810709c4136408184e209aa00fc27106e1006e0748081165236ec0018131003e0e040008a1d07162e7c69a801b189d020600f80811b76000c098838100010206001813106f20e2c00f8d350612313c1c9825506a621a442f8b29115e36e203bc37b070234fa00cc23d04860914006802d04e20d54000837b0702020400c8077010501ee03f83291ef20a04762407784e24114028855900ee48bc3bb828321510066138835500020e041bd88f1051a09d414785c7003215d468b8083208a014487680850ac601ec84084151d21021678d87771e31020e1aa8d39007e028c02280ef170502061388355000200b41bd83811a8501fe03f8ef304ea3ba203fc28d0502416a03bc07b00ee428203dc275051e420a03bc28320c501d60da8ac6805700ac7f48f9705163f22039c409142501c60018a550dba09aa002c00507a101be002814a80bf017c006406d910a454a02dc00317c9015602d805480d7182c2fe80030d9501a631b894680c7030c069800506ae43c202fc5c5016214d202cc2e51c62239c6f5405787160a9a024c0ab03dd00f601e85ce8087298c00640418776106201cce1f1c4216ba014c1ab0399009e1dd81cc804b14d4006401d804a007401384b9098635f2013c039004b133401284c1098a29ba012c4cd14da135c6b9401d9b26056c2678d74802b00b400181310c26081410082030c02081c00e8027008200541b1825b00520d0c19787591de2412200ac01d002a184c300800d0eb200940dc81b30a6501061d88014805308141008203040e0d8c12d83432012401c13b8ed2804f03a4052899e804b00540018131040a0804103834f04fa10fc19881b30a8500761dc80158c26080401380150c02081c016801d004a0ef446b8167008500760018131005a0814103801d06de00041c0837b136d00760168029008208141008003026245842b986010c1e1b2c3098609003a00041c0837b13d626dc06683a712662b5447a895901b60bac2078f20808300a40168003026200041c0837b13d626dc1d48a010f760c0c4fa40298766009600181310c1e081410086010ae61b140a686ca803f015c0748cb0802f0dec000400580b227ec002841b00b2183430886150c0e17fc48189f700b201dc00b83cb0c1a18440148615079200942ff801f067a27bc001813116fe2e542f48569132e24d402089cb0d9612bc52a85b501660364454805f0091016603b80170796183430880290c2a0f2401285ff003e01643df87bd06b2278c19e800302622dfc5ca85e9125e265c4e386cb14aa02cc35589af1152018a02cc0050c1a184430a86070bfe01644f9841b12050166001813100ee005c1e5860d0c2200a430a83c9004a17fc00f805913ce1ed44ff8b7f172a17a4498899713921b2c52a80b30d5622a44da80639dde09541e64059800a2cfc03b400581d2000c09886110bfe1d5c03b83c7002e0f2c30680290c2a0f240128607003e240c002806913f627dc4f0833d0f72018c5bf88990bd2035c36589cb126a270c52a80b3079e22a44858059009101a6001813100ee0f1c00b83cb0c1a0f2401285ff0f7e1ed44ee89f313fe2dfc44c8b951262270406b89c90d9602cc49d40058c0e185430885ff0c1a240c03b83cb0792279c4ec89ef00f6278c19e8b7f11322e5415e892f137e271c258800480c701dc1e48b951405016639382bc8093000c09880170bfe44f413e402f805e178a021c75f064d01064f784cf139500c60188fe91f6e16547e4403f809a15541138a62807b00f414a82931da100f676382991f4100d61dc8078805f037413a855a805700ac14382951fa500ae7c9828f1f4100664788168800f0584248822a80070e3c00382ff0006079c41b8019019603c451f817d001900661c7800705fe000c0f38837031e26842ec803d001a00b407485c700ba277c0df822301a205540b18019005602241df80ff10de00bc6df8cff1b8627ac3b388af06ae067c42f80f312420e6c6cb402f806a15ac0b6886b02fe201c405885b119a22bc017402b83ce20dc074803f005900661c78003000e0bfc0f381988007001c0208a5102aa0bfc1c780cb147e07c48b6803d000600343c181630032021c437802d005636fc4f7807119fd00ae4378035005a0204530807e803300b48b6803e800701045288155000e0bfc1c780cb147e07c48b6803d04be14941c8800d005a02342e381810f06058c0e081bb030e04ec0a1800101b22a6c25884fd000600640158bad15662ddc5c58b91170e05b47578153096500ae5ae81d1102e206442f889f00561d8404040199a862e0c5838d391a52345c2b482e72289000e1be84f506fa174400c8d251a22347422183ef0f261e6c0014019803215ac7224041807a010c020802d01d2021c024886f010a36fa024c5db10de012459b8dcb02e23422020c043000e0bfc1c7803d005a03a402c8a21175a256c5c1895915662e8c5bb856902da1eb4020839307a23abc1da8861011a) (ReplayFast.packedGroup 6 0xc0038015000200b41c081df06320efc0f8807b02aa02540068073001201540ae818316ba15740bf880714be07b200bc0030632023c00685c7031214d4068808a802b000c18c85ed1282152c3b890e909ca0032003c00f0006001c000801518f60dfc65a401587020dec69c4007800e000c01683810061001e007800700062b8c00b8b06800f00b40078001001e0054001837b00460074003805103e2014c52e4007801e0074001837b000e29740298037004e00ba003c00f003a000c0f880cd004e001a01bc00f06f6014c0138043000e130c26b84d308de34a468b804100ed009e007879d009202d2011c00306f600540e38019004e00f40f88a5d004600da01ec00f007a000a011c00306f62974174856b00e2008a00cc00f003100560078019001e0054001804f0096005c5b14027801e07942bb8047112e009a025c003002a012a027c0031706012e0f3800f007b00f405b81bc802b003c00a8003003a17240278c81170617640f3818f00ba018c1d5804b00a2078403e83611572200a027c00f0006005c016404b801e00742e485d903ce063c0f091528087003c028800708f20362020c71b038900fe00784dd08f215da01dc00f005d00d600780068053003c31b80950052137443b80610d2a021401a803f007601041b4800f00d2267439e91408083003c04a802909ba1a5431b85c9010900fe00780950052026c26e4035801e025401484dd0d2a18dc042803508ce14ac030887723ba019a01ac6950c6e0214040852d0a560242014c095116206a4012c00f0b09004e007801303ca0ef4007803d0027003c01a80a10606225c0238013017e0262009c00f060600d4025806d001e02840098029077e012c02781b1004900d600783030aed00c600780008057003c0de402986ce0c943058082804f01fc015400f8052009c001809d0772003c0184027800600d40d983bb0772009c29d403587760ee4013853b005200fc0064029801a000c02183bb0b8e009c01a81a70772010444280290a6500d61dd8034808706ac0d983b9004e01e40014035804e00d2018c01d02a20032014c3ff0061009e00183b900ae033c013838b156e08ba013c38b017200a40134009801228a2013c3bb004e0c640438042813f007423c85c10bcd001635d800480e30e041bd80708127225c02380be812302848c140898bf602a2043c5c916f6122203fc0a10126029c07c407b95e64502026c04d007101c66178a5d01b62e0a030c061015e0a341498e1480d72a643d080e902b901661818032803b01ec001809b0716016400e83bd076601140a480cb21d1016603d800300b20e2c04d406180c202ba02cc07b0d2a0074001802d001a171c0358087010a02c4074863b0c5e2a9c8748071018e0ed402c40718136000a02cc00308c201740388059000201543cb832b0f8a05e203dc01d013e022426e80910006025455480ad00fe028c03d80ab1d8501ee0018089003a027c26e8091012a2aa4056828d00f600b2056c09f0112007426e80910006025402281f50001028e04f8089003a13740488003012a01140fa80a304ea0002051c0a3013e022400e84dd01222aa4779801d0006022404f84dd012202540518ec51dea02ae194802c8147027c00e8003011213740488095008a07d414080008123022400e809f09ba0244001409f8112000c04f800f01230244006409f803a022400183bb00f102260018303010d01be1de83bb09b901866ee82871bb1016606a80028073022c0014021869a1c442dd401d800600e400e8305010d007600e845f0041007600180c3013e00e41de83b907660ba407085470b2617642e985510b3e16842ea80010176212c00e800b0e361c8c392802d00b210f41bd8c25184e30ac519884d0ace008a010c0030042028c01c83bd07720ecc0708061009606940da806f155e03248a98087010a1c6c3928637023e247c000802d0702022406b83351e3d018601c83bd07720ecc458806100720ee400180cb00420384056802d064a0c9a04fc249007303a401c81a90366000c00088b101a500e601c879d032a0e2c34a8003010a18dc04f406d864e00b201cc0e1007206bc0d0806d013f2b4c006406d807206840d88003035e117c44e9153015500e6001803901c216140d381b907fe01b404f4039807206e4299800c80732b44006401d8baa16842ce85d3003a15ec723803904f638ca018c637016247741b080ca805f00bc018408981120f5c51040d99f7a3f9413d8f9c81af3f1413d8fa481ab11843bb858a80430084009854080a303840288044805f00bc069c0d3051a0a1c13a8f9101c23b22069cfb3050209ec76580e11f2503462fe90e880e306543c583a9128217b41ba89d7004201c205dc1bf0382012c04c40198032000a01dc03b0005027e05580028113040c0db83d711b9011e0238e151c460a3c70d4047808e0a1c14a8e3a808f392c1458e3680232adc040400f8776025400780bb080e0032007c09f008e004400783190176166c2d585ad0112286c39d80cb0182120c56b84f709be068c07480fb03b60572044c0bb03462adc044853a819f0e2c05b4063831e018c0f740cb84e20e0a01fc271007d000e0018130819309c48d940c384e223fa033c27100cd00ee138803a818309c42a940bf84e2053a05dc2710aa902e61388558816f))) (q (q (ReplayFast.packedGroup 4 0x242b8840f02d643bc6e188071a920e940f6401b81d200040098031077a000c0218007032a00742e480270052012c3cb800b040a00641da800500d5004e009801981d2001c005800300660ea48ce910312821dc49008096802703a400381950016000400180190026004600880a10092008c2e38f46802300440014019803a22c4022400b8002000c0158019003600ac00e85c90032000c00580c1000e065419f80410f1600ca00dc09f00690066000802b00160ef4037801d08de11fc001803708be00fc0fa81e7034203e400380b30f16008400c801a80170004015801d029a001c01283b500de002c23e81a90f1a017c00e40258002000c01d83b3004900ee181801480570004001802d077a00aa00bcdbf081e2eb2000c0030002014c00b804d0bf6016c01d4017876a005a029c0e9002e014402c4001802e07f4000405181d20ea4003401781d2005c0004019881e019200bc0190006014400b835080a302840448080800308f4000400f801e024a023c00f008d00860078020809f003c036400b801e002a025c00f08c1012600780c6808b003c0f74043801e0792020c00f06ed00f60078524806f003c44e402f801e225a016c00f0aed009e00781c28047003c0224015801e0efa000c0070002003600783b5092e031a000c00f002e) (ReplayFast.packedGroup 2 0xc141ed801d007209142b74005800200f4074800d000d000600580050142004c0d88001077a000c004801d008e00bc00f400980160014458800b000a02840098001077a003c001400581d2000400980310032001c0ca81e7076a0ef400582050006010c00e80050b92009c0aa802900961e5c00d801700e6)) (q (ReplayFast.packedGroup 1 0x540288032800700040f880e9000e0f6c00e8003060a00f400280bd001200b4023802f00220294046836700ea013a004c001000a03140748007153e) (ReplayFast.packedGroup 0 0x10602000c074800103e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28387 : (runProg 6 (evenMask 217) (s28387,get4 s28387 0) p28387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 57] [40] 0 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u84 Z1444 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1456 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1457 84) 92) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7388 u16 16),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4730 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R Z5500 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R Z6252 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3639,Z7614,(R Z164 u20 20)⟩,⟨Z1103,(R Z4891 u124 124),Z1103,Z1103⟩,⟨Z1990,(R (R Z5606 u90 90) u126 126),Z1990,Z1990⟩,⟨(R Z2675 u124 124),Z6784,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z352 u87 87),Z3854,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u96 (R u84 Z1244 84) 96),(R Z5007 u76 76),(R u96 (R u84 Z1244 84) 96),(R u96 (R u84 Z1244 84) 96)⟩,⟨Z2096,(R Z5701 u91 91),Z2096,Z2096⟩,⟨Z2847,Z6990,Z2847,Z2847⟩⟩,⟨⟨(R Z589 u28 28),(R Z4448 u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1537,(R Z5265 u124 124),Z1537,Z1537⟩,⟨(R u45 Z2301 45),(R Z5830 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3115 45),Z7236,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7426,(R u65 Z28 65)⟩,⟨Z956,(R Z4782 u126 126),Z956,Z956⟩,⟨Z1866,(R (R (R Z5530 u87 87) u91 91) u126 126),Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z6328,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z7678,(R u65 Z226 65)⟩,⟨Z1127,(R (R Z4925 u76 76) u91 91),Z1127,Z1127⟩,⟨Z2032,(R (R Z5635 u90 90) u124 124),Z2032,Z2032⟩,⟨Z2734,Z6848,Z2734,Z2734⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5042 u76 76),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2177,(R Z5730 u126 126),Z2177,Z2177⟩,⟨Z2878,(R Z7056 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z699 78),(R Z4496 u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1590,(R Z5304 u124 124),Z1590,Z1590⟩,⟨(R u109 Z2321 109),(R Z5851 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R Z7303 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,Z7484,(R u1 Z45 1)⟩,⟨(R u84 Z1028 84),(R Z4832 u90 90),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1890,(R (R Z5569 u87 87) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2558 113),Z6525,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3735,Z7773,(R u78 Z281 78)⟩,⟨Z1150,(R (R Z4964 u76 76) u126 126),Z1150,Z1150⟩,⟨Z2057,(R (R Z5651 u90 90) u124 124),Z2057,Z2057⟩,⟨Z2779,Z6892,Z2779,Z2779⟩⟩,⟨⟨Z404,(R (R Z4111 u76 76) u124 124),Z404,Z404⟩,⟨(R Z1333 u28 28),Z5217,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2223 43),Z5749,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2930 113),Z7109,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4612 u124 124),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1678,(R (R Z5428 u87 87) u124 124),Z1678,Z1678⟩,⟨(R u109 Z2357 109),(R Z5867 u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3278 64),(R Z7328 u16 16),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,Z7572,(R u1 Z101 1)⟩,⟨Z1065,Z4868,Z1065,Z1065⟩,⟨Z1965,(R (R Z5586 u87 87) u126 126),Z1965,Z1965⟩,⟨Z2626,Z6736,Z2626,Z2626⟩⟩,⟨⟨Z314,Z3794,Z7801,Z314⟩,⟨Z1166,(R (R (R Z4988 u76 76) u90 90) u124 124),Z1166,Z1166⟩,⟨Z2079,(R (R Z5684 u91 91) u124 124),Z2079,Z2079⟩,⟨Z2818,Z6942,Z2818,Z2818⟩⟩,⟨⟨(R Z484 u14 14),Z4350,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1497,(R (R Z5244 u90 90) u124 124),Z1497,Z1497⟩,⟨(R u43 Z2244 43),(R Z5808 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7176 u16 16),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z775,(R Z4688 u126 126),Z775,Z775⟩,⟨Z1774,(R Z5462 u126 126),Z1774,Z1774⟩,⟨(R Z2482 u128 128),Z6066,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3359,(R Z7362 u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,Z7399,(R u1 Z9 1)⟩,⟨Z883,(R Z4740 u76 76),Z883,Z883⟩,⟨Z1841,(R Z5504 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2514 113),(R Z6265 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3651,Z7635,(R u84 Z179 84)⟩,⟨Z1107,(R Z4895 u124 124),Z1107,Z1107⟩,⟨Z1994,(R Z5621 u90 90),Z1994,Z1994⟩,⟨(R u49 Z2688 49),Z6806,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z357,Z3861,Z357,Z357⟩,⟨Z1255,(R Z5011 u76 76),Z1255,Z1255⟩,⟨Z2100,(R (R (R Z5705 u91 91) u124 124) u126 126),Z2100,Z2100⟩,⟨Z2852,Z7004,Z2852,Z2852⟩⟩,⟨⟨(R u45 Z631 45),(R Z4452 u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u96 Z1547 96),(R Z5289 u124 124),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 Z2308 45),(R Z5836 u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3145 109),Z7259,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7432,(R u65 Z32 65)⟩,⟨(R (R Z988 u87 87) u91 91),Z4808,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1876,(R Z5535 u87 87),Z1876,Z1876⟩,⟨(R u49 Z2530 49),Z6366,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,Z7683,(R u65 Z233 65)⟩,⟨Z1131,(R Z4930 u76 76),Z1131,Z1131⟩,⟨Z2044,(R Z5639 u90 90),Z2044,Z2044⟩,⟨Z2753,Z6852,Z2753,Z2753⟩⟩,⟨⟨Z384,(R Z3962 u124 124),Z384,Z384⟩,⟨Z1313,(R Z5047 u76 76),Z1313,Z1313⟩,⟨Z2198,(R Z5736 u126 126),Z2198,Z2198⟩,⟨(R Z2888 u128 128),(R Z7062 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4508 u91 91) u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u96 Z1602 96),(R Z5308 u126 126),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u109 Z2325 109),(R Z5855 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u128 128),(R Z7308 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,Z7510,(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R Z4836 u90 90) u126 126),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u109 Z1918 109),(R (R Z5574 u87 87) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2577 49),Z6582,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z286,Z3758,Z7778,Z286⟩,⟨Z1154,(R (R Z4974 u76 76) u87 87),Z1154,Z1154⟩,⟨Z2061,(R Z5656 u91 91),Z2061,Z2061⟩,⟨(R Z2784 u126 126),(R Z6919 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z429,(R Z4120 u76 76),Z429,Z429⟩,⟨(R Z1385 u28 28),(R Z5224 u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2228 107),Z5789,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2953,Z7137,Z2953,Z2953⟩⟩,⟨⟨(R Z746 u16 16),(R Z4640 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5438 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5871 u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3319,(R Z7334 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,Z7579,(R u65 Z118 65)⟩,⟨(R Z1090 u87 87),(R Z4873 u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1973,(R (R Z5592 u90 90) u91 91),Z1973,Z1973⟩,⟨Z2645,Z6755,Z2645,Z2645⟩⟩,⟨⟨Z328,Z3810,Z328,Z328⟩,⟨Z1201,(R (R Z4994 u76 76) u91 91),Z1201,Z1201⟩,⟨Z2084,(R Z5689 u91 91),Z2084,Z2084⟩,⟨(R Z2835 u87 87),Z6960,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z512,(R Z4362 u126 126),Z512,Z512⟩,⟨Z1506,(R Z5249 u91 91),Z1506,Z1506⟩,⟨(R u43 Z2248 43),(R Z5812 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),(R Z7184 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4701 u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1781,Z5477,Z1781,Z1781⟩,⟨(R Z2486 u128 128),Z6134,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3373,(R Z7366 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7414,(R u65 Z20 65)⟩,⟨(R Z907 u20 20),(R (R Z4749 u76 76) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1849,(R (R Z5515 u87 87) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2518 113),(R Z6288 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3656,Z7653,Z194⟩,⟨Z1111,(R Z4899 u126 126),Z1111,Z1111⟩,⟨Z2017,(R Z5626 u90 90),Z2017,Z2017⟩,⟨(R u113 Z2712 113),Z6814,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z365,Z3868,Z365,Z365⟩,⟨Z1270,(R Z5028 u76 76),Z1270,Z1270⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5720,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z2857 64),Z7014,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4460 u90 90) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R Z5296 u126 126),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R Z5841 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u126 126),(R Z7294 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z7442,(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R (R Z4814 u87 87) u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1881,(R Z5554 u87 87),Z1881,Z1881⟩,⟨(R u113 Z2550 113),Z6420,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z251,Z3715,Z7702,Z251⟩,⟨Z1140,(R (R Z4934 u76 76) u124 124),Z1140,Z1140⟩,⟨Z2049,(R Z5643 u90 90),Z2049,Z2049⟩,⟨Z2757,Z6861,Z2757,Z2757⟩⟩,⟨⟨Z391,(R Z4040 u124 124),Z391,Z391⟩,⟨Z1317,(R (R Z5051 u76 76) u124 124),Z1317,Z1317⟩,⟨Z2203,(R Z5741 u126 126),Z2203,Z2203⟩,⟨(R Z2892 u128 128),(R Z7066 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z712 78),Z4540,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R Z5312 u126 126),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨Z2329,Z5859,Z2329,Z2329⟩,⟨(R u64 Z3265 64),(R Z7318 u16 16),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7534,(R u65 Z69 65)⟩,⟨(R u84 Z1038 84),(R (R Z4846 u91 91) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1931 109),(R (R Z5578 u87 87) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3763,Z7783,(R u78 Z290 78)⟩,⟨Z1158,(R (R (R Z4979 u76 76) u90 90) u91 91),Z1158,Z1158⟩,⟨Z2065,(R (R Z5660 u91 91) u124 124),Z2065,Z2065⟩,⟨Z2795,(R Z6928 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z449 65),Z4232,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,(R (R Z5235 u90 90) u91 91),Z1477,Z1477⟩,⟨(R u107 Z2235 107),(R Z5794 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,Z7141,Z2965,Z2965⟩⟩,⟨⟨Z750,(R Z4662 u124 124),Z750,Z750⟩,⟨Z1748,(R Z5445 u91 91),Z1748,Z1748⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5994,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3326,(R Z7338 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3601,Z7597,(R u65 Z130 65)⟩,⟨Z1095,Z4879,Z1095,Z1095⟩,⟨Z1981,(R (R (R Z5596 u90 90) u91 91) u126 126),Z1981,Z1981⟩,⟨(R Z2653 u20 20),(R Z6767 u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z335,Z3818,Z335,Z335⟩,⟨Z1217,(R (R Z4998 u76 76) u91 91),Z1217,Z1217⟩,⟨Z2088,(R Z5693 u91 91),Z2088,Z2088⟩,⟨(R Z2839 u87 87),Z6969,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4404 u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1514,(R Z5253 u91 91),Z1514,Z1514⟩,⟨(R u43 Z2252 43),(R Z5816 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),Z7191,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u96 (R u78 Z817 78) 96),Z4708,(R u96 (R u78 Z817 78) 96),(R u96 (R u78 Z817 78) 96)⟩,⟨(R u43 Z1801 43),Z5489,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2495 49),(R Z6234 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3392,(R Z7371 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7419,(R u65 Z24 65)⟩,⟨(R Z934 u90 90),(R Z4772 u91 91),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1858,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1858,Z1858⟩,⟨Z2522,Z6308,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z207 1),Z3680,Z7657,(R u1 Z207 1)⟩,⟨Z1115,(R Z4903 u126 126),Z1115,Z1115⟩,⟨Z2022,(R (R Z5630 u90 90) u126 126),Z2022,Z2022⟩,⟨(R u113 Z2719 113),Z6827,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3878,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R Z5038 u76 76),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5724,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,Z7027,Z2869,Z2869⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4464 u90 90) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1586,(R Z5300 u124 124),Z1586,Z1586⟩,⟨(R u109 Z2316 109),(R Z5847 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3173 64),(R Z7299 u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7456,(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R Z4822 u87 87),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1886,(R Z5562 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2554 113),Z6460,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3721,Z7716,(R Z272 u14 14)⟩,⟨Z1145,(R Z4957 u76 76),Z1145,Z1145⟩,⟨Z2053,(R (R Z5647 u90 90) u124 124),Z2053,Z2053⟩,⟨Z2764,Z6870,Z2764,Z2764⟩⟩,⟨⟨Z397,(R Z4080 u76 76),Z397,Z397⟩,⟨Z1327,(R (R Z5055 u76 76) u124 124),Z1327,Z1327⟩,⟨(R u43 Z2212 43),(R Z5745 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2916,Z7091,Z2916,Z2916⟩⟩,⟨⟨(R u78 Z717 78),(R Z4548 u126 126),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z5424 u87 87),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u45 Z2334 45),(R Z5863 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3270 64),(R Z7324 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,Z7561,(R u1 Z89 1)⟩,⟨Z1051,Z4854,Z1051,Z1051⟩,⟨Z1955,(R (R Z5582 u87 87) u126 126),Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z6722,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3769,Z7788,Z300⟩,⟨Z1162,(R (R Z4984 u76 76) u90 90),Z1162,Z1162⟩,⟨Z2072,(R (R Z5678 u91 91) u126 126),Z2072,Z2072⟩,⟨Z2809,Z6935,Z2809,Z2809⟩⟩,⟨⟨Z469,(R Z4246 u126 126),Z469,Z469⟩,⟨Z1490,(R Z5240 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2240 107),(R Z5804 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7167,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z767,Z4676,Z767,Z767⟩,⟨Z1768,(R (R Z5452 u91 91) u126 126),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6042,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3339,(R Z7344 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z148,Z3632,Z7601,Z148⟩,⟨Z1099,(R Z4886 u124 124),Z1099,Z1099⟩,⟨Z1985,(R Z5602 u90 90),Z1985,Z1985⟩,⟨Z2666,(R Z6772 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z348,Z3835,Z348,Z348⟩,⟨(R (R Z1227 u20 20) u32 32),(R Z5003 u76 76),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2092,(R Z5697 u91 91),Z2092,Z2092⟩,⟨Z2843,Z6977,Z2843,Z2843⟩⟩,⟨⟨Z567,(R (R Z4414 u87 87) u126 126),Z567,Z567⟩,⟨Z1519,Z5259,Z1519,Z1519⟩,⟨(R u45 Z2297 45),(R Z5825 u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3064 64),Z7215,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4722 u124 124) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5496 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R Z6245 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3401,(R Z7379 u16 16),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R Z7389 u16 16),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R Z5501 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2511 113),(R Z6260 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3641,Z7623,(R Z165 u20 20)⟩,⟨Z1104,(R Z4892 u126 126),Z1104,Z1104⟩,⟨Z1991,(R Z5617 u90 90),Z1991,Z1991⟩,⟨Z2681,Z6787,Z2681,Z2681⟩⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,⟨(R u96 (R u84 Z1245 84) 96),(R Z5008 u76 76),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2097,(R (R Z5702 u91 91) u124 124),Z2097,Z2097⟩,⟨(R u64 Z2848 64),Z7001,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4449 u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1540 u14 14) u32 32),(R Z5266 u126 126),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u45 Z2304 45),Z5831,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 Z3117 45),Z7239,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7428,(R u65 Z29 65)⟩,⟨(R Z958 u20 20),(R Z4799 u87 87),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1870,(R (R Z5531 u87 87) u91 91),Z1870,Z1870⟩,⟨(R u49 Z2527 49),Z6334,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,Z7679,(R u65 Z227 65)⟩,⟨Z1128,(R Z4926 u76 76),Z1128,Z1128⟩,⟨Z2038,(R (R Z5636 u90 90) u126 126),Z2038,Z2038⟩,⟨Z2748,Z6849,Z2748,Z2748⟩⟩,⟨⟨Z381,Z3884,Z381,Z381⟩,⟨(R Z1305 u90 90),(R (R Z5044 u76 76) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2178,Z5732,Z2178,Z2178⟩,⟨Z2879,(R Z7059 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4502 u91 91) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1591,(R Z5305 u126 126),Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R Z5852 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,(R Z7304 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,Z7492,(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z4833 u90 90),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u45 Z1892 45),(R (R Z5570 u87 87) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2574,Z6527,Z2574,Z2574⟩⟩,⟨⟨(R u78 Z282 78),Z3739,Z7774,(R u78 Z282 78)⟩,⟨Z1151,(R Z4965 u76 76),Z1151,Z1151⟩,⟨Z2058,(R (R Z5652 u90 90) u126 126),Z2058,Z2058⟩,⟨(R Z2781 u126 126),Z6904,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z405,(R (R Z4112 u76 76) u124 124),Z405,Z405⟩,⟨Z1371,(R Z5219 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2225 43),(R (R Z5750 u124 124) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),Z7116,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4616 u126 126),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5429 u87 87) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5868 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3281 64),(R Z7329 u16 16),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,Z7573,(R u1 Z104 1)⟩,⟨Z1068,Z4869,Z1068,Z1068⟩,⟨Z1967,(R (R Z5589 u90 90) u91 91),Z1967,Z1967⟩,⟨Z2628,Z6739,Z2628,Z2628⟩⟩,⟨⟨Z315,Z3795,Z7813,Z315⟩,⟨Z1167,(R (R (R Z4989 u76 76) u90 90) u126 126),Z1167,Z1167⟩,⟨Z2081,(R (R Z5685 u91 91) u126 126),Z2081,Z2081⟩,⟨Z2819,Z6944,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z492 78),Z4352,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1499,(R (R Z5245 u90 90) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2245 43),(R Z5809 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R Z7177 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z776,Z4696,Z776,Z776⟩,⟨Z1778,Z5474,Z1778,Z1778⟩,⟨Z2483,Z6068,Z2483,Z2483⟩,⟨Z3363,(R Z7363 u16 16),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,Z7402,(R u1 Z11 1)⟩,⟨(R Z904 u20 20),(R Z4745 u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1843,(R (R Z5506 u124 124) u126 126),Z1843,Z1843⟩,⟨(R u113 Z2515 113),(R Z6267 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3652,Z7639,(R u84 Z183 84)⟩,⟨Z1108,(R Z4896 u126 126),Z1108,Z1108⟩,⟨Z1995,(R (R Z5622 u90 90) u124 124),Z1995,Z1995⟩,⟨(R u49 Z2694 49),Z6809,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z359,Z3863,Z359,Z359⟩,⟨Z1258,(R Z5021 u76 76),Z1258,Z1258⟩,⟨Z2101,(R (R Z5706 u91 91) u124 124),Z2101,Z2101⟩,⟨Z2853,Z7005,Z2853,Z2853⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4457 u90 90) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R Z5290 u126 126),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u45 Z2309 45),(R Z5837 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3147 109),Z7263,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7435,(R u65 Z34 65)⟩,⟨(R u84 Z1016 84),(R Z4810 u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1877,(R Z5537 u87 87),Z1877,Z1877⟩,⟨(R u49 Z2531 49),Z6368,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,Z7685,(R u65 Z237 65)⟩,⟨Z1137,(R Z4931 u76 76),Z1137,Z1137⟩,⟨Z2046,(R (R Z5640 u90 90) u124 124),Z2046,Z2046⟩,⟨Z2754,Z6853,Z2754,Z2754⟩⟩,⟨⟨Z386,Z3984,Z386,Z386⟩,⟨Z1314,(R (R Z5048 u76 76) u124 124),Z1314,Z1314⟩,⟨Z2200,Z5738,Z2200,Z2200⟩,⟨Z2889,(R Z7063 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z709 78),Z4520,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u96 Z1608 96),Z5309,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2326 109),Z5856,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3261 u128 128),(R Z7311 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,Z7531,(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z4837 u90 90),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u109 Z1924 109),(R (R Z5575 u87 87) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2578 49),Z6586,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3759,Z7779,(R u78 Z287 78)⟩,⟨Z1155,(R (R (R Z4976 u76 76) u87 87) u124 124),Z1155,Z1155⟩,⟨Z2062,(R Z5657 u91 91),Z2062,Z2062⟩,⟨(R Z2785 u126 126),(R Z6920 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1466,(R Z5230 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z5791,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,Z7138,Z2958,Z2958⟩⟩,⟨⟨(R Z747 u16 16),(R Z4644 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5439 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5872 u124 124) u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3320,(R Z7335 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z7580,(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),(R Z4874 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1975,(R (R Z5593 u90 90) u91 91),Z1975,Z1975⟩,⟨(R Z2650 u20 20),Z6758,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z330,Z3811,Z330,Z330⟩,⟨Z1204,(R (R Z4995 u76 76) u91 91),Z1204,Z1204⟩,⟨Z2085,(R (R Z5690 u91 91) u124 124),Z2085,Z2085⟩,⟨(R Z2836 u87 87),Z6962,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4364 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1507,(R Z5250 u91 91),Z1507,Z1507⟩,⟨(R u43 Z2249 43),Z5813,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3015 43),(R Z7186 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u96 Z811 96),(R Z4702 u126 126),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1782,(R Z5478 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2490 49),Z6140,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,(R Z7367 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7415,(R u65 Z21 65)⟩,⟨(R u84 Z921 84),(R Z4750 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1850,(R (R Z5516 u87 87) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6300,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,Z7654,(R u1 Z195 1)⟩,⟨Z1112,Z4900,Z1112,Z1112⟩,⟨Z2018,(R Z5627 u90 90),Z2018,Z2018⟩,⟨(R u113 Z2713 113),Z6820,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z3873,Z366,Z366⟩,⟨Z1275,(R Z5032 u76 76),Z1275,Z1275⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5721,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2858 64),Z7017,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4461 u90 90) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1583,Z5297,Z1583,Z1583⟩,⟨(R u109 Z2313 109),Z5843,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3162 64),(R Z7295 u16 16),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z7453,(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z4815 u87 87),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1882,(R (R Z5556 u87 87) u124 124),Z1882,Z1882⟩,⟨(R u113 Z2551 113),Z6428,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z3716,Z7703,Z263⟩,⟨Z1141,(R (R Z4935 u76 76) u126 126),Z1141,Z1141⟩,⟨Z2050,(R (R Z5644 u90 90) u124 124),Z2050,Z2050⟩,⟨Z2759,Z6863,Z2759,Z2759⟩⟩,⟨⟨Z392,(R Z4042 u126 126),Z392,Z392⟩,⟨Z1324,(R (R Z5052 u76 76) u126 126),Z1324,Z1324⟩,⟨Z2204,Z5742,Z2204,Z2204⟩,⟨Z2893,Z7073,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z714 78),(R Z4542 u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (R Z5418 u87 87) u90 90),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u45 Z2330 45),(R (R Z5860 u124 124) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3266 64),(R Z7320 u16 16),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7535,(R u65 Z70 65)⟩,⟨Z1042,(R (R Z4847 u91 91) u126 126),Z1042,Z1042⟩,⟨Z1939,(R (R Z5579 u87 87) u126 126),Z1939,Z1939⟩,⟨(R u113 Z2602 113),Z6596,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3764,Z7784,(R u78 Z291 78)⟩,⟨Z1159,(R (R Z4980 u76 76) u90 90),Z1159,Z1159⟩,⟨Z2067,(R (R Z5661 u91 91) u126 126),Z2067,Z2067⟩,⟨Z2797,Z6932,Z2797,Z2797⟩⟩,⟨⟨Z455,Z4236,Z455,Z455⟩,⟨Z1487,(R Z5236 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2236 107),Z5798,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2970,Z7142,Z2970,Z2970⟩⟩,⟨⟨Z752,(R Z4664 u124 124),Z752,Z752⟩,⟨Z1754,(R Z5448 u91 91),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6006,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3327,(R Z7339 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7598,Z139⟩,⟨Z1096,Z4883,Z1096,Z1096⟩,⟨Z1982,(R (R Z5597 u90 90) u91 91),Z1982,Z1982⟩,⟨(R Z2654 u20 20),(R Z6768 u16 16),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z341,Z3823,Z341,Z341⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R (R Z4999 u76 76) u91 91) u124 124),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2089,(R Z5694 u91 91),Z2089,Z2089⟩,⟨Z2840,Z6971,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z551 107),(R Z4408 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1515,(R Z5254 u91 91),Z1515,Z1515⟩,⟨(R u107 Z2269 107),Z5818,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),Z7193,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4712 u124 124),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u43 Z1804 43),(R Z5491 u124 124),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2499 49),(R Z6236 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3394,(R Z7372 u16 16),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7421,(R u65 Z25 65)⟩,⟨Z936,Z4773,Z936,Z936⟩,⟨Z1859,(R (R Z5520 u87 87) u90 90),Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z6314,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z218,Z3682,Z7658,Z218⟩,⟨Z1124,(R Z4922 u76 76),Z1124,Z1124⟩,⟨Z2025,(R Z5632 u90 90),Z2025,Z2025⟩,⟨(R u113 Z2720 113),Z6830,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3879,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1280,(R (R Z5039 u76 76) u124 124),Z1280,Z1280⟩,⟨Z2155,Z5726,Z2155,Z2155⟩,⟨Z2870,Z7032,Z2870,Z2870⟩⟩,⟨⟨(R u109 Z660 109),(R Z4466 u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1587,(R Z5301 u126 126),Z1587,Z1587⟩,⟨(R u109 Z2317 109),(R Z5848 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3174 64),(R Z7300 u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7457,(R u1 Z42 1)⟩,⟨(R u84 Z1025 84),(R (R Z4823 u87 87) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1887,(R (R Z5563 u87 87) u124 124),Z1887,Z1887⟩,⟨(R u113 Z2555 113),Z6478,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3722,Z7770,(R Z273 u14 14)⟩,⟨Z1146,(R Z4960 u76 76),Z1146,Z1146⟩,⟨Z2054,(R (R Z5648 u90 90) u126 126),Z2054,Z2054⟩,⟨Z2772,Z6871,Z2772,Z2772⟩⟩,⟨⟨Z400,(R Z4102 u76 76),Z400,Z400⟩,⟨(R Z1329 u28 28),(R (R Z5056 u76 76) u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u43 Z2214 43),Z5746,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),Z7093,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z718 78),Z4592,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R Z5425 u87 87),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u45 Z2335 45),(R Z5864 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3272 64),(R Z7325 u16 16),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,Z7567,(R u1 Z91 1)⟩,⟨Z1056,(R Z4856 u124 124),Z1056,Z1056⟩,⟨Z1956,(R Z5583 u87 87),Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z6725,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z3773,Z7791,Z308⟩,⟨Z1163,(R (R Z4985 u76 76) u90 90),Z1163,Z1163⟩,⟨Z2076,(R Z5679 u91 91),Z2076,Z2076⟩,⟨Z2810,Z6937,Z2810,Z2810⟩⟩,⟨⟨Z474,(R Z4248 u126 126),Z474,Z474⟩,⟨Z1492,(R Z5241 u90 90),Z1492,Z1492⟩,⟨(R u107 Z2241 107),(R Z5805 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7168,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z772,(R Z4682 u124 124),Z772,Z772⟩,⟨Z1769,(R Z5453 u91 91),Z1769,Z1769⟩,⟨Z2435,Z6044,Z2435,Z2435⟩,⟨Z3351,(R Z7345 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z150,Z3633,Z7602,Z150⟩,⟨Z1100,(R Z4887 u126 126),Z1100,Z1100⟩,⟨Z1986,(R Z5603 u90 90),Z1986,Z1986⟩,⟨(R u84 Z2667 84),(R Z6773 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z349 u87 87),Z3847,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u96 (R u84 Z1238 84) 96),(R Z5004 u76 76),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2093,(R Z5698 u91 91),Z2093,Z2093⟩,⟨Z2844,Z6978,Z2844,Z2844⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4416 u87 87) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1524,Z5262,Z1524,Z1524⟩,⟨(R u45 Z2298 45),(R Z5826 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3076 u28 28),Z7223,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4724 u124 124) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R Z5497 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),(R Z6246 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3403,(R Z7381 u16 16),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R Z7393 u16 16),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4738 u76 76) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,Z5502,Z1838,Z1838⟩,⟨(R u113 Z2512 113),(R Z6261 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3642,Z7628,(R u84 Z173 84)⟩,⟨Z1105,Z4893,Z1105,Z1105⟩,⟨Z1992,(R Z5619 u90 90),Z1992,Z1992⟩,⟨(R u49 Z2682 49),Z6797,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z3859,Z354,Z354⟩,⟨(R u96 Z1247 96),(R (R Z5009 u76 76) u124 124),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2098,(R (R Z5703 u91 91) u126 126),Z2098,Z2098⟩,⟨(R u64 Z2849 64),Z7002,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4450 u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1541 u32 32),Z5279,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u45 Z2305 45),(R Z5833 u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 Z3121 45),Z7246,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7429,(R u65 Z30 65)⟩,⟨(R Z959 u20 20),Z4805,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1874,(R Z5533 u87 87),Z1874,Z1874⟩,⟨(R u49 Z2528 49),Z6336,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3691,Z7680,(R u65 Z231 65)⟩,⟨Z1129,(R Z4928 u76 76),Z1129,Z1129⟩,⟨Z2041,(R Z5637 u90 90),Z2041,Z2041⟩,⟨Z2749,Z6850,Z2749,Z2749⟩⟩,⟨⟨Z382,Z3885,Z382,Z382⟩,⟨(R Z1306 u91 91),(R (R Z5045 u76 76) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2179,Z5733,Z2179,Z2179⟩,⟨Z2882,(R Z7060 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4504 u91 91) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1592,Z5306,Z1592,Z1592⟩,⟨(R u109 Z2323 109),Z5853,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3252,(R Z7305 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3548,Z7499,(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z4834 u90 90),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u45 Z1898 45),(R Z5571 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2575,Z6528,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z284 78),Z3741,Z7776,(R u78 Z284 78)⟩,⟨Z1152,(R (R (R Z4966 u76 76) u87 87) u90 90),Z1152,Z1152⟩,⟨Z2059,(R Z5654 u91 91),Z2059,Z2059⟩,⟨(R Z2782 u126 126),Z6905,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z406,(R (R Z4116 u76 76) u126 126),Z406,Z406⟩,⟨(R Z1381 u28 28),(R Z5220 u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2226 107),(R Z5751 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),Z7119,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z723 78),Z4624,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5430 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z5869 u124 124) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3317,(R Z7330 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7574,(R u65 Z115 65)⟩,⟨Z1076,Z4871,Z1076,Z1076⟩,⟨Z1969,(R (R Z5590 u90 90) u91 91),Z1969,Z1969⟩,⟨Z2636,Z6740,Z2636,Z2636⟩⟩,⟨⟨Z320,Z3799,Z7823,Z320⟩,⟨Z1168,(R (R Z4990 u76 76) u90 90),Z1168,Z1168⟩,⟨Z2082,(R Z5686 u91 91),Z2082,Z2082⟩,⟨Z2821,Z6950,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z503 78),(R Z4358 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1500,(R Z5246 u90 90),Z1500,Z1500⟩,⟨(R u43 Z2246 43),Z5810,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3002 43),(R Z7179 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4698 u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1779,Z5475,Z1779,Z1779⟩,⟨(R Z2484 u128 128),(R Z6108 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3366,(R Z7364 u16 16),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z7411,(R u1 Z18 1)⟩,⟨(R Z905 u20 20),(R Z4746 u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1844,(R Z5507 u124 124),Z1844,Z1844⟩,⟨(R u113 Z2516 113),(R Z6278 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3653,Z7641,(R u84 Z186 84)⟩,⟨Z1109,Z4897,Z1109,Z1109⟩,⟨Z1996,(R (R Z5623 u90 90) u126 126),Z1996,Z1996⟩,⟨(R u49 Z2700 49),Z6810,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z360,Z3864,Z360,Z360⟩,⟨Z1261,(R Z5025 u76 76),Z1261,Z1261⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5707 u91 91) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2854 64),Z7006,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4458 u90 90) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u78 Z1553 78),Z5291,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2310 45),Z5839,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),Z7270,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7436,Z35⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z4811 u126 126),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1879,(R (R Z5539 u87 87) u124 124),Z1879,Z1879⟩,⟨(R u49 Z2532 49),Z6404,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,Z7697,(R u65 Z239 65)⟩,⟨Z1138,(R Z4932 u76 76),Z1138,Z1138⟩,⟨Z2047,(R (R Z5641 u90 90) u126 126),Z2047,Z2047⟩,⟨Z2755,Z6854,Z2755,Z2755⟩⟩,⟨⟨Z389,Z4008,Z389,Z389⟩,⟨Z1315,(R (R Z5049 u76 76) u126 126),Z1315,Z1315⟩,⟨Z2201,Z5739,Z2201,Z2201⟩,⟨(R Z2890 u128 128),(R Z7064 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z710 78),Z4534,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1614,(R (R Z5310 u124 124) u126 126),Z1614,Z1614⟩,⟨(R u109 Z2327 109),(R Z5857 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3262 u128 128),(R Z7312 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,Z7532,(R u65 Z67 65)⟩,⟨(R u84 Z1034 84),(R Z4843 u91 91),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1925 109),(R Z5576 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3760,Z7780,(R u78 Z288 78)⟩,⟨Z1156,(R (R (R Z4977 u76 76) u87 87) u126 126),Z1156,Z1156⟩,⟨Z2063,(R Z5658 u91 91),Z2063,Z2063⟩,⟨(R Z2786 u126 126),(R Z6923 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R (R Z5232 u87 87) u124 124),Z1468,Z1468⟩,⟨(R u107 Z2230 107),Z5792,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2959,Z7139,Z2959,Z2959⟩⟩,⟨⟨(R Z748 u16 16),Z4652,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R (R Z5440 u90 90) u124 124),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5965 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3322,(R Z7336 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7584,(R u65 Z126 65)⟩,⟨Z1093,Z4876,Z1093,Z1093⟩,⟨Z1976,(R (R Z5594 u90 90) u91 91),Z1976,Z1976⟩,⟨(R Z2651 u20 20),(R Z6764 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z331,Z3813,Z331,Z331⟩,⟨Z1205,(R (R Z4996 u76 76) u91 91),Z1205,Z1205⟩,⟨Z2086,(R (R Z5691 u91 91) u126 126),Z2086,Z2086⟩,⟨(R Z2837 u87 87),Z6963,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4394 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1510,(R Z5251 u91 91),Z1510,Z1510⟩,⟨(R u43 Z2250 43),(R (R Z5814 u124 124) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3018 43),Z7189,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z812,(R Z4703 u126 126),Z812,Z812⟩,⟨Z1784,(R Z5479 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2491 49),Z6160,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3380,(R Z7368 u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7417,(R u65 Z22 65)⟩,⟨(R u84 Z922 84),(R Z4770 u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1853,(R (R Z5517 u87 87) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2520 113),Z6302,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,Z7655,(R u1 Z200 1)⟩,⟨Z1113,(R (R Z4901 u124 124) u126 126),Z1113,Z1113⟩,⟨Z2020,(R Z5628 u90 90),Z2020,Z2020⟩,⟨(R u113 Z2714 113),Z6821,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,Z3875,Z369,Z369⟩,⟨Z1276,(R (R Z5034 u76 76) u126 126),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5722 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2860 64),Z7018,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4462 u90 90) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,Z5298,Z1584,Z1584⟩,⟨(R u109 Z2314 109),(R Z5844 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),(R Z7296 u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7454,(R u1 Z39 1)⟩,⟨(R u84 Z1022 84),(R Z4820 u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1884,(R (R Z5557 u87 87) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z270,Z3718,Z7708,Z270⟩,⟨Z1142,(R (R Z4952 u76 76) u87 87),Z1142,Z1142⟩,⟨Z2051,(R (R Z5645 u90 90) u126 126),Z2051,Z2051⟩,⟨Z2760,Z6867,Z2760,Z2760⟩⟩,⟨⟨Z394,(R Z4044 u126 126),Z394,Z394⟩,⟨Z1325,(R Z5053 u76 76),Z1325,Z1325⟩,⟨Z2206,Z5743,Z2206,Z2206⟩,⟨(R u49 Z2895 49),Z7080,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4544 u124 124),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R Z5422 u87 87),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u45 Z2331 45),(R Z5861 u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3267 64),(R Z7321 u16 16),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,Z7536,(R u65 Z71 65)⟩,⟨Z1044,(R Z4848 u91 91),Z1044,Z1044⟩,⟨Z1943,(R Z5580 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6620,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3765,Z7785,(R u78 Z293 78)⟩,⟨Z1160,(R (R Z4982 u76 76) u90 90),Z1160,Z1160⟩,⟨Z2068,(R Z5674 u91 91),Z2068,Z2068⟩,⟨Z2807,Z6933,Z2807,Z2807⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨Z1488,(R Z5238 u90 90),Z1488,Z1488⟩,⟨(R u107 Z2238 107),(R Z5799 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2971,Z7143,Z2971,Z2971⟩⟩,⟨⟨Z758,(R Z4668 u126 126),Z758,Z758⟩,⟨Z1755,(R Z5449 u91 91),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6008,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3328,(R Z7340 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7599,Z141⟩,⟨Z1097,Z4884,Z1097,Z1097⟩,⟨Z1983,(R Z5599 u90 90),Z1983,Z1983⟩,⟨(R u84 Z2661 84),(R Z6770 u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z344,Z3825,Z344,Z344⟩,⟨(R Z1224 u20 20),(R (R (R Z5000 u76 76) u91 91) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2090,(R (R Z5695 u91 91) u124 124),Z2090,Z2090⟩,⟨Z2841,Z6973,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4410 u87 87) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1516,(R (R Z5255 u91 91) u124 124),Z1516,Z1516⟩,⟨(R u107 Z2270 107),Z5819,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7198,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u96 (R u78 Z819 78) 96),(R Z4714 u126 126),(R u96 (R u78 Z819 78) 96),(R u96 (R u78 Z819 78) 96)⟩,⟨Z1807,(R Z5492 u126 126),Z1807,Z1807⟩,⟨(R u49 Z2500 49),(R Z6242 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3395,(R Z7374 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7423,(R u65 Z26 65)⟩,⟨Z953,Z4778,Z953,Z953⟩,⟨Z1862,(R (R Z5526 u87 87) u91 91),Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z6316,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,Z7665,(R u65 Z221 65)⟩,⟨Z1125,(R (R Z4923 u76 76) u87 87),Z1125,Z1125⟩,⟨Z2026,(R Z5633 u90 90),Z2026,Z2026⟩,⟨(R u113 Z2725 113),Z6833,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3880,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z5040 u76 76) u126 126),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2175,Z5727,Z2175,Z2175⟩,⟨Z2872,Z7044,Z2872,Z2872⟩⟩,⟨⟨(R u109 Z663 109),(R Z4468 u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,Z5302,Z1588,Z1588⟩,⟨(R u109 Z2319 109),Z5849,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3176,(R Z7301 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z7458,(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R Z4824 u87 87) u126 126),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1888,(R (R Z5564 u87 87) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2556 113),Z6480,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3724,Z7771,(R u78 Z275 78)⟩,⟨Z1147,(R Z4961 u76 76),Z1147,Z1147⟩,⟨Z2055,(R Z5649 u90 90),Z2055,Z2055⟩,⟨Z2773,Z6872,Z2773,Z2773⟩⟩,⟨⟨Z402,(R Z4104 u76 76),Z402,Z402⟩,⟨(R Z1330 u28 28),(R Z5208 u87 87),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2216 43),(R Z5747 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),Z7098,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z719 78),Z4596,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R Z5426 u87 87),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R u45 Z2337 45),Z5865,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3275 64),(R Z7326 u16 16),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,Z7569,(R u1 Z92 1)⟩,⟨Z1063,(R Z4857 u126 126),Z1063,Z1063⟩,⟨Z1962,(R (R (R Z5584 u87 87) u124 124) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2616 113),(R Z6732 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z3774,Z7792,Z309⟩,⟨Z1164,(R (R Z4986 u76 76) u90 90),Z1164,Z1164⟩,⟨Z2077,(R Z5682 u91 91),Z2077,Z2077⟩,⟨Z2815,Z6938,Z2815,Z2815⟩⟩,⟨⟨Z475,Z4252,Z475,Z475⟩,⟨Z1494,(R Z5242 u90 90),Z1494,Z1494⟩,⟨Z2242,Z5806,Z2242,Z2242⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7173 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z773,(R Z4684 u124 124),Z773,Z773⟩,⟨Z1771,Z5459,Z1771,Z1771⟩,⟨(R Z2457 u16 16),Z6054,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3353,(R Z7349 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z152,Z3635,Z7603,Z152⟩,⟨Z1101,Z4889,Z1101,Z1101⟩,⟨Z1988,(R Z5604 u90 90),Z1988,Z1988⟩,⟨(R u84 Z2670 84),(R Z6775 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z350 u87 87),Z3848,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u96 Z1241 96),(R Z5005 u76 76),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2094,(R (R Z5699 u91 91) u124 124),Z2094,Z2094⟩,⟨(R u64 Z2845 64),Z6980,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4418 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1526,Z5263,Z1526,Z1526⟩,⟨(R u45 Z2299 45),Z5828,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z7229,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4726 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),Z5498,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),(R Z6247 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,(R Z7384 u16 16),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7398,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4739 u76 76) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1840,(R Z5503 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2513 113),(R Z6263 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3649,Z7634,(R u84 Z177 84)⟩,⟨Z1106,Z4894,Z1106,Z1106⟩,⟨Z1993,(R Z5620 u90 90),Z1993,Z1993⟩,⟨(R u49 Z2687 49),Z6800,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z356,Z3860,Z356,Z356⟩,⟨Z1254,(R (R Z5010 u76 76) u126 126),Z1254,Z1254⟩,⟨Z2099,(R Z5704 u91 91),Z2099,Z2099⟩,⟨(R u64 Z2851 64),Z7003,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z618,(R Z4451 u90 90),Z618,Z618⟩,⟨(R (R Z1543 u14 14) u32 32),(R Z5283 u126 126),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u45 Z2306 45),(R (R Z5835 u124 124) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3143 109),Z7258,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7430,(R u65 Z31 65)⟩,⟨(R Z960 u20 20),Z4807,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1875,(R Z5534 u87 87),Z1875,Z1875⟩,⟨(R u49 Z2529 49),Z6344,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,Z7682,(R u65 Z232 65)⟩,⟨Z1130,(R Z4929 u76 76),Z1130,Z1130⟩,⟨Z2043,(R Z5638 u90 90),Z2043,Z2043⟩,⟨Z2750,Z6851,Z2750,Z2750⟩⟩,⟨⟨Z383,Z3886,Z383,Z383⟩,⟨Z1312,(R Z5046 u76 76),Z1312,Z1312⟩,⟨Z2197,(R Z5735 u124 124),Z2197,Z2197⟩,⟨Z2885,(R Z7061 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4506 u91 91) u126 126),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u96 Z1601 96),(R Z5307 u124 124),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u109 Z2324 109),(R Z5854 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u128 128),(R Z7307 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,Z7503,(R u65 Z64 65)⟩,⟨(R u84 Z1031 84),(R (R Z4835 u90 90) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1899 45),(R Z5572 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2576 49),Z6580,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3756,Z7777,Z285⟩,⟨Z1153,(R (R (R Z4967 u76 76) u87 87) u91 91),Z1153,Z1153⟩,⟨Z2060,(R Z5655 u91 91),Z2060,Z2060⟩,⟨Z2783,(R Z6917 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z414 1),(R Z4118 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1383 u28 28),(R (R Z5222 u87 87) u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2227 107),(R Z5752 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,Z7126,Z2942,Z2942⟩⟩,⟨⟨Z724,Z4632,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5435 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5870 u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3318,(R Z7332 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7576,(R u65 Z117 65)⟩,⟨(R Z1089 u87 87),Z4872,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1972,(R (R Z5591 u90 90) u91 91),Z1972,Z1972⟩,⟨Z2642,Z6742,Z2642,Z2642⟩⟩,⟨⟨Z323,Z3800,Z323,Z323⟩,⟨Z1172,(R (R Z4991 u76 76) u91 91),Z1172,Z1172⟩,⟨Z2083,(R Z5687 u91 91),Z2083,Z2083⟩,⟨Z2834,Z6959,Z2834,Z2834⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4360 u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1503,(R Z5247 u91 91),Z1503,Z1503⟩,⟨(R u43 Z2247 43),(R Z5811 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),(R Z7180 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u96 (R u78 Z806 78) 96),(R Z4700 u124 124),(R u96 (R u78 Z806 78) 96),(R u96 (R u78 Z806 78) 96)⟩,⟨Z1780,Z5476,Z1780,Z1780⟩,⟨(R Z2485 u128 128),Z6120,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3372,(R Z7365 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7412,(R u65 Z19 65)⟩,⟨(R Z906 u20 20),(R (R Z4748 u76 76) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1847,(R Z5508 u126 126),Z1847,Z1847⟩,⟨(R u113 Z2517 113),(R Z6280 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3654,Z7652,(R Z189 u76 76)⟩,⟨Z1110,(R Z4898 u124 124),Z1110,Z1110⟩,⟨Z2006,(R Z5624 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,Z3866,Z363,Z363⟩,⟨Z1267,(R (R Z5027 u76 76) u126 126),Z1267,Z1267⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5719,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 Z2855 64),Z7007,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4459 u90 90) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R Z5295 u124 124),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u45 Z2311 45),(R Z5840 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),(R Z7293 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z7440,(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),(R (R Z4813 u87 87) u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1880,(R (R Z5540 u87 87) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2549 113),Z6416,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3713,Z7701,Z247⟩,⟨Z1139,(R Z4933 u76 76),Z1139,Z1139⟩,⟨Z2048,(R Z5642 u90 90),Z2048,Z2048⟩,⟨Z2756,Z6857,Z2756,Z2756⟩⟩,⟨⟨Z390,Z4032,Z390,Z390⟩,⟨Z1316,(R Z5050 u76 76),Z1316,Z1316⟩,⟨Z2202,(R Z5740 u124 124),Z2202,Z2202⟩,⟨(R Z2891 u128 128),(R Z7065 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u78 Z711 78),Z4536,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R (R Z1624 u87 87) u91 91),(R Z5311 u124 124),(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,⟨(R u109 Z2328 109),(R Z5858 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(R Z7317 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,Z7533,(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z4844 u91 91),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u109 Z1930 109),(R Z5577 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),Z6590,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z3762,Z7782,Z289⟩,⟨Z1157,(R (R Z4978 u76 76) u87 87),Z1157,Z1157⟩,⟨Z2064,(R Z5659 u91 91),Z2064,Z2064⟩,⟨Z2787,(R Z6924 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4224,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R (R Z5233 u87 87) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2233 107),(R Z5793 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,Z7140,Z2962,Z2962⟩⟩,⟨⟨(R Z749 u16 16),Z4656,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,(R (R Z5441 u90 90) u126 126),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5967 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3325,(R Z7337 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,Z7586,(R u65 Z127 65)⟩,⟨(R Z1094 u87 87),Z4878,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1979,(R (R (R Z5595 u90 90) u91 91) u124 124),Z1979,Z1979⟩,⟨(R Z2652 u20 20),(R Z6766 u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z333,Z3817,Z333,Z333⟩,⟨Z1211,(R (R Z4997 u76 76) u91 91),Z1211,Z1211⟩,⟨Z2087,(R Z5692 u91 91),Z2087,Z2087⟩,⟨(R Z2838 u87 87),Z6967,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4402 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1513,(R Z5252 u91 91),Z1513,Z1513⟩,⟨(R u43 Z2251 43),(R Z5815 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3019 43),Z7190,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u96 Z813 96),(R Z4704 u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u43 Z1789 43),(R Z5486 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2492 49),Z6227,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3382,(R Z7370 u16 16),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7418,(R u65 Z23 65)⟩,⟨(R u84 Z925 84),(R Z4771 u90 90),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1856,(R (R (R Z5518 u87 87) u90 90) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2521 113),Z6304,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3675,Z7656,(R u1 Z206 1)⟩,⟨Z1114,(R Z4902 u124 124),Z1114,Z1114⟩,⟨Z2021,(R (R Z5629 u90 90) u124 124),Z2021,Z2021⟩,⟨(R u113 Z2718 113),Z6823,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,Z3876,Z372,Z372⟩,⟨Z1278,(R Z5035 u76 76),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5723 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z7020,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4463 u90 90) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,Z5299,Z1585,Z1585⟩,⟨(R u109 Z2315 109),(R Z5845 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3171 64),(R Z7298 u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7455,(R u1 Z40 1)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z4821 u87 87),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1885,(R Z5558 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2553 113),Z6458,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3719,Z7710,(R Z271 u14 14)⟩,⟨Z1143,(R (R Z4954 u76 76) u91 91),Z1143,Z1143⟩,⟨Z2052,(R Z5646 u90 90),Z2052,Z2052⟩,⟨Z2763,Z6869,Z2763,Z2763⟩⟩,⟨⟨Z395,(R Z4056 u76 76),Z395,Z395⟩,⟨Z1326,(R (R (R Z5054 u76 76) u124 124) u126 126),Z1326,Z1326⟩,⟨(R u43 Z2211 43),(R Z5744 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u49 Z2902 49),Z7086,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4546 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u96 Z1659 96),(R Z5423 u87 87),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u45 Z2332 45),(R Z5862 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3269 64),(R Z7323 u16 16),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z7537,Z88⟩,⟨Z1045,Z4853,Z1045,Z1045⟩,⟨Z1949,(R (R Z5581 u87 87) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2612 113),(R Z6715 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z3767,Z7787,Z296⟩,⟨Z1161,(R (R Z4983 u76 76) u90 90),Z1161,Z1161⟩,⟨Z2069,(R (R Z5677 u91 91) u124 124),Z2069,Z2069⟩,⟨Z2808,Z6934,Z2808,Z2808⟩⟩,⟨⟨Z463,(R Z4244 u124 124),Z463,Z463⟩,⟨Z1489,(R Z5239 u90 90),Z1489,Z1489⟩,⟨(R u107 Z2239 107),(R Z5800 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7150,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z764,Z4674,Z764,Z764⟩,⟨Z1756,(R (R Z5451 u91 91) u124 124),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6023,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3337,(R Z7341 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7600,Z146⟩,⟨Z1098,Z4885,Z1098,Z1098⟩,⟨Z1984,(R Z5601 u90 90),Z1984,Z1984⟩,⟨(R u84 Z2664 84),(R Z6771 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z347 u87 87),Z3830,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R Z5001 u76 76) u91 91),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2091,(R (R Z5696 u91 91) u126 126),Z2091,Z2091⟩,⟨(R u64 Z2842 64),Z6974,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4412 u87 87) u124 124),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1517,(R (R Z5256 u91 91) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2273 107),Z5824,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3063 64),Z7200,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u96 Z823 96),(R Z4716 u126 126),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u107 Z1815 107),Z5494,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),(R Z6244 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R Z7375 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z7425,(R u65 Z27 65)⟩,⟨Z954,Z4779,Z954,Z954⟩,⟨Z1863,(R (R (R Z5529 u87 87) u91 91) u124 124),Z1863,Z1863⟩,⟨(R u49 Z2525 49),Z6326,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,Z7671,(R u65 Z225 65)⟩,⟨Z1126,(R (R Z4924 u76 76) u90 90),Z1126,Z1126⟩,⟨Z2029,(R Z5634 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2726 113),Z6837,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3881,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5041 u76 76),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2176,(R Z5729 u124 124),Z2176,Z2176⟩,⟨Z2876,(R Z7053 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u109 Z664 109),(R Z4494 u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1589,Z5303,Z1589,Z1589⟩,⟨(R u109 Z2320 109),(R (R Z5850 u124 124) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,(R Z7302 u16 16),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,Z7459,(R u1 Z44 1)⟩,⟨(R u84 Z1027 84),(R Z4827 u90 90),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1889,(R Z5565 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2557 113),Z6500,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,Z3733,Z7772,Z277⟩,⟨Z1149,(R (R Z4963 u76 76) u124 124),Z1149,Z1149⟩,⟨Z2056,(R (R (R Z5650 u90 90) u124 124) u126 126),Z2056,Z2056⟩,⟨Z2776,(R Z6885 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z403,(R (R Z4109 u76 76) u124 124),Z403,Z403⟩,⟨(R Z1331 u28 28),(R Z5210 u91 91),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u43 Z2218 43),(R Z5748 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2928 113),Z7105,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z720 78),Z4604,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z5427 u87 87),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u109 Z2356 109),(R (R Z5866 u124 124) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3276 64),(R Z7327 u16 16),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7570,(R u1 Z100 1)⟩,⟨Z1064,Z4858,Z1064,Z1064⟩,⟨Z1964,(R (R Z5585 u87 87) u124 124),Z1964,Z1964⟩,⟨(R u113 Z2617 113),Z6735,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z3793,Z7794,Z310⟩,⟨Z1165,(R (R Z4987 u76 76) u90 90),Z1165,Z1165⟩,⟨Z2078,(R Z5683 u91 91),Z2078,Z2078⟩,⟨Z2816,Z6941,Z2816,Z2816⟩⟩,⟨⟨Z479,Z4338,Z479,Z479⟩,⟨Z1496,(R Z5243 u90 90),Z1496,Z1496⟩,⟨(R u43 Z2243 43),Z5807,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7175 u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z774,(R Z4686 u126 126),Z774,Z774⟩,⟨Z1772,(R Z5461 u124 124),Z1772,Z1772⟩,⟨Z2479,Z6056,Z2479,Z2479⟩,⟨Z3357,(R Z7351 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3637,Z7610,Z159⟩,⟨Z1102,Z4890,Z1102,Z1102⟩,⟨Z1989,(R (R Z5605 u90 90) u124 124),Z1989,Z1989⟩,⟨(R u84 Z2673 84),(R Z6777 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z351 u87 87),Z3849,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u96 Z1242 96),(R Z5006 u76 76),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2095,(R (R Z5700 u91 91) u126 126),Z2095,Z2095⟩,⟨Z2846,Z6984,Z2846,Z2846⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4420 u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1528,Z5264,Z1528,Z1528⟩,⟨(R u45 Z2300 45),(R Z5829 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3108 45),Z7234,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4728 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),Z5499,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),(R Z6248 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3415,(R Z7385 u16 16),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28387 ok28387)
