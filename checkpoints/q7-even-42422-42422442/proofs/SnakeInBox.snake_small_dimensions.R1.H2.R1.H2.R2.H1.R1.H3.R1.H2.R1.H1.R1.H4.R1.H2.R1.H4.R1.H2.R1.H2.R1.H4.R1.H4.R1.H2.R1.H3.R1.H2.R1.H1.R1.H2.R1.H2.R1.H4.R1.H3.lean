import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s31792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 134151156957240) (lf 57349)) (node (lf 96218610196615) (lf 116553870278672) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356146207) (lf 819747495990444072) (lf 35738356146207) (lf 35738356146207)) (node (lf 69826438291535) (lf 1044951123436044330) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 40134926082057) (lf 105564055535644) (lf 129749620293680) (lf 40134926082057)) (node (lf 33538124898317) (lf 6715425574329711493144) (lf 33538124898317) (lf 33538124898317)) (node (lf 12101532535098123534404) (lf 9371900847131911159852) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528306077753) (lf 87970057420808) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224988445433233416) (lf 864791188510081078) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737416572945) (lf 94563234840604) (lf 35737416572945) (lf 35737416572945)) (node (lf 761939) (lf 1144014369366589494) (lf 761939) (lf 761939)) (node (lf 3522833) (lf 6936714439023520940044) (lf 3522833) (lf 3522833))) (node (node (lf 1946378259) (lf 136347495137296) (lf 1946378259) (lf 1946378259)) (node (lf 34638307680295) (lf 7822194193255813709854) (lf 34638307680295) (lf 34638307680295)) (node (lf 7852564517) (lf 116007872430092) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 846764700808478740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 107212584452112) (lf 8707628904894762926116) (lf 1204363)) (node (lf 57727112241189) (lf 810731499300290584) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117023) (lf 1144006672785178664) (lf 140200686117023) (lf 140200686117023)) (node (lf 15973843176) (lf 1098994319501459506) (lf 15973843176) (lf 15973843176))) (node (node (lf 2885787659) (lf 878296495940796446) (lf 882808885621522488) (lf 2885787659)) (node (lf 130304812884139) (lf 864774696439644184) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339913230) (lf 95662746697774) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2056435) (lf 765686706665242632) (lf 2056435) (lf 2056435))) (node (node (lf 46732801187861) (lf 1116999922857476160) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 98961147199516) (lf 12282388627) (lf 12282388627)) (node (lf 1663131) (lf 9150539929242110165056) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 76969572433932) (lf 3408159) (lf 3408159))) (node (node (lf 10551960965571011592206) (lf 864783491727163408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524816023607) (lf 9371756724247253647390) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040927463) (lf 116009215361044) (lf 16040927463) (lf 16040927463)) (node (lf 3539273) (lf 1098959680723877908) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630814725) (lf 136352529055760) (lf 8560136017098110894116) (lf 4630814725)) (node (lf 57728185999369) (lf 711652309242986520) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592305) (lf 810742495758942252) (lf 4362592305) (lf 4362592305)) (node (lf 136905641320661) (lf 1044951125180874820) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 42333143965709) (lf 878296496611885096) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 9150539907251877609496) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 864790089602433076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 115457101795695841518534718) (lf 639588116121894924) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 954862087250813060) (lf 116559171977294) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325524332597) (lf 1144019866924613660) (lf 64325524332597) (lf 64325524332597)) (node (lf 14765719712) (lf 1144030862041055308) (lf 14765719712) (lf 14765719712)) (node (lf 3195179) (lf 9002857861673805905932) (lf 3195179) (lf 3195179))) (node (node (lf 303139) (lf 810743593928343568) (lf 303139) (lf 303139)) (node (lf 12819341491) (lf 954849988058873886) (lf 12819341491) (lf 12819341491)) (node (lf 16712016103) (lf 14161281072) (lf 16712016103) (lf 16712016103)) (node (lf 3539285) (lf 765702107344224292) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134560903) (lf 107212584894488) (lf 855777391849898026) (lf 10134560903)) (node (lf 11745468587) (lf 6715389545532692463640) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 8523800631) (lf 630578718380752904) (lf 8523800631) (lf 8523800631))) (node (node (lf 25840603766799) (lf 1116987276527599660) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458746027) (lf 783718697226534940) (lf 131404458746027) (lf 131404458746027)) (node (lf 2023635) (lf 9371900851529957670964) (lf 2023635) (lf 2023635)) (node (lf 3514795) (lf 9002677717688710758412) (lf 3514795) (lf 3514795))) (node (node (lf 31337759301641) (lf 83567984181264) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996881045) (lf 6346436652957855711262) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990887) (lf 116007603929096) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 6936741461720796839950) (lf 3326259) (lf 3326259))) (node (node (lf 125905692598437) (lf 1144013269854748688) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575925) (lf 7084324435803647606824) (lf 4362575925) (lf 4362575925)) (node (lf 16846282987) (lf 116009617195046) (lf 16846282987) (lf 16846282987)) (node (lf 3211625) (lf 1071950180540858410) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 1071964474192019524) (lf 155659)) (node (lf 127004935774343) (lf 136347495530512) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823216672815) (lf 9371765736944066543656) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114718443) (lf 116010422517808) (lf 17114718443) (lf 17114718443))) (node (node (lf 79791760605869320014209028) (lf 10939367452) (lf 1098981670956531760) (lf 79791760605869320014209028)) (node (lf 26941055082509) (lf 810731501045317656) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 810743595539005486) (lf 5302231115) (lf 5302231115)) (node (lf 136905775554793) (lf 1044923083607834632) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1225005488064790536) (lf 954863187500105782) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 11215908654132681310224) (lf 810743593928343580) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 680011) (lf 105558217130048) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 6272640659568023879692) (lf 3375385) (lf 3375385))) (node (node (lf 1302683) (lf 810734797835190288) (lf 1302683) (lf 1302683)) (node (lf 855784546461073558) (lf 7084333437505344225310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15638241477) (lf 1098994316951322636) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 1098966279941685268) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 107212987154448) (lf 855774093315014692) (lf 1597587)) (node (lf 31338833174537) (lf 83567984214040) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819226783) (lf 9371900844932887904296) (lf 12819226783) (lf 12819226783)) (node (lf 16846332147) (lf 127557509644344) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 878307491057238046) (lf 8707718990081450033212) (lf 10403029131)) (node (lf 130304812884109) (lf 9371810764144247308312) (lf 130304812884109) (lf 130304812884109)) (node (lf 1745107) (lf 954858784151945262) (lf 1745107) (lf 1745107)) (node (lf 958573) (lf 882780298319101960) (lf 958573) (lf 958573))) (node (node (lf 83418980840616371656237060) (lf 10939383880) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538930286643) (lf 1144013269854748700) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820749) (lf 116553870311496) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 1044912086343614476) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572064459407374) (lf 1116985074618007568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953542185) (lf 819741998834958366) (lf 35737953542185) (lf 35737953542185)) (node (lf 16040911047) (lf 116008409235476) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 846758097833099284) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 139651063988240) (lf 8781695104366632828964) (lf 13221568645)) (node (lf 128104447385737) (lf 6346436649659320827928) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362543153) (lf 9150395803058917769260) (lf 4362543153) (lf 4362543153)) (node (lf 136905641205941) (lf 1062977069569114216) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 80999653353768227677749252) (lf 783720904101576748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026184060943) (lf 774706000279355420) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002017000365523092) (lf 9371810779537410097204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204243271870) (lf 7010402336126691033100) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3691241495) (lf 1144030866671910996) (lf 3691241495) (lf 3691241495)) (node (lf 33538661720085) (lf 136347495497756) (lf 33538661720085) (lf 33538661720085)) (node (lf 876647) (lf 1144050653250650190) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 6936642382528994508814) (lf 3326251) (lf 3326251))) (node (node (lf 1351843) (lf 95662612267024) (lf 1351843) (lf 1351843)) (node (lf 16845873323) (lf 954849988058906654) (lf 16845873323) (lf 16845873323)) (node (lf 15638241449) (lf 950350791846445092) (lf 15638241449) (lf 15638241449)) (node (lf 3539287) (lf 846766900637040676) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208351879) (lf 1144021517937393688) (lf 1071950177184907306) (lf 11208351879)) (node (lf 15772000427) (lf 774702704026288152) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 94563235069996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712130791) (lf 8707493781512778776584) (lf 16712130791) (lf 16712130791))) (node (node (lf 96217938911371) (lf 878301994572759086) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 92363808899100) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973385289) (lf 864791189248278582) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 87970325856268) (lf 3227913) (lf 3227913))) (node (node (lf 10330573028832560988180) (lf 1143997876691730448) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 846776247694688404) (lf 756691603649003550) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925315) (lf 950362884595482632) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 855761998687174670) (lf 3359031) (lf 3359031))) (node (node (lf 125906229502117) (lf 100060793061392) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 7822194198753371848744) (lf 4094074925) (lf 4094074925)) (node (lf 15772246187) (lf 950363986120392742) (lf 15772246187) (lf 15772246187)) (node (lf 3342697) (lf 103364830920752) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 747687701855387684) (lf 1138821)) (node (lf 8486322024707362447522) (lf 139646433083408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 7822284270745919422504) (lf 12953575599) (lf 12953575599)) (node (lf 17114718383) (lf 130856044576816) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572078723204) (lf 116561319460892) (lf 1098976173398360114) (lf 83572078723204)) (node (lf 59926672416781) (lf 7084369463003828371480) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285601153092) (lf 7084369475098456277038) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1121531563521933528) (lf 738665108900970504) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013707411) (lf 107215269199936) (lf 12013707411) (lf 12013707411)) (node (lf 11289920813158069854242) (lf 95662612267036) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1007643) (lf 1144019866924679232) (lf 1007643) (lf 1007643)) (node (lf 3522841) (lf 765688906225369100) (lf 3522841) (lf 3522841))) (node (node (lf 33537050976269) (lf 86866519113744) (lf 33537050976269) (lf 33537050976269)) (node (lf 1107989974220062870) (lf 9150368773764572102686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15906676901) (lf 950352989393338382) (lf 15906676901) (lf 15906676901)) (node (lf 3227973) (lf 9002749779680795328532) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 107214061027344) (lf 1071946878650023972) (lf 1409359877)) (node (lf 26940786647049) (lf 1143997876691763224) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551833775) (lf 783720897994670124) (lf 140200551833775) (lf 140200551833775)) (node (lf 2007157) (lf 134154579509304) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 107212987531294) (lf 9003074060844199149628) (lf 11476787339)) (node (lf 1062952877763674252) (lf 1143997876692123672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 9372062977818008420398) (lf 1744981) (lf 1744981)) (node (lf 7852630077) (lf 1044909887320424456) (lf 7852630077) (lf 7852630077))) (node (node (lf 117108257235077) (lf 139651063988296) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661834789) (lf 954863182198259740) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241755165) (lf 139646433083464) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 6936777489418304241676) (lf 3260709) (lf 3260709))) (node (node (lf 855771900802187406) (lf 819749693805658128) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 66524279119897) (lf 864777994706092062) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076870068535266164902) (lf 950363984912433172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440975) (lf 8707709960891962720276) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11074183301) (lf 878288798956634136) (lf 1062940778772693030) (lf 11074183301)) (node (lf 127554691580040) (lf 7084306412609045069848) (lf 127554691580040) (lf 127554691580040)) (node (lf 12953567420) (lf 819749695282135084) (lf 12953567420) (lf 12953567420)) (node (lf 1117027414004498612) (lf 1099008065611399276) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9463480452) (lf 94568939323436) (lf 9463480452) (lf 9463480452)) (node (lf 34637770711055) (lf 864777994168942620) (lf 34637770711055) (lf 34637770711055)) (node (lf 680007) (lf 1144013269854912564) (lf 680007) (lf 680007)) (node (lf 991297) (lf 720657313635139596) (lf 991297) (lf 991297))) (node (node (lf 12282175639) (lf 711652306021711888) (lf 12282175639) (lf 12282175639)) (node (lf 93091568025198314593337364) (lf 136347495530524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 942147) (lf 950336496316022792) (lf 942147) (lf 942147)) (node (lf 3244337) (lf 846764700405825550) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 1144009971319816208) (lf 1351717) (lf 1351717)) (node (lf 855787295240175770) (lf 1116979577060179998) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1925227) (lf 950362886474530852) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 1044926383753330726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 107213926793244) (lf 8707709972986590625834) (lf 1122313)) (node (lf 1417261) (lf 6641611576436974796824) (lf 1417261) (lf 1417261)) (node (lf 125357547602052) (lf 94563235102764) (lf 125357547602052) (lf 125357547602052)) (node (lf 17114783975) (lf 6936615357632695353352) (lf 17114783975) (lf 17114783975))) (node (node (lf 95667109314694) (lf 954858789453594670) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176664260750) (lf 1116985074618007580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973286937) (lf 100060658991158) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 882793497290637324) (lf 3195149) (lf 3195149))) (node (node (lf 720660063086346376) (lf 95660598853648) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9002857884217955877012) (lf 9371702681051725103134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929278100447367282850) (lf 1044951121154342920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 7231979438893234110478) (lf 3178809) (lf 3178809))) (node (node (lf 8412526040113556504708) (lf 105557948629008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 7084333443002902364200) (lf 12953559221) (lf 12953559221)) (node (lf 7315693645) (lf 1071972720931880998) (lf 7315693645) (lf 7315693645)) (node (lf 3309933) (lf 129753110380592) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 6936741473815424745508) (lf 1138823)) (node (lf 1384489) (lf 711652306021744664) (lf 1384489) (lf 1384489)) (node (lf 106115691372703) (lf 1116985074618269736) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040960233) (lf 950367285460631602) (lf 16040960233) (lf 16040960233))) (node (node (lf 92369178402948) (lf 139651063988252) (lf 9002857882564526833714) (lf 92369178402948)) (node (lf 59927477723149) (lf 7822239225953552613400) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249124504285601103884) (lf 864786791201767470) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1040507) (lf 747672308155727880) (lf 1040507) (lf 1040507))) (node (node (lf 29139004497941) (lf 107215269249088) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617462112403) (lf 1144009971319816220) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810587) (lf 1144019866924712000) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 8560054939110678544396) (lf 3473693) (lf 3473693))) (node (node (lf 10478164998020038606860) (lf 1144001175226662928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772813337) (lf 810734799445983262) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892455) (lf 950363984509779982) (lf 1892455) (lf 1892455)) (node (lf 3375433) (lf 846758097833033748) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483134469) (lf 10939334672) (lf 846766893926121508) (lf 2483134469)) (node (lf 57727112224777) (lf 6641539518842936737816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 9150368781461153497132) (lf 1581121) (lf 1581121)) (node (lf 66528305913909) (lf 1062965523153518652) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7453250302387237781643) (lf 1116999920575774750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 1143997876692156440) (lf 34637904994347) (lf 34637904994347)) (node (lf 102762089264516544363790356) (lf 7822239241346715402292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523833407) (lf 9002857859474782650376) (lf 8523833407) (lf 8523833407))) (node (node (lf 954846693886673028) (lf 136352529055820) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412517) (lf 105558217064476) (lf 64324987412517) (lf 64324987412517)) (node (lf 1040479) (lf 116553870327884) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 7231970430594467725324) (lf 3211559) (lf 3211559))) (node (node (lf 10805829785) (lf 94563234840592) (lf 10805829785) (lf 10805829785)) (node (lf 94298575369917379513745432) (lf 9150449838557864919070) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 13282128667113555558440) (lf 1071972719723921428) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375445) (lf 8781532965983954173972) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006706695) (lf 107212584845336) (lf 1044926379994841126) (lf 1006706695)) (node (lf 10994736874783114616866) (lf 7822176175558769311768) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 565315) (lf 9371765739143089799212) (lf 565315) (lf 565315)) (node (lf 1117027413064843444) (lf 720652915320127496) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 11543879812) (lf 94568939372588) (lf 11543879812) (lf 11543879812)) (node (lf 105015105904807) (lf 954849988058529820) (lf 105015105904807) (lf 105015105904807)) (node (lf 1777875) (lf 1144013269854945332) (lf 1777875) (lf 1777875)) (node (lf 3252619) (lf 6567707499954620760076) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 810731499300257808) (lf 12282224791) (lf 12282224791)) (node (lf 134702859460787) (lf 139646433083420) (lf 134702859460787) (lf 134702859460787)) (node (lf 1990885) (lf 116009215262728) (lf 1990885) (lf 1990885)) (node (lf 3195187) (lf 6936714440123032567822) (lf 3195187) (lf 3195187))) (node (node (lf 88255274414891845003001860) (lf 98961147199504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1126003272882405530) (lf 9372062969021915398174) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 16040960235) (lf 1062965521542905892) (lf 16040960235) (lf 16040960235)) (node (lf 3228003) (lf 846770199171924010) (lf 3228003) (lf 3228003)))) (node (node (node (lf 40134925950983) (lf 107214463729692) (lf 1044932977064558640) (lf 40134925950983)) (node (lf 59926672416811) (lf 783709903146827800) (lf 59926672416811) (lf 59926672416811)) (node (lf 126457193447558) (lf 954857684640317484) (lf 126457193447558) (lf 126457193447558)) (node (lf 2039929) (lf 7231790284410349322248) (lf 2039929) (lf 2039929))) (node (node (lf 9346855575561) (lf 98966985883700) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189333009) (lf 819749693805658140) (lf 26941189333009) (lf 26941189333009)) (node (lf 14564368537) (lf 1116992771199696950) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 1098966279404814348) (lf 3408145) (lf 3408145))) (node (node (lf 972865490711134344) (lf 4832067600) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772796967) (lf 7084324430306089467934) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258149) (lf 639588118470705164) (lf 7047258149) (lf 7047258149)) (node (lf 3178813) (lf 765699907515662356) (lf 3178813) (lf 3178813))) (node (node (lf 88859811120685952419553314) (lf 1116998268757737488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105565801316524) (lf 810740297138339880) (lf 105565801316524) (lf 105565801316524)) (node (lf 15906676909) (lf 116009885696042) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 103364830920760) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 1062952876890751036) (lf 90117)) (node (lf 127005338443943) (lf 136347495497744) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956079) (lf 819747496258879528) (lf 69823350956079) (lf 69823350956079)) (node (lf 69826438094895) (lf 1062965521945559082) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79790579942186610048679940) (lf 105557613084700) (lf 882808885621522480) (lf 79790579942186610048679940)) (node (lf 59927477723179) (lf 7084360455804573614104) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101460469257547055112) (lf 9372062976718496792620) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8121032761) (lf 87970057486344) (lf 8121032761) (lf 8121032761))) (node (node (lf 10035244958226898321416) (lf 878307492667850806) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 91880723694654925561987088) (lf 954857684640038940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 761931) (lf 9150539923744552026166) (lf 761931) (lf 761931)) (node (lf 3178773) (lf 7010501415318493364236) (lf 3178773) (lf 3178773))) (node (node (lf 1946378251) (lf 139646432673808) (lf 1946378251) (lf 1946378251)) (node (lf 93696104730989123407855638) (lf 9150359766565317345310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6778560549) (lf 950362884863918092) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 855771900063236116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 10938974224) (lf 8781415881189735350308) (lf 1335435)) (node (lf 31339370061863) (lf 819738698689249304) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292335) (lf 954855485617061928) (lf 12819292335) (lf 12819292335)) (node (lf 1990771) (lf 116011093688376) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 878297595452440606) (lf 1044938474622779448) (lf 5033271307)) (node (lf 103915460010125) (lf 864774696573861912) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 954858784151928878) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056427) (lf 6936741458422261956616) (lf 2056427) (lf 2056427))) (node (node (lf 83417800140907063963435012) (lf 1144019869408149568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16308953267) (lf 98961281417244) (lf 16308953267) (lf 16308953267)) (node (lf 2056347) (lf 9371900858127027437632) (lf 2056347) (lf 2056347)) (node (lf 3440927) (lf 846753699786522636) (lf 3440927) (lf 3440927))) (node (node (lf 10551960982613777399830) (lf 92364077334544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 31339772715033) (lf 7084369466302363254814) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577798375) (lf 950349691261059092) (lf 16577798375) (lf 16577798375)) (node (lf 3375437) (lf 801722101290909716) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 139646432731152) (lf 8707709969688055742500) (lf 9463472261)) (node (lf 92919941079177) (lf 7822131139562495524888) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 810742496027377708) (lf 35738222010417) (lf 35738222010417)) (node (lf 136905641320629) (lf 1062965523690389572) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 42334217707533) (lf 107213658587176) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060967) (lf 9371900836136794882072) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117540287063797563540) (lf 864790089736650804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204511772910) (lf 6567680478356856487948) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1237015) (lf 116561319460942) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 5100863516) (lf 31339638464533) (lf 31339638464533)) (node (lf 843877) (lf 1144050653250650188) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 8707718963693170966540) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 819750793317302288) (lf 319523) (lf 319523)) (node (lf 12819341483) (lf 1116979577060130846) (lf 12819341483) (lf 12819341483)) (node (lf 15638257833) (lf 116010423418930) (lf 15638257833) (lf 15638257833)) (node (lf 3359063) (lf 90170691289124) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208302727) (lf 954852741401444376) (lf 882798990016774186) (lf 11208302727)) (node (lf 96218878664843) (lf 7084324427007554584600) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734412161093) (lf 9150449846254446313516) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798647) (lf 6936606350433440595976) (lf 7986798647) (lf 7986798647))) (node (node (lf 43432789811215) (lf 1116987273641484332) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384971407) (lf 810740295393411100) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728663) (lf 9372062981116543303732) (lf 1728663) (lf 1728663)) (node (lf 3547567) (lf 738678309214519308) (lf 3547567) (lf 3547567))) (node (node (lf 31337759285257) (lf 83568118398992) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460773) (lf 6641584558137745408030) (lf 134702859460773) (lf 134702859460773)) (node (lf 1892547) (lf 950357387037261832) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 7010528438015769264142) (lf 3391797) (lf 3391797))) (node (node (lf 99517145063557) (lf 864791188308672528) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738221912093) (lf 774711499716657192) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943819) (lf 950357389050527782) (lf 16040943819) (lf 16040943819)) (node (lf 3228009) (lf 1098971778305130538) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 1098986071956291652) (lf 548883)) (node (lf 100617059360903) (lf 139646433067024) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216672799) (lf 864783492264230952) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040943791) (lf 14160429104) (lf 16040943791) (lf 16040943791))) (node (node (lf 92919001325703) (lf 13086851100) (lf 1062957271447273520) (lf 92919001325703)) (node (lf 59926672416805) (lf 7822230218754297856024) (lf 59926672416805) (lf 59926672416805)) (node (lf 128656485138570) (lf 810743595673223214) (lf 128656485138570) (lf 128656485138570)) (node (lf 1121531563521933528) (lf 1062937482117349384) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422724115) (lf 1116992771199623222) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132547092496) (lf 819750793317302300) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679963) (lf 105558351347776) (lf 679963) (lf 679963)) (node (lf 3408153) (lf 747674507178983436) (lf 3408153) (lf 3408153))) (node (node (lf 1269907) (lf 819741997224149008) (lf 1269907) (lf 1269907)) (node (lf 1107989974220161190) (lf 783713201413275678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15638241445) (lf 950340894765252622) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 6567779561946705330196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 107213658325008) (lf 882795691481890852) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 83568118431768) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325167) (lf 9372062974519473537064) (lf 17114325167) (lf 17114325167)) (node (lf 16443662515) (lf 129756532932664) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 89620801454110) (lf 8707746011679214305340) (lf 11476770955)) (node (lf 846771849111306380) (lf 83567984574488) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728707) (lf 1116988373153202222) (lf 1728707) (lf 1728707)) (node (lf 958525) (lf 1044909887320358920) (lf 958525) (lf 958525))) (node (node (lf 99516071190675) (lf 13086867528) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 864791188308672540) (lf 31339638579237) (lf 31339638579237)) (node (lf 761941) (lf 136347495530568) (lf 761941) (lf 761941)) (node (lf 3178789) (lf 1062926485121531916) (lf 3178789) (lf 3178789))) (node (node (lf 105014166282383) (lf 1144006672784883728) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953542169) (lf 7822239229252087496734) (lf 35737953542169) (lf 35737953542169)) (node (lf 16040911015) (lf 950357387842568212) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 855765297222058004) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 89620398440472) (lf 91263223595046) (lf 10000375941)) (node (lf 92919873962120) (lf 6420223625954293252120) (lf 92919873962120) (lf 92919873962120)) (node (lf 11806208975238779568176) (lf 9371756731943835041836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 136905641074869) (lf 1071984268823871592) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 81000834017446539126980612) (lf 878297596391964716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 783713199668314140) (lf 25841409253391) (lf 25841409253391)) (node (lf 729159) (lf 98961147363380) (lf 729159) (lf 729159)) (node (lf 1040505) (lf 8559928838321111941132) (lf 1040505) (lf 1040505))) (node (node (lf 10268893331) (lf 1144050655733727352) (lf 10268893331) (lf 10268893331)) (node (lf 64325524299813) (lf 139646433034268) (lf 64325524299813) (lf 64325524299813)) (node (lf 942183) (lf 9372062998708729348180) (lf 942183) (lf 942183)) (node (lf 3457327) (lf 738678309348737038) (lf 3457327) (lf 3457327))) (node (node (lf 1368227) (lf 95662746484752) (lf 1368227) (lf 1368227)) (node (lf 12819259563) (lf 1116979577060163614) (lf 12819259563) (lf 12819259563)) (node (lf 136904835899561) (lf 950352990869733412) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359067) (lf 1044925284241702948) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 89620801110044) (lf 1098971775351783466) (lf 13355835527)) (node (lf 11745452171) (lf 7822194189957278826520) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 954857684640268332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712130743) (lf 8781280757807751200776) (lf 16712130743) (lf 16712130743))) (node (node (lf 96217938911367) (lf 864786796906020910) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 92364077334556) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120901717) (lf 7822284278442500816950) (lf 8120901717) (lf 8120901717)) (node (lf 3293449) (lf 801728703997820940) (lf 3293449) (lf 3293449))) (node (node (lf 10330573028832560988168) (lf 86863432089616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1098981675319574692) (lf 756691603917439006) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1925283) (lf 855758701561626632) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 882783596854050830) (lf 3408183) (lf 3408183))) (node (node (lf 8412526040113757855906) (lf 954863182198259728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074909) (lf 9150359772062875484200) (lf 4094074909) (lf 4094074909)) (node (lf 9224444023324234301610) (lf 950367284655325222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178861) (lf 104464342564912) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 8560036937906308562980) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1117009263874179088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 9150449844055423057960) (lf 12953575583) (lf 12953575583)) (node (lf 140203773485231) (lf 116010422566962) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 92368171745412) (lf 136350381572124) (lf 7010609522600271380530) (lf 92368171745412)) (node (lf 33538124849165) (lf 819738699897421848) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052438445024641036) (lf 9150404811357684154414) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136905708339416) (lf 738665109437841416) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7748434236364146507923) (lf 105564055633984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 95662746484764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608356753915930) (lf 105558351380544) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375389) (lf 6936741460621285212172) (lf 3375389) (lf 3375389))) (node (node (lf 10478020865789331144716) (lf 86866653331472) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653868811560468630) (lf 9371729702649489375262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547845) (lf 950357387439915022) (lf 16443547845) (lf 16443547845)) (node (lf 3260741) (lf 765693303735009300) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 107214597963792) (lf 801730897383931940) (lf 2483101701)) (node (lf 57727649128485) (lf 6198817661073102192664) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551833759) (lf 783720898263105580) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852679253) (lf 950363987596787772) (lf 7852679253) (lf 7852679253))) (node (node (lf 13624270987) (lf 107212987547678) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 83568118824984) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327672045637) (lf 7084369478396991160372) (lf 64327672045637) (lf 64327672045637)) (node (lf 14020074998952721350716) (lf 1062924286098341896) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 117110136316053) (lf 13086867532) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834773) (lf 1116992771199516700) (lf 33538661834773) (lf 33538661834773)) (node (lf 761885) (lf 1117009263874179144) (lf 761885) (lf 761885)) (node (lf 3309861) (lf 846753699786588172) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802154638) (lf 864785690750451728) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35737953443865) (lf 864777994974527518) (lf 35737953443865) (lf 35737953443865)) (node (lf 1908841) (lf 950367283447365652) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 9002857866071852417044) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 1098969576328527910) (lf 13221666949)) (node (lf 127554691563656) (lf 756688305114120216) (lf 127554691563656) (lf 127554691563656)) (node (lf 106115624304800) (lf 819749695416352812) (lf 106115624304800) (lf 106115624304800)) (node (lf 1117027414004367540) (lf 1099009165123027054) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 94567463469188) (lf 107213927022636) (lf 94567463469188) (lf 94567463469188)) (node (lf 61027123585063) (lf 86866250678300) (lf 61027123585063) (lf 61027123585063)) (node (lf 581655) (lf 98961281613876) (lf 581655) (lf 581655)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 756688302966505488) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593222676) (lf 139646433067036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 106994141370981130044981282) (lf 639585919447449608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260721) (lf 882793497424855054) (lf 3260721) (lf 3260721))) (node (node (lf 88253503491431971867082756) (lf 819754091852234768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126004373065187498) (lf 1144001175227056158) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7449976939) (lf 950363985986175012) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 93469226172458) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133315338247) (lf 95668450738204) (lf 9002857878166480322602) (lf 40133315338247)) (node (lf 26941055131685) (lf 6715398552731947221016) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276495052932) (lf 954857684640301100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114783927) (lf 720657313366704136) (lf 17114783927) (lf 17114783927))) (node (node (lf 95668115988618) (lf 864790095440904244) (lf 95668115988618) (lf 95668115988618)) (node (lf 1071961176664227982) (lf 1144006672784883740) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120901657) (lf 100060793208886) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 1044923083876270092) (lf 3244301) (lf 3244301))) (node (node (lf 7969714099905612644488) (lf 98959536390160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098981675319459988) (lf 6420241643651337650206) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7315726437) (lf 1062965519663857672) (lf 7315726437) (lf 7315726437)) (node (lf 3211577) (lf 8707718964792682594318) (lf 3211577) (lf 3211577))) (node (node (lf 1368103) (lf 105558217064464) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 783718698971414568) (lf 12953559213) (lf 12953559213)) (node (lf 7315497005) (lf 1098994318696153126) (lf 7315497005) (lf 7315497005)) (node (lf 3342701) (lf 130852622024752) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 7010528450110397169700) (lf 1204359)) (node (lf 26940786663461) (lf 756688302966538264) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117047) (lf 1144006672785145896) (lf 140200686117047) (lf 140200686117047)) (node (lf 1958125) (lf 1044951123972915250) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 756694358199435294) (lf 8560172053591711318066) (lf 1138699)) (node (lf 103915460059301) (lf 9150404799263056248856) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920488879339946054) (lf 7822284274044454305838) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114816755) (lf 747672308692598792) (lf 17114816755) (lf 17114816755))) (node (node (lf 46731190542357) (lf 954868685058244672) (lf 46731190542357) (lf 46731190542357)) (node (lf 133602945179827) (lf 819754091852234780) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728715) (lf 954868679756595264) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 8707628891700623392780) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 774711497837576208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524279136309) (lf 810734799580200990) (lf 66524279136309) (lf 66524279136309)) (node (lf 7449944167) (lf 1062965520066510862) (lf 7449944167) (lf 7449944167)) (node (lf 3408201) (lf 882786895388868628) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 13086818320) (lf 855774093315080228) (lf 4630618117)) (node (lf 31339370061833) (lf 7084261376612771282968) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356260913) (lf 9371729710346070769708) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564565) (lf 1071972722408276028) (lf 7852564565) (lf 7852564565))) (node (node (lf 1155085) (lf 1144003926154002462) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 954846689524039704) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632852) (lf 9150404814656219037748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800687) (lf 9003074032256896827400) (lf 8523800687) (lf 8523800687))) (node (node (lf 954862087250813074) (lf 139646433067043) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412501) (lf 105558351282204) (lf 64324987412501) (lf 64324987412501)) (node (lf 778271) (lf 136347495546956) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 8560136003903971360780) (lf 3227943) (lf 3227943))) (node (node (lf 12953329823) (lf 954857684640038928) (lf 12953329823) (lf 12953329823)) (node (lf 94300641436780481776877608) (lf 9371810767442782191646) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 108807751456828358694338600) (lf 1098994317488193556) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391829) (lf 9002893894868871446548) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617319431) (lf 89620398833688) (lf 8707709970787567370278) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 9150341748868272947224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 864785691287486508) (lf 1614019) (lf 1614019)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 107213927071788) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 1116979577059786780) (lf 96218744414351) (lf 96218744414351)) (node (lf 2023641) (lf 954862082686828596) (lf 2023641) (lf 2023641)) (node (lf 3285391) (lf 6936642381429482881036) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 819738698689216528) (lf 12282159239) (lf 12282159239)) (node (lf 99517816152213) (lf 1117009263874179100) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876163) (lf 950349690455752712) (lf 1876163) (lf 1876163)) (node (lf 3227955) (lf 747675606690611214) (lf 3227955) (lf 3227955))) (node (node (lf 88255274414894044026257412) (lf 98961281417232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1126004372394033306) (lf 6420241649148895789096) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16846266603) (lf 1071972720797663268) (lf 16846266603) (lf 16846266603)) (node (lf 3309923) (lf 882798996190953514) (lf 3309923) (lf 3309923)))) (node (node (node (lf 22541666230281) (lf 100066497314844) (lf 103358120001584) (lf 22541666230281)) (node (lf 33538124898341) (lf 7822203197156533583896) (lf 33538124898341) (lf 33538124898341)) (node (lf 40136939708425) (lf 1116987273641574444) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528440295481) (lf 738678308946083848) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 26939175854093) (lf 107214463942708) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622097) (lf 864785690750451740) (lf 35737416622097) (lf 35737416622097)) (node (lf 2040025) (lf 1144014369366573110) (lf 2040025) (lf 2040025)) (node (lf 3440913) (lf 6272631652368769122316) (lf 3440913) (lf 3440913))) (node (node (lf 972865490711117960) (lf 5100503056) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 31339772796951) (lf 774706002158518302) (lf 31339772796951) (lf 31339772796951)) (node (lf 7315693637) (lf 950352989259120652) (lf 7315693637) (lf 7315693637)) (node (lf 3244349) (lf 87970862727188) (lf 3244349) (lf 3244349))) (node (node (lf 88859811084653856798556166) (lf 1144019866924613648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 7822230227550390878248) (lf 1564735) (lf 1564735)) (node (lf 130307833233580) (lf 950362886877184042) (lf 130307833233580) (lf 130307833233580)) (node (lf 3178869) (lf 104464342564920) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 1098981673909780540) (lf 90119)) (node (lf 100616656707719) (lf 139646433034256) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956063) (lf 7822239234749645635624) (lf 69823350956063) (lf 69823350956063)) (node (lf 13503584176538450182190) (lf 1071972721200316458) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 79791760605864921497911300) (lf 107215269134364) (lf 1044938474622779440) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 810731500642664472) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532535098123534344) (lf 6715425586424339398702) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8120901689) (lf 846764700003172360) (lf 8120901689) (lf 8120901689))) (node (node (lf 1225005488064806924) (lf 107214598111286) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11215908654132681343016) (lf 1116987273641295900) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1007709) (lf 9371900852629469298742) (lf 1007709) (lf 1007709)) (node (lf 3227925) (lf 8560027917512914272268) (lf 3227925) (lf 3227925))) (node (node (lf 10671579283) (lf 756691601501437968) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407757334) (lf 9371720695450234617886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906709733) (lf 1044951121422778380) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 882793497827508244) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 13086457872) (lf 90163711967268) (lf 1597579)) (node (lf 26940786663433) (lf 864774695634042904) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292319) (lf 1116985074618318888) (lf 12819292319) (lf 12819292319)) (node (lf 7852679219) (lf 116011227922488) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 878300893987373086) (lf 1062952873400696888) (lf 2885804043)) (node (lf 130304812884133) (lf 7822284261949826400280) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 1116988373153185838) (lf 1728595) (lf 1728595)) (node (lf 8255348797) (lf 74770549178376) (lf 8255348797) (lf 8255348797))) (node (node (lf 83418980840614172431630340) (lf 1144021520621748288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 954862082686615580) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126020867216195738) (lf 9372062987713613070400) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3473695) (lf 855760899175481356) (lf 3473695) (lf 3473695))) (node (node (lf 10551960982613777399822) (lf 92364211552272) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524279136297) (lf 819741998432305182) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257863) (lf 950350790772703252) (lf 15638257863) (lf 15638257863)) (node (lf 3391821) (lf 6936777493816350752788) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 139648916504592) (lf 9002857874867945439268) (lf 10000343173)) (node (lf 128104447402149) (lf 9150296712871999160344) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575929) (lf 810742496161595436) (lf 4362575929) (lf 4362575929)) (node (lf 134706483601589) (lf 1071972722945146948) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 42333143932933) (lf 107213658636328) (lf 42333143932933) (lf 42333143932933)) (node (lf 34637904994319) (lf 9372062965723380514840) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002018649834406036) (lf 7822284277342989189172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204511772862) (lf 639588116658765836) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 2080579607) (lf 136352529055822) (lf 2080579607) (lf 2080579607)) (node (lf 64325255864357) (lf 5235081244) (lf 64325255864357) (lf 64325255864357)) (node (lf 876645) (lf 1117009263874179150) (lf 876645) (lf 876645)) (node (lf 3260715) (lf 8707745985290935238668) (lf 3260715) (lf 3260715))) (node (node (lf 352291) (lf 864786790262095888) (lf 352291) (lf 352291)) (node (lf 12685041835) (lf 1144001175227007006) (lf 12685041835) (lf 12685041835)) (node (lf 136904835915945) (lf 14161281080) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424599) (lf 801730904363253796) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 1044928579018031146) (lf 13355786375)) (node (lf 129204361732267) (lf 774702703623634968) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336097181701) (lf 9371810775139363586092) (lf 42336097181701) (lf 42336097181701)) (node (lf 16712130803) (lf 7010393326728413020168) (lf 16712130803) (lf 16712130803))) (node (node (lf 43433863553039) (lf 1116999921515298860) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 819747494782369820) (lf 105015105872015) (lf 105015105872015)) (node (lf 2023575) (lf 864791188845625398) (lf 2023575) (lf 2023575)) (node (lf 3178761) (lf 747685508469276684) (lf 3178761) (lf 3178761))) (node (node (lf 10330428896601853558792) (lf 954846689523597328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702859460757) (lf 6715371534432717832222) (lf 134702859460757) (lf 134702859460757)) (node (lf 1892515) (lf 74772361183240) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 846754799298150414) (lf 3424565) (lf 3424565))) (node (node (lf 125906229469349) (lf 100060390408208) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575901) (lf 774711499985092648) (lf 4362575901) (lf 4362575901)) (node (lf 16040943787) (lf 116009617260582) (lf 16040943787) (lf 16040943787)) (node (lf 3260777) (lf 97867272699952) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 1071986464424575084) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 116553870327824) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216607263) (lf 864783492532666408) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114718439) (lf 116011093688368) (lf 17114718439) (lf 17114718439))) (node (node (lf 92919001325701) (lf 13086867484) (lf 1099008059235991600) (lf 92919001325701)) (node (lf 33538393350157) (lf 9150395792063801491480) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 9150395804158429397038) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708437736) (lf 1098966279136378888) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10134659219) (lf 1144021519950659638) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 864786790262095900) (lf 1466419) (lf 1466419)) (node (lf 1007691) (lf 954868679756546112) (lf 1007691) (lf 1007691)) (node (lf 3424537) (lf 6936723446222775697420) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 864777994168942608) (lf 1269899) (lf 1269899)) (node (lf 1107989974220161174) (lf 783713201681711134) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443613413) (lf 950349690858405902) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 738671706507608084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 94568939094032) (lf 1044925280483147812) (lf 1089541)) (node (lf 57727112241161) (lf 954846689523630104) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325151) (lf 6641611587432091074604) (lf 17114325151) (lf 17114325151)) (node (lf 16846315699) (lf 130856044576824) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 107212987498526) (lf 8707908141265799938108) (lf 13624254603)) (node (lf 1062952877763674276) (lf 83568118792216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1990867) (lf 9150539919346505515054) (lf 1990867) (lf 1990867)) (node (lf 892989) (lf 801715504221143048) (lf 892989) (lf 892989))) (node (node (lf 117110136283283) (lf 116561319460936) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579221) (lf 100060658843676) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820701) (lf 139646433067080) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 1071933684510490636) (lf 3195173) (lf 3195173))) (node (node (lf 720663361889681550) (lf 783720896249823248) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 66524816023605) (lf 9150404802561591132190) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781927) (lf 116008409301012) (lf 16577781927) (lf 16577781927)) (node (lf 3359055) (lf 1098959680723943444) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074117765) (lf 107212584484888) (lf 846767993437683750) (lf 11074117765)) (node (lf 127554691580068) (lf 6641584554839210524696) (lf 127554691580068) (lf 127554691580068)) (node (lf 106115691421857) (lf 7084369473998944649260) (lf 106115691421857) (lf 106115691421857)) (node (lf 134705544077493) (lf 1099005866588143720) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 81000834017453136398098436) (lf 810742501865848876) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 61026049810471) (lf 810734797835190300) (lf 61026049810471) (lf 61026049810471)) (node (lf 974937) (lf 954862082686779444) (lf 974937) (lf 974937)) (node (lf 1040449) (lf 8707502790911056789516) (lf 1040449) (lf 1040449))) (node (node (lf 10671562903) (lf 1144050657881211000) (lf 10671562903) (lf 10671562903)) (node (lf 64325524299797) (lf 5235114012) (lf 64325524299797) (lf 64325524299797)) (node (lf 942187) (lf 116009886015530) (lf 942187) (lf 942187)) (node (lf 3178801) (lf 87970460073998) (lf 3178801) (lf 3178801))) (node (node (lf 1400995) (lf 954858784151683088) (lf 1400995) (lf 1400995)) (node (lf 12819194011) (lf 1144001175227039774) (lf 12819194011) (lf 12819194011)) (node (lf 16712016041) (lf 950357388916310052) (lf 16712016041) (lf 16712016041)) (node (lf 3391835) (lf 91270202916902) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 107212987154460) (lf 7231970447087142141994) (lf 11208417415)) (node (lf 15772016811) (lf 9150359763266782461976) (lf 15772016811) (lf 15772016811)) (node (lf 125358554259650) (lf 1116987273641525292) (lf 125358554259650) (lf 125358554259650)) (node (lf 17114783987) (lf 720654014831771656) (lf 17114783987) (lf 17114783987))) (node (node (lf 783713206178758790) (lf 107214061273134) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664260774) (lf 92364211552284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973385241) (lf 9150449851752004452406) (lf 5973385241) (lf 5973385241)) (node (lf 3326217) (lf 87970325921804) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560971784) (lf 92361661317136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1098981675319574676) (lf 7822176178857304195102) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990851) (lf 950363984107126792) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 1062927584633225230) (lf 3424567) (lf 3424567))) (node (node (lf 8412490009117514285188) (lf 1116992771199516688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094009373) (lf 9371720700947792756776) (lf 4094009373) (lf 4094009373)) (node (lf 1941613) (lf 1044951123167608870) (lf 1941613) (lf 1941613)) (node (lf 3195245) (lf 107762877497392) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 765702099828031524) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1144030862041055248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 140203773452463) (lf 950362887414054962) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 756688309476966532) (lf 136352529055772) (lf 8560136024794692288562) (lf 756688309476966532)) (node (lf 59927477723173) (lf 819738700165857304) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124496039062568972) (lf 864786790799114286) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905574121688) (lf 6936714436824497684488) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1220629) (lf 107215269232704) (lf 1220629) (lf 1220629)) (node (lf 11289920812058490978322) (lf 954858784151683100) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1810643) (lf 954868679756578880) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 7010528436916257636364) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 954849988058529808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558581) (lf 7084360459103108497438) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443547813) (lf 116008006647822) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 6936741465019331723284) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 105564055535632) (lf 6936777502612443775012) (lf 4630585349)) (node (lf 31338833158153) (lf 6346391613663047041048) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551768223) (lf 783720898397323308) (lf 140200551768223) (lf 140200551768223)) (node (lf 8121131093) (lf 950367286131720252) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476885643) (lf 954852741804097566) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 954846689524023320) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 819754093328646196) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089087) (lf 8560136001704948105224) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283269) (lf 116559171977292) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299827) (lf 1144014369366392860) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810645) (lf 1144030862041055304) (lf 1810645) (lf 1810645)) (node (lf 3326245) (lf 1062926485121597452) (lf 3326245) (lf 3326245))) (node (node (lf 855771350710796430) (lf 94562832187408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 66524816023577) (lf 864777995108745246) (lf 66524816023577) (lf 66524816023577)) (node (lf 66527500509225) (lf 1044951121959649300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490127) (lf 9002866873271107174420) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221798021) (lf 878307490654584856) (lf 6936777503711955402790) (lf 13221798021)) (node (lf 1400875) (lf 756688305382555672) (lf 1400875) (lf 1400875)) (node (lf 12953567392) (lf 7822239236948668891180) (lf 12953567392) (lf 12953567392)) (node (lf 9150688575524852891828) (lf 5239505895649074839560) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11543879818) (lf 94568939356204) (lf 11543879818) (lf 11543879818)) (node (lf 61026049777679) (lf 86866519113756) (lf 61026049777679) (lf 61026049777679)) (node (lf 974871) (lf 954862082686812212) (lf 974871) (lf 974871)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 774702701744422928) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995749) (lf 116553870327836) (lf 103915996995749) (lf 103915996995749)) (node (lf 1892581) (lf 950337595827666952) (lf 1892581) (lf 1892581)) (node (lf 3326257) (lf 1071944681774759950) (lf 3326257) (lf 3326257))) (node (node (lf 88255274414894044227608610) (lf 864790088797028368) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1126004373065187482) (lf 9150539910550412492830) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 7315742763) (lf 950367284521107492) (lf 7315742763) (lf 7315742763)) (node (lf 3162467) (lf 801734202898137130) (lf 3162467) (lf 3162467)))) (node (node (node (lf 22541666164743) (lf 107214061027356) (lf 846774590507466800) (lf 22541666164743)) (node (lf 33538393350187) (lf 7084333434206809341976) (lf 33538393350187) (lf 33538393350187)) (node (lf 1026937276495052932) (lf 1116987273641558060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781943) (lf 666607515399782408) (lf 16577781943) (lf 16577781943))) (node (node (lf 95668115988614) (lf 107214463893556) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941189365777) (lf 783720896249823260) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777877) (lf 1144014369366540342) (lf 1777877) (lf 1777877)) (node (lf 3293453) (lf 1062937482385784844) (lf 3293453) (lf 3293453))) (node (node (lf 972865490711134356) (lf 100059182235664) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1499191) (lf 6641602572536254922782) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 1071972718918615048) (lf 7852597349) (lf 7852597349)) (node (lf 3227961) (lf 9002866869972572291086) (lf 3227961) (lf 3227961))) (node (node (lf 30239724216359) (lf 105558351282192) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 9371729708147047514152) (lf 12685058221) (lf 12685058221)) (node (lf 13429720636300764741676) (lf 116009885630506) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3162479) (lf 134151156957232) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 7231889378995314442276) (lf 1335431)) (node (lf 31338833174565) (lf 774702701744455704) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691307167) (lf 954855485617045544) (lf 106115691307167) (lf 106115691307167)) (node (lf 1958121) (lf 1062965522482430002) (lf 1958121) (lf 1958121))) (node (node (lf 1006739467) (lf 878294296917508126) (lf 8781532982476628590642) (lf 1006739467)) (node (lf 95119232770189) (lf 9371765728147973521432) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322848423038629232654) (lf 9150449847353957941294) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17114816747) (lf 6936723444023752441864) (lf 17114816747) (lf 17114816747))) (node (node (lf 46730922074117) (lf 954870336271843392) (lf 46730922074117) (lf 46730922074117)) (node (lf 12148170899) (lf 864790088797028380) (lf 12148170899) (lf 12148170899)) (node (lf 2056403) (lf 1116998268757852224) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 8781415867995595816972) (lf 3522845) (lf 3522845))) (node (node (lf 10478164998020038557708) (lf 783718697226534928) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35737953558569) (lf 7822230222052832739358) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047274535) (lf 1071972719321268238) (lf 7047274535) (lf 7047274535)) (node (lf 3424585) (lf 1044916484390125588) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 13086851088) (lf 1044925280483213348) (lf 2483200005)) (node (lf 57728186064937) (lf 711652308840333336) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 6715425585324827770924) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852433461) (lf 1098994320172548156) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944059559941) (lf 1144021518340046878) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026184060971) (lf 1116976278525296664) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762974726246480931749908) (lf 9371765743541136310324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800639) (lf 720654015100207116) (lf 8523800639) (lf 8523800639))) (node (node (lf 7822230218758660702340) (lf 139646433067075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286629) (lf 954868679756480540) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810593) (lf 139646433083468) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 8707709956493916209164) (lf 3309863) (lf 3309863))) (node (node (lf 12953329817) (lf 1116987273641295888) (lf 12953329817) (lf 12953329817)) (node (lf 94300641405253634983526424) (lf 86866519457822) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 13282196222757367775272) (lf 116009618112550) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424597) (lf 9003056024455457079316) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617368583) (lf 107212584878104) (lf 93462246850602) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 9371702677753190219800) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1630403) (lf 864785691555921964) (lf 1630403) (lf 1630403)) (node (lf 8121147447) (lf 6272523563778688778248) (lf 8121147447) (lf 8121147447))) (node (node (lf 43431850270731) (lf 954857689941966892) (lf 43431850270731) (lf 43431850270731)) (node (lf 131403384971431) (lf 1144001175226662940) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777815) (lf 1144013269854961716) (lf 1777815) (lf 1777815)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443))) (node (node (lf 6715326495144419672198) (lf 864774695634010128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 1144030862041055260) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876131) (lf 950350789967396872) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 747675607227482126) (lf 3277107) (lf 3277107))) (node (node (lf 99517413531813) (lf 954862082686615568) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 6641602578033813061672) (lf 1548349) (lf 1548349)) (node (lf 15906726091) (lf 1098994318561935396) (lf 15906726091) (lf 15906726091)) (node (lf 3342691) (lf 1044928582776586282) (lf 3342691) (lf 3342691)))) (node (node (node (lf 40133852274697) (lf 107214597963804) (lf 104457765847088) (lf 40133852274697)) (node (lf 24741897609229) (lf 9150368770466037219352) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 1144008871808450604) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121131113) (lf 747685508200841224) (lf 8121131113) (lf 8121131113))) (node (node (lf 26939175854089) (lf 1144021519816441908) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055115281) (lf 94562832187420) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777817) (lf 954863182198456374) (lf 1777817) (lf 1777817)) (node (lf 3457297) (lf 738667307924226060) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 5234720784) (lf 1269787) (lf 1269787)) (node (lf 65424767508531) (lf 774706002426953758) (lf 65424767508531) (lf 65424767508531)) (node (lf 7315693605) (lf 116007872364556) (lf 7315693605) (lf 7315693605)) (node (lf 3277117) (lf 801728704534691860) (lf 3277117) (lf 3277117))) (node (node (lf 88859811120682653817520134) (lf 5100863504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211759) (lf 9150395800859894513704) (lf 35738356211759) (lf 35738356211759)) (node (lf 1957999) (lf 950363986388828202) (lf 1957999) (lf 1957999)) (node (lf 3277173) (lf 127554087092280) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 882809991307231294) (lf 155655)) (node (lf 127005875314855) (lf 116553870311440) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638307647519) (lf 9150404808059149271080) (lf 34638307647519) (lf 34638307647519)) (node (lf 13503516619794991923246) (lf 1098994318964588586) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 79791760605869320014209030) (lf 13086818332) (lf 1062952873400696880) (lf 79791760605869320014209030)) (node (lf 33538393350181) (lf 810731500911099928) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101532535098123517960) (lf 7084360467899201519662) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 113643491687329514818043960) (lf 882793497022201864) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1225005488064806920) (lf 107214598160438) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11215841098488869093392) (lf 1144008871808172060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 761883) (lf 9372062982216054931510) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 8707601870102859120652) (lf 3277077) (lf 3277077))) (node (node (lf 10671579275) (lf 774706000279355408) (lf 10671579275) (lf 10671579275)) (node (lf 105015642841255) (lf 6641611579735509680158) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443580645) (lf 1062965519932293132) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 1062937482922655764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 89620801110032) (lf 846766893926055972) (lf 1335443)) (node (lf 57727649128487) (lf 83567715778584) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114325175) (lf 9150539916047970631720) (lf 17114325175) (lf 17114325175)) (node (lf 16577896691) (lf 116011630624824) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 864780749256523806) (lf 1098981670956531768) (lf 9597722763)) (node (lf 130303739076749) (lf 9150449835259330035736) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 1144009971320061998) (lf 696403) (lf 696403)) (node (lf 8255283261) (lf 846751500763267080) (lf 8255283261) (lf 8255283261))) (node (node (lf 83418980840616371454885892) (lf 13086851144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 1116991671687872540) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 5235114056) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 882782497342357516) (lf 3490079) (lf 3490079))) (node (node (lf 10551960982613777367054) (lf 954855485616750608) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279136281) (lf 819741998700740638) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 950352989795991572) (lf 15638257831) (lf 15638257831)) (node (lf 3440973) (lf 9002812830075578630164) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 139646432993296) (lf 8781532974780047196196) (lf 11074084997)) (node (lf 128104447402121) (lf 9371657641756916432920) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362575921) (lf 7822230229749414133804) (lf 4362575921) (lf 4362575921)) (node (lf 136905641205973) (lf 1098994320709419076) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 42334217805837) (lf 1144021519011135528) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123601455) (lf 756691601501437980) (lf 61027123601455) (lf 61027123601455)) (node (lf 9002984002601856041108) (lf 9150449850652492824628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204511707326) (lf 6936615359831718608908) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 3691192343) (lf 139651063988302) (lf 3691192343) (lf 3691192343)) (node (lf 64325255864341) (lf 116553870278684) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 1144030862041055310) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 9003074034455920082956) (lf 3309867) (lf 3309867))) (node (node (lf 417827) (lf 95662343831568) (lf 417827) (lf 417827)) (node (lf 16845873331) (lf 86866653708318) (lf 16845873331) (lf 16845873331)) (node (lf 16712016101) (lf 116011094507580) (lf 16712016101) (lf 16712016101)) (node (lf 3473751) (lf 90170691354660) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10134610055) (lf 1116999920173121560) (lf 1062942977795948586) (lf 10134610055)) (node (lf 11611234443) (lf 774702703892070424) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 94563100852268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114800375) (lf 7231754255613330292744) (lf 17114800375) (lf 17114800375))) (node (node (lf 43433863667727) (lf 819750794189783086) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458746023) (lf 864783491727163420) (lf 131404458746023) (lf 131404458746023)) (node (lf 1108004269683425430) (lf 864791189114060854) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3211529) (lf 765699906978791436) (lf 3211529) (lf 3211529))) (node (node (lf 10330573011789929414664) (lf 1116976278524854288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322458773) (lf 7084306415907579953182) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990891) (lf 116007603994632) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 6936777490517815869454) (lf 3506485) (lf 3506485))) (node (node (lf 99517413499013) (lf 100060658843664) (lf 99517413499013) (lf 99517413499013)) (node (lf 33538661785629) (lf 774711500119310376) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846250155) (lf 950362886608748582) (lf 16846250155) (lf 16846250155)) (node (lf 3309929) (lf 10737877040) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 747687701318516772) (lf 1106053)) (node (lf 6715398561535624495238) (lf 136347495546896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575607) (lf 864783492666884136) (lf 12953575607) (lf 12953575607)) (node (lf 16040911023) (lf 129756532932656) (lf 16040911023) (lf 16040911023))) (node (node (lf 756688309476966532) (lf 116559171977244) (lf 846774590507515954) (lf 756688309476966532)) (node (lf 59927477755949) (lf 9371756720948718764056) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928551661581) (lf 9371756733043346669614) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905708437720) (lf 6125057697579801018376) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403094675) (lf 105564055601216) (lf 10403094675) (lf 10403094675)) (node (lf 11289650596080848748562) (lf 95662343831580) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 614427) (lf 1116998268757803072) (lf 614427) (lf 614427)) (node (lf 3473689) (lf 765688905688498188) (lf 3473689) (lf 3473689))) (node (node (lf 15944730714125) (lf 86866250678288) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107986125593821334) (lf 7822203200455068467230) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906676933) (lf 950350790370050062) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 6936714443421567451156) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 107213926793232) (lf 1062939679261065252) (lf 872488965)) (node (lf 31339370061861) (lf 1116976278524887064) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015642808479) (lf 6715398563727063498796) (lf 105015642808479) (lf 105015642808479)) (node (lf 9224480056519836713138) (lf 134148203896888) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403045515) (lf 89620801486878) (lf 8781713131959281877052) (lf 10403045515)) (node (lf 1062944631225090188) (lf 954846689523990552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 9371900848231422787630) (lf 1728659) (lf 1728659)) (node (lf 761917) (lf 846751500763332616) (lf 761917) (lf 761917))) (node (node (lf 99516071190661) (lf 136352529055816) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864371) (lf 100060793061404) (lf 64325255864371) (lf 64325255864371)) (node (lf 761933) (lf 116553870327880) (lf 761933) (lf 761933)) (node (lf 3227941) (lf 1098955282677366796) (lf 3227941) (lf 3227941))) (node (node (lf 855771900802187414) (lf 810742494416699408) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 31339638497305) (lf 9371765731446508404766) (lf 31339638497305) (lf 31339638497305)) (node (lf 15503777959) (lf 950362885400789012) (lf 15503777959) (lf 15503777959)) (node (lf 3408207) (lf 7231970434992514236436) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221601413) (lf 734173610880778264) (lf 1044926379994775590) (lf 13221601413)) (node (lf 1044928033423917192) (lf 6715371531134182948888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115624304800) (lf 819749695013699628) (lf 106115624304800) (lf 106115624304800)) (node (lf 1117027414004498644) (lf 1071986467847127148) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 94567463469188) (lf 878300894926897196) (lf 94567463469188) (lf 94567463469188)) (node (lf 61026049810447) (lf 819741997224149020) (lf 61026049810447) (lf 61026049810447)) (node (lf 729111) (lf 1116991671688036404) (lf 729111) (lf 729111)) (node (lf 8523817025) (lf 9002650696090946486284) (lf 8523817025) (lf 8523817025))) (node (node (lf 10268893319) (lf 83564762955792) (lf 10268893319) (lf 10268893319)) (node (lf 64324987297813) (lf 116553870311452) (lf 64324987297813) (lf 64324987297813)) (node (lf 876611) (lf 630578720192692232) (lf 876611) (lf 876611)) (node (lf 3211569) (lf 87970460139534) (lf 3211569) (lf 3211569))) (node (node (lf 1466531) (lf 1116988373152940048) (lf 1466531) (lf 1466531)) (node (lf 16845889707) (lf 954849988058923038) (lf 16845889707) (lf 16845889707)) (node (lf 1117020816129425576) (lf 116009483042852) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440987) (lf 91270202982438) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13356032135) (lf 94568939094044) (lf 8560136020396645777450) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 9371720692151699734552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 116561454579844) (lf 1144008871808401452) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577880247) (lf 639585917635510280) (lf 16577880247) (lf 16577880247))) (node (node (lf 86871016292486) (lf 107214061289518) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071952929991475342) (lf 954855485616750620) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8120901705) (lf 9371810780636921724982) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 846764700271607820) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 94560953008144) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098977826827436180) (lf 9150341752166807830558) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990819) (lf 950367282642059272) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 8707709957593427836942) (lf 3506487) (lf 3506487))) (node (node (lf 8412526037914533249156) (lf 1144014369366392848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11658630518499183001628) (lf 6715398561528040243240) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 7315742797) (lf 1062965521677123622) (lf 7315742797) (lf 7315742797)) (node (lf 3244397) (lf 127554087092272) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 765702100364902436) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1144050653250650128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372719) (lf 954855485617012776) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144045712696983726) (lf 950363986925699122) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 92369178402950) (lf 139648916504604) (lf 8781496953679609561138) (lf 92369178402950)) (node (lf 59926403915789) (lf 819738700300075032) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153036) (lf 864786791067549742) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056315) (lf 8560027915313891016712) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074131) (lf 105564055650368) (lf 46730922074131) (lf 46730922074131)) (node (lf 12282405043) (lf 1116988373152940060) (lf 12282405043) (lf 12282405043)) (node (lf 2056413) (lf 1116998268757835840) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 7231889365801174908940) (lf 3440925) (lf 3440925))) (node (node (lf 10478164998020038606868) (lf 1116979577059786768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772813353) (lf 810734799177547806) (lf 31339772813353) (lf 31339772813353)) (node (lf 15369543845) (lf 950362884998135822) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 7231889370199221420052) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 107215269134352) (lf 9002812838871671652388) (lf 1409392645)) (node (lf 57728185999397) (lf 6420178589958019465240) (lf 57728185999397) (lf 57728185999397)) (node (lf 9371810785588483047582) (lf 7822203208151649861676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8121131061) (lf 1044951124644003900) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624500363) (lf 954870333990141982) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 1116976278525280280) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632900) (lf 819754093462863924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523833455) (lf 8707709954294892953608) (lf 8523833455) (lf 8523833455))) (node (node (lf 810731505810817156) (lf 116561319460940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 29140480991253) (lf 105557948629020) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 1144050653250650184) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 1098955282677432332) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910169) (lf 94563100622864) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524279021593) (lf 7822284265248361283614) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282196222757368004648) (lf 1062965520469164052) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3539279) (lf 8560172037099036901396) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1105927) (lf 89620398800920) (lf 855775192826708006) (lf 1105927)) (node (lf 10994466657705893576714) (lf 756688305516773400) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12953551008) (lf 9150404810258172526636) (lf 12953551008) (lf 12953551008)) (node (lf 1103514964915290292) (lf 5460866824533992112136) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 94567463469188) (lf 107213927055404) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943850287122137102) (lf 86866653331484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038938879508502) (lf 1116991671688069172) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3227907) (lf 666609713886167052) (lf 3227907) (lf 3227907))) (node (node (lf 10671546503) (lf 783709901133381648) (lf 10671546503) (lf 10671546503)) (node (lf 103915996995733) (lf 136347495546908) (lf 103915996995733) (lf 103915996995733)) (node (lf 1925349) (lf 950340894362599432) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 738668407435853838) (lf 3162419) (lf 3162419))) (node (node (lf 88255274378863047984037892) (lf 98960878764048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1126004373065121946) (lf 9371900839435329765406) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 7449960491) (lf 1044951123033391140) (lf 7449960491) (lf 7449960491)) (node (lf 3195235) (lf 93469226237994) (lf 3195235) (lf 3195235)))) (node (node (node (lf 40133852209159) (lf 98966985670684) (lf 882803388063301680) (lf 40133852209159)) (node (lf 26941055131661) (lf 783709902878392344) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302198343) (lf 1144008871808434220) (lf 5302198343) (lf 5302198343)) (node (lf 9372063017957968363702) (lf 6936642379230459625480) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 783713206178758790) (lf 107214463926324) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622121) (lf 810742494416699420) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711885013) (lf 954863182198439990) (lf 16711885013) (lf 16711885013)) (node (lf 3375377) (lf 1071944681640542220) (lf 3375377) (lf 3375377))) (node (node (lf 972861642219094152) (lf 105557411463184) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638441930803) (lf 6715389548831227346974) (lf 34638441930803) (lf 34638441930803)) (node (lf 7047258181) (lf 1098994316682887176) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 738678309751390228) (lf 3277113) (lf 3277113))) (node (node (lf 88858040197222780681601030) (lf 954868679756480528) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557138605) (lf 810740297004122152) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906726061) (lf 950357389318963242) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 846774597218435122) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 8560054952304818077732) (lf 1597575)) (node (lf 22542605918217) (lf 783709901133414424) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117039) (lf 1116985074618302504) (lf 140200686117039) (lf 140200686117039)) (node (lf 1941737) (lf 1071972721737187378) (lf 1941737) (lf 1941737))) (node (node (lf 1812045835) (lf 774708756708950046) (lf 855787287454646328) (lf 1812045835)) (node (lf 130303739125925) (lf 864774696171208728) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339945998) (lf 9371810776238875213870) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2089211) (lf 8560036922513145774088) (lf 2089211) (lf 2089211))) (node (node (lf 46732801155093) (lf 1116998271643877440) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 98960878764060) (lf 16308936883) (lf 16308936883)) (node (lf 1728667) (lf 1144019866924728384) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 9002776796880513089548) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 810740295393411088) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 9150395795362336374814) (lf 35737953558553) (lf 35737953558553)) (node (lf 7449927719) (lf 1098956382189281294) (lf 7449927719) (lf 7449927719)) (node (lf 3457353) (lf 1062930883168043028) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 13086867472) (lf 1098968476816965668) (lf 4630683653)) (node (lf 57727649128457) (lf 711652309108768792) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592313) (lf 7084360466799689891884) (lf 4362592313) (lf 4362592313)) (node (lf 112434528969722038816768052) (lf 1062965523287736382) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 24740957921293) (lf 774711505823563816) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637904994343) (lf 1143997876692172824) (lf 34637904994343) (lf 34637904994343)) (node (lf 134704470204565) (lf 864790089333997620) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523735103) (lf 6051171644292049518604) (lf 8523735103) (lf 8523735103))) (node (node (lf 954862087049461892) (lf 139651063988300) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538930286613) (lf 1116998268757737500) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777825) (lf 1117009263874179148) (lf 1777825) (lf 1777825)) (node (lf 3162411) (lf 8781496932788888633356) (lf 3162411) (lf 3162411))) (node (node (lf 105563922088088) (lf 1144008871808172048) (lf 105563922088088) (lf 105563922088088)) (node (lf 94300641436780481642561560) (lf 86866653675550) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 13282196222757233557544) (lf 116009886548010) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473749) (lf 747687708834709540) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9597689991) (lf 89620398850072) (lf 846770192460939306) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 6420241640352802766872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1663171) (lf 864785691690139692) (lf 1663171) (lf 1663171)) (node (lf 7986896951) (lf 630578717843881992) (lf 7986896951) (lf 7986896951))) (node (node (lf 43431850270727) (lf 954870334929666092) (lf 43431850270727) (lf 43431850270727)) (node (lf 105015105904783) (lf 774711497837576220) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728711) (lf 9150539922645040398388) (lf 1728711) (lf 1728711)) (node (lf 3350935) (lf 8707529812508821061644) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 83567715745808) (lf 1253401) (lf 1253401)) (node (lf 134702322573461) (lf 1144050653250650140) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925351) (lf 950352988990685192) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 765690005736996878) (lf 3309875) (lf 3309875))) (node (node (lf 95119098552453) (lf 1116991671687872528) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738221977629) (lf 6715389554328785485864) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726059) (lf 950352991003951142) (lf 15906726059) (lf 15906726059)) (node (lf 3178857) (lf 1062942981286101034) (lf 3178857) (lf 3178857)))) (node (node (node (lf 40134926016521) (lf 105557411520540) (lf 127550328602672) (lf 40134926016521)) (node (lf 59926403964965) (lf 9371729699350954491928) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 9150539918246993887276) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121131065) (lf 765699906710355976) (lf 8121131065) (lf 8121131065))) (node (node (lf 26939175837705) (lf 864791194952532022) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 94563100622876) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711884953) (lf 1116992771199713334) (lf 16711884953) (lf 16711884953)) (node (lf 3490065) (lf 738667308461096972) (lf 3490065) (lf 3490065))) (node (node (lf 2080612379) (lf 116553869918224) (lf 2080612379) (lf 2080612379)) (node (lf 34638441930791) (lf 774706002561171486) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852564549) (lf 76971384438796) (lf 7852564549) (lf 7852564549)) (node (lf 3309885) (lf 87970862792724) (lf 3309885) (lf 3309885))) (node (node (lf 100617059377319) (lf 5235081232) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356211743) (lf 9371756729744811786280) (lf 35738356211743) (lf 35738356211743)) (node (lf 69826438324303) (lf 950367284923760682) (lf 69826438324303) (lf 69826438324303)) (node (lf 3252619) (lf 129753110380600) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p31792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120a8e5c4330719472632186490ae1471e38a918f17d9471608d9189894e46228bbc6930b0e195a5eec06717ba115c5f04bdd97ba2d8438a8bed09f615043338517085a1b125eec0670e2a2fb427d86670a82145c36286c315be45dc5ef83e50a6a2fa429388bf118245d40908bdd0c8619248e0517787ca10c45ed91771fd1470e18b83d0a38318243068570a37f13fc0ba4419883246f60ac81aea377196c34951b98a6a06f42a051958fa61c6c0cb47158e2a46528d0c3ab2341464e27684a7232546be3e98788a343129c2768145023e05a4384870b1032203438f87bb0346141c25d47158e2a2b7a3dec5df04dd1c568d78b610e2a2fa4253853900ce18c4296817f0f7a468434c8be508a60fec2078bdf015a1c7c3908819101a1c4c3dc87cd032a12f48dbc48d0a25205e40c88168f7b46bc5b0871517d218c429c817f0a5a129c8d081bd13362924276814509761eec3de880d10061c8438587170342059c8dac0f9032946be8d786cd03762f828d9c66b02b246c618b838ca35f019c3668be10826114a8d6c26d0ae11c563258bdd15be1c548ca51ab884a056485e51a9841a0e4a38ac3eb0a6614e48d281bb037a266c5b087151491019e0338be90c9646a45ee83dd15be0fe429981bb037a266c5b08a490a761c560a2817f0232065c38a880d0e4206840718be6a353019c5f491a589ee468e29a8540a30b109c8b151798cce4612405c80d1015019e1ee863115be45e427d91a316c206ec2a0851917ca46945248413036242f4033899b01aa2f8c04b91a7818201f472c51a5829a104c0d751a395be468429684a702fe461c25d84e917c5468627d852d094e045408d8a49037a05d40b884e500e22f9434985b317c613a423184b7233f121c8cec7bb233720343cd519990061ef28cbc6cd17d945e68bc8bed232b1b345f05193897605a48c8c7bb101a1c2a8bccadf0a5a0f74333869f231e2f8427d86c5085a10ac2138b6117be45d40908bdd0c8619248bc8692a31f1a7c333918d882a1b128c5c7bb101a1c828c4c4bb230f1ef44018717032d461634991838cce17042b8869d0c121b0a8c0c7d30e4d45fe4068714a2fb1c7c40c8782a2f70544339838ca2f322fc46084370d8616843048570a2ef0bec4cd517582fe42fc8b9c19722e31c7c40c8712a2df053485e516d8cce45ae325916989ee1a3a8b3c187035d075e02081d6a2cb16bc2d684e6a2c71a7c8b0c6730d89457e2ba867d0b6d436e0e585af21b5457602580d6a2b709942b851598156033a8abc4410609455613083f8a2a71c4439550f7a1ee1cb2169c37f0b3e0b4a8a7c5a7229d03662c685fa81ab035400880d8a2a313fc0bb51018b5617948808216a29f01a410b514d891e17d28a5c5930ca11df63fb877c85970294165825aa29314d426242d38382087416981f8a28f1164247846aa28b1cfc39547958fa21e528a1c7370e554506088913f809604da89ec459096a11a289dc1912273027407d80c8897f014c25f813ea26f17dc2b850db80de085234ac05321b51a3634684db0d2944d63a887e38ffe1f8a899c18d031600aa898c1c50876441a879c7430db243ca369c6d3001944be16d806904de157c10b512d81f60c0a895c2c7060944a60e183790621449e88c8308a24b11642bf84b508d5448e0e4805106c207c23abc2710bf51c4640287568dc71b8c38851218eb61ffc3a147fd8ffa1d5a23ac45b08e9447e03784e68ffb20143bc46db8bbe17ea36ac10b0c4a071c3c687930daa1b6c3ab87070ffa0c4c31f83a702491fce2ea81c50142123c3f9511d80d2084a378c6f121ef201c3a747f3a1ee096a36fc6df0fe51cde40287368e77072402a859703dd1b6636c873a8fbb154c36f87dc8b53117403585a908f117762ed85dd0a49446e18291198e6e20143a6511782b60e4288ac1c90b2a18ac0f880130649444e3158650a223111c182510f887a0c12886c7390e83201c3a0510b801e0044109855f04dd4426085830e8ebb1b6c3ae51078322028414083ef04ae1cfc3bc46ef8e7e1bba882c45b00aa165c238447388b601542cb84728e7f201439f51038b3a16da3acc739100e1d6286ec1c704560de486e80070625440600c826ea1ff1fc437ac7d10de91e463ff8790a1fb072402a859703d943ee25a8a6a8e5f1ffc39750f98afa00f40ed47d98db21f642a950f78bea1cfc40287eaa1eb166c2db50f3838a017416581faa1e31bdc877c8190e3d03d62c9846c81e703cc00c80f4a1db277c31e8a12a1d702dc29250e98c56161c327479f8ff21e7a2f1c01f001e178a873c4a909ea139a872c4fb0a81179e2f3826ea1c70f64870c6a30d4215c286fc187005543762ce81fca1b7116c25f85e38b2611d22f0c5e30bc214922dfc80d0f7516f62df85430b79436629684b921af065486ac7bd10061c5a3dac48909251b8637087b4a1a706f456850d184c20bc2867c69f0d8d43362148a74a1973a64752822b1d5543260b590c78e3e206438450c589fe05e21e9c7270fa620720bdc5e90a4905c60bd84dd02e10f461e9852307a1430e0a98185036943061748216a17f14ec0bf90baa17b06240d750bb87fe02b285cd0bb217233b41cc8cc6a1772a9c54d8395151942e61d5839f197502b60a481a2815302a40568524a16f044419250b58382075a859c04b01a1) (ReplayFast.packedGroup 6 0x68e29d81a2a17714ec85d525189fe4942892c03f2249453e0e5914ea23b072c88e511586ba44522f3c1cd0bcd07c60e481f083df07240f7446d88b611b2317c4ad0c5d044e257811283d707240f541ed839207b210ac1cb0429085e0e582168427072c109421183960842107c1cb041d132625484c8898712a426144c78952131a245c45f091511be22d846e88e3116c238447988ba11e2137c1cd04dd0c960e78324a16f073c85b528182a243125f6c42517d949fe1fd91b8a4fb118c241527b8342143c24e51bd886646f293cc347069e40e293bc42502b20e3293ac3a3028e464a939c6670d25499631e9264a4e3204c3d5c7d30f5549ae0338c5b18c214cc935526f8c621a32936c5330e2e1e9c0cc86ad093149ae2748c5d1366317c231807f018249a623b87b50906466e8cd87a4a4cf05440bb52598cce1a3c34986430e2947ce8ce84808bc7318c2f1806714c60edc62d80811366025c06a925918b91eb6279853323e5178e27e8c6300ce1eb429a8c610c6a14f42f152658a660fac91f45e398ba318403389b301aa316c03f80c108c6396477c8ef10092178c0495263829a465a930cbdd02c9497e0dc8174a4bb06e48d5516f837245ba3d6c54103722de43d689b2a3f304cc8fc51b98a7605140d151af839246e23cec8030f391e2e0608f228e4f1c9c8d7844a8e3b1e2c38e525b810226d292cc0c11cc1495e21a920ea4230e74908475b8ffe1d6a92ac3af187d494e38b870d02c949463358692a49f118c243524d88664582925d2230f3112e625384b8a49303040cc5247837e1502922c52d2487046c8c9474b8ff21d2c16b5215a4461bda5f0c53117c11eb629d921518b6317c62e879901c611dc24488190f59485662d921518bd46262969188a48313fc347523f8242462291ec6670d1d48ee0908196a4731c8c3b683848dbb00343e886dca2f7109c8bd52378b0a15c291ac14502d148ce10d8fe6a46301ec0b5522f9362030462840ad8a76102c056522d8a76101c056522ba2fe1be2914c79f0e1d4836298920c8e031e2c38052278e1a1bea912c06b01e11eb63d6849ca44720643d647bd80f601fc532416d839a1ef20b2c16d099e0592910c4092405487e0dc8b60a38f1a2c8e38714a43b14442828196a4371c343c344cd899e13341c25219894e13ac09086390a5a12ea90bc0c1020948562da84ef00fe484e23b8484a4230bdc1fe844aa41f1844363520d81820672905c4dd09ca1a3a904c6690b821a2a903c47909cd45ee18b917aa40b0bdc83d48c189da2302865d04f0482432a901c1f50709480640d91ff8ff21d2a8fec11b032d47ee299811923c222fc0b451f3894e046c8f95163826a04b40154bed82b22fae0c481b497c303040ca438b824214b431c91888713103c8b140f5871213941c5406797c203d4207806717d6458c3658beca3f3054427c8174a3ef145c28c83d4a3eb129c8f9c635097546f628c91bc97c7109c8d84bdf894e118c25b4bdb88c61ed23b4c8190ed12d8627e85408c27184c4cd4adf814e00aa524c4770f8720643e184d6933719b433885708f67206c38fc7f90f6503d65ef8adf01ea2f840338beb03762d8429d817f0292266c0de8a49074e1b2c5f68be30e12206438f80ad07f6101c5ed91e78c22433a5f1c06717d613cc0b5807d17c52fa603e816a97cb030403e8e6081eb2b7c5ef806717d6479c5b0814901ea13f427a8a4923da2fa2460c11b02d103d656f806717d623042a0853517d22f9406a899b17c618d406084631df203d477851f181823bd28f3cadf00ce2fac5ef91e709fa13d45248be923df051c8f6c3a723d714b408d91e98c6a464a8f3d1e917da2f8421091e697c3019c5f586d117c147a603386cb17d5479e2a085170a321b148dbc4e5035d465e21690bca3070c5c1b65149895a14925f3c66b0d1d019e8c18bed0a72019c56f919717ce29248db84fb03761a3c4cd8b6109c219ac0bf8bdf081602b438f88190e264524299819501822f928a4c115023645245f451e182320fac0cb51b797ce292456f918317da14e403391e116c205fc27d91a50a821a3c5f485270cd6129c08d84ed17ca1a645ef840b015a1c7c3908819101a1c4c3dc87cd032a46dc25c51e580fa059a8f0d19700ce13ec8f0868ea373162c0f54be789fe465c56f918317da14e4033868f0cd62f7c8f28b61081605fc34c8533015a1c8440687cd23722fa4253851317ca12245f351e5a32e06dc03384ff0d1e13940ba8179008a019c34784e50a8214640d691e380be024a8f0c4e523bf104c85e51dd8bfa0bc28edc4a922911ca63c58728a32f2f848c191968edb200c3b6470d90061c328ecc63d2325475e33486650ae1475626b870910321f0a8e9c421035e148c36251d18d3a1a6c2b851c7895a1a6c31744c589521312260c4a90981460e03390c78cce13ec3474bdd832e22fe8bf870a8f7705fc0a29173034502668638168812f025c00780988e2b171c8c140678e2a2fb434f87bb1492471c5f08bdd0e2a2fb433380670d862b7c45f8be7037218445b0899b17b603cc07182fb1ec9473e2d98692917f471c1f28be08c2b184c30a85708f771c545f688bf11821eec5f491cd8c82191c8bcc4fb22f11eee3dd811b15bd1eee276852b094e18c425d87bb101a1e6c5f28be313362f9c231847700fa)) (q (ReplayFast.packedGroup 6 0x104422853378b961a328bbc673266e45dc91e53378cd648f420d86930d8a1b2432485a123a14cd627281b4a667082c01553318b42161c2b8532f880e4cb607081a6a65701340f8527983fe0932100c201049549ae2c68c618bb215c262fc1ff04a130fe0718c3f093d317613683d698b7038c0804b7981c6068257dc7970e6926ce31e8af68bc7178c27e8b790a8214d457d8c6124d631744d98c5b18be0304274846324f24c725bcc5e309fa06e44d98b7915f605fc62e85310182316c995853518be122423b80e3093a1ebc8bf87a5032a4b7c3da532b8bc62bec93581b916f205fc62e89b30182318462d84e908c614c4936919924f212da994c58f08e14c9e2318121100d4c5e36186c50bfa0fec98b84a0815b05fc056532582fe068a991c47909cd4c8607192a6a63f12dc94d8498a63b14a43da929b096d4c6e87c8496a633118c77853178f6e1ca40d253158ca64c4e31e812107d63eca988c71321de488c631cc6303414c3e87781a4a61b1584328530b8b2611b2314c6290ca114362868496a613022c0a79150a60f12243e45305809e11ba981c4ff25f64c062728174a5ff164c23a52fd88ee48fa97dc4ff25f3173434952f7836a4bd607480eb00551f4e03487d2a1b311dc86c52f389ca1a4a978c6670d854a5e2e585708b2f165c23a50e986d243a41b9526f89ca05e28d1c14d02f1318e269849c987f143c0d045e3987e178c6308bdb89ea468a531c0630499178e57d853314c626cc61f8c5b00fa178c631929724f5178e57d8a63023626cc2f185cd24de317462f87a701822f6a977d17f03294afe06092bea5db051c1d388c0a5d710cc0d752e988c2124a8cfc4630a52467c25c52e7809e11c2972d12f04a54b8e0a280e302ce4b8638692aea59b16fc25d52798c6218d463191d58b9a1a326bfc47701c635fc95751cba4f212ea6bfc79d0909319608f9279189b14ac08f863d097530fe5318c5b09e226cc03e8afb037e14cc29e853f18ba035462f80c10a6e11dc934846108c6318426184c1187e192c1af8c630d9631946bf8c4d02b219cc8e54d7f828e0e9c32e92a91afe475261fcafb14c626cc62d807d187e0fe41f592cd1cc54b7e230811509854b76269816aa5b7081c33a85b0a5b3012404852d7892e4b563d48718a4df298c276919924de12ea969c05f01214b460a290d981c64362967c42d258d4b3689792cb81224b2600d8136a58f1a7c36252c58d8a1b0c1fd85fd034e4b0e24f92c18e3e1c9295fc53122fe1e940ca92bd8a1e124a95dd19102c9445e21791168fab174c2b985b90bea1f543f052b98b7e12da95bc04501214ad60108136a56715843274487890e46768ce84b6a5631b5c957c7230f624362956c04301a6006404845e18bc2122a955c147073205aa954c147074e05aa953c47709391f2e2db87cb0fc1056e024846e82ab056c0aa52a3a5461ee286bc5330236435c3d652a5828a05fc0d052a3a1de0682950d17103414a7e1b1825289371ecc24d529d88c612e4248929b8f521efa8f9c52908c647cc25c519b8902466c2485299831206b294bc147028a31348d58b78a52b16cc34846598b2611c2329c6590ab2194a949d0b521ee0c2a948c48909394a3e287849ca51b15e485a528b82a6044a8e2c5310236230423191c4a5131b743e652878b1211c293dc4f302361eb493cd19102cd445e0ff8390840b081488b525580aa165c0f8523f8912126a910c31701e947860298470a38b464425c51a18bda18828a3c58908d9441e00686f28bc72bec935853500ce298c4d9807b0a66178c27b8c5b09e2317462f80c124d2118488384c109861c2c325811522fe30fc1f5819ca20f13dc2609107098544c61d78164a25f011402484c2a217056c884c06509cd441e08a864b24aa05920aac15500554406248849b21f3488c3d150d98a6e49ea869c4ff24b14306296923e8f7714ec3dd48198a5a471236ac32f0da920360e29106900f129c86c48058cc24882401c53b2341200629991e08fe70a143f942b9857244c23ffc34d24f1075e2c181d68ff3073489742cb83860b2a3fbc57b228d1fd60e691008fdb071c88447e9839a442a3edc1c121f11f5e0dc90d2834b14ec0d241f7838607da3e9c1cb21810c4e0e383128623071c1884315838e0c52187c1c7061d07ee0e181fa83f3070c0fc425b838a096a12bc1c504ad09760e2825c84b3071412c425f838a097a233c45908cd11a622c846888d7116423541d5838207520edc1c103b5127629b849c8977129c25d44b7894e12da25ec4a7097906a629d81a8834314ec0d041a78a76069a360c5390d81128e29b84a2894314dc250449b8a6e126a24fc537093d07660e081d883a707040e946ff8fa61bfa38dc7d30e3500363ff800c8e0b1ffc38246e98ffe1ba23bac7ff0ee91f2e40387ca8f1f201c3c7472d900e1cb23eac8070fd91ea63fc87a88dfb1fe437e46d790061b5a3e8c80310011d9640187648f8f20343e347a5901a1e923b1c80d0ec51f2640c87c88f031e043f447978f021e5a375c7d10dd51dde3fb87768e0f1fdc3834553900a154a369c8050da51f3e40287f48aa71f542a947cd8fb6154a3e5c7d70aa5144e3e785128f931f2c28947c78f9a144a26bc7c709ad1f163e484d68daf1f1426b400d8dae0032942c59d03fb070c0fe52838292) (ReplayFast.packedGroup 6 0x14641eb53958c221b2436384db0ce2145c26184c50b2647429c9c00f01a14d468b28216a31b030408050df881206c224dc04b009e130a0d8c60308ee122424d86c082af054c0d981b102ae437a4cdc99b0d913fde02693509f8b101c7ba4f7d814e03c2309c6c50c261b1a7bbc69f231916e62dc87810e6906160c28f77066e0ccc7e441859efa3fdc1a48fc482a706140a981aea7232bec233528b830a4a2a9c7c41303614e360a991dea32704648c9538b8dd61f9a9c4c04301a14e1e244849ea6df047c9b7538584c20f428c9c52d23254a8e0a392a28c5b18b41924f8388263e0a9c1c0c11da132ee31e8cba8133046c276817f01314e06231937f81824c729bec14908ee101c9b8537b89d613bc55751d38d9628c28dbc147028a2b3a210c4210a82136c26e91d28843146428b8421236e108436253798a7214dc50853778a6e29229bac79f09ad490e296814724854dce0bf91b8a55313cc03e92a8a4ff047c93f5181891614923b7d1810edd4dc6073934fa69e06a27dac63d1f694c7e2948463263d3dde7c083311eed4dbe29591928133052404c9282a5c711dc9715369a6d24dc49b7905f05263c3a9b8c27305120a1c789536f84f609f47915369a6d2409c77e828120294da69b48efb051a40629b6c27305160a1c838536b84f609fc843536984ee09d4780506ba1123cbc140906aa6bb01449aac59503e14d4e0a2809923714b8e03e92e28b4b16942d184e6a6a3164415381f082d3051c0b4534b88c612e29a1cff501f63be22f3c3d50bce0f42966c4ed189a17cc8cc880f0d654a8e0a28baca4ff14ac9a5525b88c64c728f6c0a50576095a8bbc4111cdb09841eb4af78c6a32ea4d9c7410e9d207675e8e6d01fe3d320d1c5e31366068c0dd8a6b103a315457b8b8122ee31fc1c491e8a2ef29ac0a2853b1376237446f84fb0cd645dc3498c8118e6035463585cd018201f404b8d4f0c3a31e473580e308ee1aec958481d94d6207457bc4f118d520760dd8b81028a05fc8ec8c47103a31fc1d38af723d31b2c6404af7970226ec20a934915ee30da8ecc39923f5207627d88dd11be496464086990cc2102c0569181103a1b049a48c370c0631e261ec6110d911dce08c9342834726cc2f181bb0ee628d44aa852d034629841c48a6f187a1b2c53650d7881e0fc418b91f6987b13ec9ab866b0c621a4c5338a650b66173423184e900ce1ef424341a382fe30f453681a318931b2c53741a38cba13ac0a4853b094e068c39186d714ca11dc53441a38292068c99783fb23ce297a61ec17f0a7614b42538a67231e29bc34c80ad0e421f1c2448a6896ef45fc0cc47738bc606ec3b989b2914317f4310489f97ba059a3b9c5e3113e22845bb87730d962e0a3b9c5e309da49fc61e8635028a05fc1ba84ed023614b42f1863b24ca312486b87210e4645fc2df870d032a12e44608167017a03043b950d7a37210349a48c38987b18d44de4b7789da046c27d93570cd618c434985b30b9a019c5bb898716fa2dec03d919e96ef13b408d852d028a46d492d91ca914313b408d852d187a228431890d716ee261c0a391cb00fa2dea86bc11b0a5a13b425d87b921de46d405689b0987b046c2968c3d23d22e0a61ec11b0a5a051461e91b526a2464a61ec11b0a5a18d49b48c56914303544508b77130e2df4060868d0b9a019c04b83a300f63982450c4ed023614b40bf88a1187a102c96680ac987b499461e48a182fe13b408d852d11424b348dc48a1a692102c2068c2e913f476486b91ed26ae18c49518b85113e22848bb52a3a36a4d5286bd1d921ae0e245c250d7a3b2435c9a951ed8712320a8ecd1ed26ba13ec8ec936b0c624a8c5c2889f11424962951d1b52545476608d852d23b22ddc9a58b74a3b3046c2968145231e47628f6c11b0a5a47b48f4d1e916ed47b68f690d7136147b60a291eca6bb315c6418b8309da1054867861126ba30e29b5c4ed09f61a3491e85cd18ee2e1462c806718de05141d191c4a6d3102c35587ba82830ec47d6413b8282004c09d5367874e2dda9b2c40f26bd4d2e0a3863d26954d8e2098450a3d3051c1d391e8a6c31aac0cb535d823614b40bf840726b94d7e1f88450a68f169c10b51d9a68e4764625527f82fe046c29684bb10321ee41ee90ef24fe11429aed22d259b1eec39086ab25994d6e19183170cad4d660088090a2ef19cc20d86c50d3613ec8bb535789f62f9a8dac14502fe13b408d852d239612ec3dc87c121de1c748da81a0a6ab4a8c4de5353871226fa94ec4e92539462e0d1918b09754a8e8c789bea1af05140bf90d70f5a49ec07c92a28ee701ec03e83bb08ce1e3c3b947f981621fe29a8c9b1074e26f29a6c40f08a14d1e625839918b126ce2f181bb143a2c0c564896f13662c149a3934d15f14d3e96084a0a69b0e249a65347874e4d1c9a6c6cb160d4d1e564896f0d3e1054363861115ea2bde079840701c23da24d9c52b09da13ec57f89b315f219ac347869315fa18c42d9807d08c6121a4d9c52b028a4d1c4d98af7023e4d2e1cc9192a68f13ec0a2887110de49645838699268e2bd49a4c3f126714d1e2058661265e460440e86c10c062c029a2c41708a14d0e1cc8168a4630edc91847698ed21c2222fc45f0a494d0607381a0a67f10548f3533d87f6114299dc07f020d4cb6206932ca673))) (q (q (ReplayFast.packedGroup 6 0x534e05394cea9a305441c854cf80be03b2a66ca5900fe2592a65c46f08da4414024858904a5532630d86c2a98f122423b94c58dae144aa61c05103dd530602894a0a97f07741b954bd8aaa19daa5dc20f042201b48b254b989ea476c32c944aa96f44bc2384499839207341554495892a140c24c54b583ba0aaa8fac4eb23e952cea598a8f074e32f2a59c3b107362a72a58c59103dd52be2ab85670ca152b602f808ea2c32b0c2318ab08837106c8b054ab8aae159c32747fd8ffa0fbaa54c20b0721529e2c9804f08e9529633986c8a947180c0729386a94316440f8549f8b2a07baa4ed0ef265d526e2c6864ea93311dca3e549784c20bb2a4ac5b32341524e20a90cea923011c9694a6394c6094aa47c6531f59298e5318090a91b1054229533385e64ccc178548b8be6030c24b5489882a1142a43c063012543ae34f90eb07ad52160e48368a90703840d25481a25e05caa3fc00f002203b2a3ec48901c60684286d2c109391416282850ca443108c910547ba05e4dac83354798c6e18d4662431d88ba12ac2734113863a044a797cf2f096a3b5a089c14b02254c0626d9300a8ef073c0e5838ea7cb420c84484b51f31467625385290f8d223e44788910055120643e887b005502268ce8480810f021c0008088a17b10a485e534b8a524d2a2dcc2330b7144661139118a6df18f49b752498a624922632c4ed18c91dce0a38772a46313cc918519f89d2467a8f9c4e923e51a1e2798686a7c708dc9f153d1865e4f429e2c57927894ede1a393e4a6d709cc9b5532f82924cba8bbc3f322ed4ed62d593b4a6f705349db52eb89e64dea626c15925d5075e2768c4c838307040eb47f780761fda3fac2dd0fe906de0a681b6a89713d4a254421837610829aec36726b951d62d490e6a8e705449ed5471837a2f6a0dbc1b723bd4746338866d23a2470436345e18a4a02cc2f04be38ce62f8a880c489220151be1b983690c56193a343c65d074e1a1aa36c489254d51ae255845d09fe199c2735469a14a3ccc24790a0a8cf13d429a84c0a8cb199c9f3546388b615b42ad84f9098613040998650a7974ebc7d6832b1f213a3e74793ca879b0f3429254618e3a066a8c5c52d23153b760608edca8b319cca2c545f9e423cd413c8f10a8bb13dc261545b89fe12ac22e866b28b305442735457829a46fa8c5c12102fe462aa29c3df28a551560ee8252a8a704842969174a8a32454231891ca89f24fc4988463129148768bf880b243a1acaa26c5fd0b661882a25c5350985512605f80c116f9511e1fa826103d20aaaa22c42b258d4a5e2e29296903313b440c5443a88630d407089b8a887039c07189aca7bb02c42f293dca883013c2c78474a87f183c3058570a87b17ac2b8479780ba1e5a8a9d153062950ee031808ea77701349dd54398b1601340f65437a28a4fa2a1ac24b00cd50ce3128314a863162c124942f808e07b2a10c247284150b639986eb010544ee01b913aa8574d1410a542987460262a13c5a704295096031805f05dd4cce1319332a8472edc2318bb08fe715ec3f954218b4e018c10a541f8baa096aa0ec03903b5506e2d58210a83301a410754179932038c4e25415993e1b2c64e5413808a024aa08c0630425503e2d38212a81b03ec185540b81f2016404143d387a61b02a04c6cd15e5501e02d93f0a80b0ddc188540386fe07e2a00c05b03f94ffe031824701254ff62eb825aa7f7175c12c45b98af2166c2dc81d485ab017416a93f0a7f3018c01553f7a23607e29fac3f505594fce30f82aca7e3167c0fd49b38bae26ca9f7c6930d1e17048e453cf8c964f3a9f6c35b07b126ce4d98302a7d716ac88e53e98072074a9f3c4ff0d254f9619f834320893ed60908fb4a7c708cc11c8ea4a7c302c416d826ea7bf4414238804904a526ce4d9825aa233017488c53dd85c609ba88cc59d0f2f0b04183911903f51bb63cb86ec9f474f747d1834920654f7619983311f194f6e27e81bd02e94f663158324a757010c9d553d78b12012423a53cf89fe04cc9e784c6a7ab12ec86a8be0a63f13a498f40af821e02bc01553d39e46409c14b9086a7a3189489453cf8cd605443488177279b012494353cba79640f480982291d2d4f2e9e5821d046a3a7a9e5ceb1043e41628cac0150046033a747d1950466089c11f8e8ea32b465411c82211d3146568ca8e90a793004c0684f059e0a410479d828921093c169e48f29050e3c129e4c293051a40b29e3c67d096a309a9e2c22103a94f0e008802102714f06007801b02714efe012801701ad4ef602393bb8b2207b29dcc6831e6548be9178af8a76f06dc0d753b585ba08429d9c0c1021107ae2ca81eaa763031c05f89e696ef2ddc3905195845a403a3b3c351232a1d9a642c021027d29c664283a7073629c2642ca73076232129d7d3af276240dc1a38f8aa7630d141a18fa6a75f42447d1834f20650e2e275838a8fa716440f545078a62031c0cd419d8b561f4a0c9c1930a0e0672284c5090dad4eb602793ab814e03429d4c0ab01a14e9e02884c8a74b014402a84c2a7470fb40cc53a18e4a1c7c391853b01c611dc36b939f8a121272977c721018214c4977539b89ea14d4088862b216e4e6a9cec62b0b1a19429ccc4f50a6a13049cc84c4a73719442c984c28223131426081112733014c09b53978a2e) (ReplayFast.packedGroup 6 0x3dfc7c09005068e3fe27bfd56b1efe0d047c4556b867e0d3480054cda99a2806ab5808100f62802a66d4cd155d11d62c48474aa270dd43f650db8e861cbc3ad9512a133175412e5045a1b6085403684e6a06f006400880929f4f0a7ca18433386664264aec834b06623e9a199d5db0666411419d903486670ccc1a69036abb73e2c7c783351f21576684c8fa506723eca84cc34f06920cdc84c55d782160492aeac6250625574e2c0834f007a0762ae8c0190022084c13181ecab9f15e40ec46ed86f21bb2ae6c21d03b107ee0fd800504b5572e29181b482d30e7c0b455c981ce571e0a481a697d313c45f455c58f724822ae1c05f1ef953d60718c3f29e957060de8b60a5774aec90455bf823e4aec0eb554ba44643bc0bf954aaa1314c48ed9467022a1184a848192ab7b0a8ca1c41238216048aaddc59325cd42de1af90b6ab73006c01080f0a8c351843e055b787e6115aaccc253049a018c10b4fcbab323f2aa00c42d03124b1c86784e527ba06d2376c7370e2250042a5831288cf15dc23f80870dda119a057c17902ea017c02280aeab6b011cad9c58b03dd56c625784a9027d5206714867f1c9904c627c81312901530e1b394c2ab5f016401780f90109458e8b191daab5b486409087c12b571c740c953d380be024499ac01101e13c069e98f00a1d710b40c4869f21d517862f09334ab53133c2698484a807088ca015091ab5240dc84c833d212156a6ad490450656429aad4c329066240faad3d17b037d569629583e52afd568e1d5936e85af07d416b55a18cae5174328559f806e0644064559d80ba0b040fd559ba04a40f411390109f973f0c7e3823d1f953e367c6833b207d4f4eacd93d3050e0a2479e53d3ab363cac14993d2ab370a5414b828b1e453c06acd8f011dfa0a649e94f01851e3c02acdd02f1e0e0a348215599ab3208cc1178ffcab333fbc11b8fe6a64745949914a8188722a0485c5597a87e18823ddc1190f75565691190ef18c5127e24480e5093e564e90a9216a2c3458455c410f821e04daac8c4a9095a195a901c1b9029a4a621d2c65d074a480aac7c50b035156360d381a509a61354287851109461ecc36041b3829a06e40d9558b8d3e1b0aac4c0a504ad3ea67d48fad06963e32ac3d26901822bd2ac2c66725f5560e36685e28bd317a4137558182364d4a8f8c0d523e155fe08d87baaafb0fec0d248ff91fe55ee0a8866b28ed4d2e1ca844a987f488c8778c3ea6770c0499d520f883e483a904c4e92695481e9049206a7ab14b49ea521d8a66487286fc66121bd47660a391d8890f13a424351c589da4712993c4e9264d472e27691caa4f30d7462fc62b0cad081620b927918be081402380909957038c0708caaaaf30ffc2008c92aa4b038ca92849eaaef1a7c97855758c7a276a3a5c2f903ea1d2c39255738b8e1a42ab8c50b0f8555be21586c8aadb18449784f0185223c02ab5c9a700fa305aab4c20304a1559e1e08390aacb17341295563895e12b4192556188021014647480587462012aafd29704a5557603d83a302d51f36319863b0f99556e2e3868ca51f488c87780e3034e0694269928ea9ef53dc541839b152155660a18176aaaf31dc0ee8c20820f0be408355558be6125a22fc4ab08bd442e8858092a90b073ca42555385fe0c0403342f3841a0bca3c7c78f0fc15546a7282b2987f038c61f84d30941553e03e8106aa9b01c493351498ae243848a4554b8912318e0718c62aa9301f40805547876e0e9c6015545880e05fc941526f89b649ba0a5c14b025605ca8d4c4232351550e08d84baaa8302a406b448d891a4672264d105099147468e886c4aa7f00cc2be81d8aa7b014409f553b8986196426241138256044aa9cc14907fe069aa9bc1cf03960e4aa88c3172a2154d61129406aa672ca408f8b5caa63073c0e683d0aa5f0f8ca8d552d88ee120aa95c0690429480e0a48407240554a62c7858d098148e60a48407245a07d491c5527809604e2a92c7b70e520682a91c8bf246954862fe92fca7eb077413093f4a5d31224974551f829206a2864c14521920682a8ec05f0055201e0608463100d062e167825e8227062c08945038a0606623fdc5530ff5546e29880c7033154660708f52aa2f43c408354eda9da069287fc0cb21fe17d2a8ac2fb020d54061fa9500aa270c542a381daaa23108ca86550f88020ffc585550d87ea4e12a70c46329c24bf2a85c49b01a1542624492d5092547d629591f4a61f4c3c3c1514b8986452c26254f188c253c2988c0e309124c440cc550784c20abaa82cae1060225c2a81c71d0f6d1b863708788aa0309849cb4a8187420eb41da8a80a9fb11dca7c54e1a9c253f2a7fc46329fb13ac29484b6a1d743ac29254f981c61224a7c54fb8b1e11b2a7cc50d034d43ae34f90eb07ae122e2f4848aa643122499051e78856479a8edc4f523b553de1d883a7196553d637b8104a9e707fc91054f1822a512a61ec4f5093652e2218c673086230f2a77c1ff049553b68788104a9d714ec24480e328fa068426887c70e4153a6230863128cd539e244919ca9cb0dcc2c6946ea9c71b7439e54e18e3e1efaa6fc48924461f24268923ea9bb15742b78650a9b70134a4f530d8aaa4c32a6cd0a7069240fa7d1cfa32072423c19b8fa8a9af156c2b68650a9ab158c2b686770639)) (q (ReplayFast.packedGroup 6 0x3fa4138859122463dec25a80370142131c26e84f704be52841aa8fe51fce1b5489280c3018e19fc4c0425f8afe16448918f7b096a011c740825f06aa078c7f28fe70b9e1b547f7847f2279097e0238e810afe16448918f7b0fa60fe410c91df059e097c3a186d90f22501c89e8fcd08fe09147f742cf8022003c15a82cf01da3d32b04c56706c607acaca94af0cae086402a80470cf217342588fed1d023fbc3c7c57708fe11a43c785bcac0f159c2fd560584e203527efc7e30e85140e1388fdf01aa140aacac36326a9165e2cb8fda9fbf3f7c14882851fa53f7e7ef82771fe1140e7748ef504f23b9a082c0e302fe02fc17f81050dee1be4aca917f0a054dae0de936aac0706f422a4afb8b0611a457d81c0ac033f347e1821f1d0157deafb9208a74f01549d3409987fe0e7c04c55ff818617cc24a441f883e115261dc1490cc2102c61d55fd88ee1282a45c4892915471e33391c69bc3382c70483791bc157ee214916e8973046c25c55f78f7256a691192fca58f199c96355938a5a550aac3c11924a7494c0c953d5823613b49ea4c5b8182552c37b8c5aaaa71b4c3c6846aaa9b10a45f554d980860244a61c01901a10656296811b032952360dd8bdaa907180c36054798a6203043da5241a1de4c92847c68d248216cc847525b89de18d492d408d811a05daa2ec0e1274710340d2538f822a2f82988c17f01824c429c0d54b0e254dae1f8948ca52b02fc9d147898802520a37fc6ff0f114a062c4868aa4e30534057526f8b2a530a07ac1cf039603d291dc1890d3e10b41eb41fb8b3e175c16681faa3971224ac9849c8a131c9438f87230a7611dc0738509094546ee33584ff24a21a3c2c38c5e85af0be416b51b3a6d20aac2f150ed80d20b6c107508fa60249bc08a8071233d40661d9811b01024aea227c40f089d30c61fd92c6985b30c46164fc5839e07341ed4c3ba74206a261ac63d1a7d30ce6188b9e816702cc0784c318c6e18f45ea4c2f9dd203e47404c2d8c6a2e725b9c2852029297e876863512fd26b6a3c8d210c7a331a465c1cb039a0bba464c1152a991e2e5b98a5f185a30ec7e281bd0bc62bd44d688cb11921b441f28c3921a656141fc8c3301aa554c3c54c2d9f8a06f4ac14b7395ea2dcc2f19019187213ec0af8fc5135a06fc61a8147185e19ac618807d186e30b41d5811902ca1c3c3cf91cf2b5130de21291b2986b3f145b989ad0bc6406461c84fb0a7a30c4278807d186630d429880c108ee442c934908f186e118438b944b022a0f940c9518b8cd645aa885c4770a6e13c4253811b0a5a472c0b386310e121c3c3e1879f0cb64a54909508f89e21e74386848302ce118408a811b28ba30da5b9cc31203230e47e28af503762dcc0bf84fb135a01f42788145186a40ce5bc8d7f274216cc8dd501998623f1480c8af503762dcc0bf8145135a30cca4c8c34a0331b442f14501828e1dcc08c83df0e121c2c3e1917f0a1614040cb47c58e3a1f127e2cc331f8a297c5ed8c37186213b42948463135a01f4ac38c349f8b26b47e28c39186614bc5ed8c31186a2bd461b8463018213a43da92690f4e01fc8cc8067241204549814fc589fa150429a8c370c6a13ac57a8c33186230d49c089ac8a2b4a040a891bf008a19ac27e90e525f614548854fa99f524db49b5905e9f53409c821827920312856276814502fe04843dd93530682462a509d17113d528360c381ac8fff3ea43ff94d886970d2c8194335866a4242503ca07065e0d1481a4a07a0720ce4847448788c6121a4fbc47701c64d3a4f5c52d2475277630e95e68b7700c42ba847f096a11a43c785ba939b06ec9c7467b89de1e7438692130cf62fa24cac66b071925fe40f89dd040a284c91289f712ca285420a86370ca646144f5869f241e10844e68a0d01e626540738fc4903f48944fb881f082a28544b2c2050d96284a40fd22526be27da3fdc66b081e05441c684ff17ce49442c3935a840b48944fb897f140e06ec4ca81bd12ca207c4ee918f142a0fac3fd840d0816273410289ea940f48944fb897f140e207c4ee83eb231e285434c95f707e649c44dd481fa44a27dc8c78a150d320fc44bf9349139a57dc0dd81bd132a25940bf840d23721ca440f8451081e27ac33086c10c062832afcc3ed2a3557de912845713ed57d61f695f38be63cf29b8c47726e149c606a85f3018e3bd44dd897f140e031c2f985330c3e283434684890c62280624b89a7a4e21aca102c97f244a27dc4ee89650276046410289a71402025c1d78e74840b19ac2e68204abdf04fc0bb47fb92fe14cc3dd463f8ff618faaf6c7210e4a1f1c38f84d10945489691295eca52f077494b824ca44b489434f95ef132a199ca229185139a27ac0a48a07141a039caf8c4892589563e29d87b10f6e1b5c394958eabdf57bc912c6d11425459e1588361055d02be0dc84fd015e06ca626c1b909fa05643398433189a06cc8b3851f244a139a8d8c66b236157beae495ed8d9a2852af5c06f0425572633392cea2fb0ff4225917d2b9157a627d9272abcf1c5434d92f0815f02bc0d755e58dba1d1aaf1c3950e4e4a0aaf0c4e309b205daaefc5352bbb44bca5c55db8b0a1a32aecc3050ea21b6416a50f3882209ba165d0f30595454e2a2854d22a6076aab5c2db0b4e4472a1ec4ab095a146c28e943c9eff) (ReplayFast.packedGroup 6 0x235620f8871084206f4ae094710a2e483c07988d518d22dec0718f4e91ab23545bf8b8116fa2b24060925a883f108435a80d7170626f446f81bd28e231fc63a88dd18da107c2318cab01e63d4a46fc6b501ae26f42108b8310e229b4636814517d21c24877922321b231ea46ed61b02b605c2438c87129250226297808891b705249a748cd81823af2438c871037a58ba438c611084203cc35a80d710e228d4536895528861a0c30e80d5143a3b2c0608a6690e3108435a80d710e226f45c18c6d18f601f4b078b0490e3108435a80d70d061a141d3918510e2313c62989b1028a233246cc63529c1235607994431e9d23469d29354919f13c4466c07d1afd21c65c19367146921be0e581c904991ef629691fc8e2b14c4060817f16ee42ea06bc0d70e2a13ec438886f11b11c5606b8b068cb306ac07940d781ae4f542f184fb18ee235446b927324b2579c2e683f91886184403383e511b5035e9ea853101ae31f432c86310e2a32049bf8c6e8e2b4f5406b84fb0e2a1a4c3358c590a6231f432c85e307ca192c1fc8c4b01aa26fc1ca80c11e651c5629893d501ae31f432c86310bc60f942d985cd18de022464087bd170a4c444df465989121a342d9928718de320423b84e908c60224354919a81af13ec3338693218e234406b916d0c86237c46e871481af13ec33386930b9a019c86385870bc60fe446788d9004600542b588cd01ae19644ee48cf8ad2116c46793bf13bb17ec1f283a928d1236633389dd0d25234e88f932291a3236486384fb0cce1a4c2d986310a62022427d86670d26178c46988d107ca4964af385cd0c220fe4620806711b71e2c1d49204811313a423184770111236627d86670d26236446d89dca8cb0e7c92153d5ac2a18c49ea947128ca2c1c63b8c8118de31f49bfc9bf08c613a49bf5465a8ca570428b96418c3a4bc29eac4fb2c82150428b93d52c8f199c978861d0d254f5627d96410a82149c5ed96150c622c1c5378c77190213b408d95430f7e1f043d4871d137e4f54060850f032659163568496ac8705fc40c5641ac2a10e40dd81a30c96463c58389bf170a312c63b853307d64c4463e5615a3aa431c27d868d0b662c1c9058067250e3204b0a81bd27b605e408a807118ee467c6375615990229bc63b961518dd4a1e8ed946700a64a1ab1fc14d170958f633584e682f705ec1ed563b8822115225dc52b097542de31590b6ac73105c22a56378cd21704349529fa5f647542e6866926ba566245fc0710102019c8ea85cd253e115a3b1c8bf02cd0d463b18350900b051c40256359d4a3a6c10d8e92ac67107422a51ada35a0bc2b18c26d07b54b2e02292caac5f105422a562d818253b2343c5b30c621a1ab15c64b026d58a600f802902ba0c72b13c4f70d25589682c82332095588e1d595beac43085c12844bb89d212ea8e0c64d0c8a4704a49561f880e5862b0ec46324d1506e173941aac37014c2374e7f823e4aea3decb0718ee019c5ed81b901aa26fc04b8c7d01821ef4a848e7f1cc556060bf84ed2b0155760a3955c8edf051c402876f2659586629983eb0f75585e0bf9264ac2b020408d919eac2701fc243561187ca03045bb560f98b631d2243c529090d583603d9260988f0464623530fa61e112ab05c6cb18f9582636589bea35706ec8d5557f8da231ea9c5c6cd271550ce296957ea7171b4464151fb8da22e0a89ec17f13ed3fce2989310988f046c6234fe5828e01f48854fe380fa316a7f0c17f028a47ea7eec1bf17b53f6e17d95e29faf03947eac47723951b86370844a9ef305fc9b84f4d85f63bce301849e937726c44dd927f135d16f602c847f010a4e2c2de4eed8b124b9a01fc03f22791bb608586ec9dd7042ca194ee7896a00ec36a87f69cff192c1fc478f8ace195a2ddc5bb0186031c4a745bb92c202fc5144597891e12d455a425fa95e17ea093c78f017e030c5a8405584e2140cb02825f1dd63b9c2c88127224600b402a80470b2e09dc7bc8fdb1cfe03fc2dd8fe3096a25fc26384f70bf6157c3c78eed03c6173c7eb86811fb93bb63e980c70c6e27623e9c63712e51e3e50480c7130116ee2c8836303d617ec10c8567295e195c33c85cd09621e3c7ee4597ac0a097c7738eeb024e011c02a802d0a0616441388ef11cb2165c77c836303d617ec10c8567295e195c33c85cd09621e3c7794597ac0a097c7738eeb024e011c72c80551de209c4281859122463b4431885970fa6086430d861f1dee3bcc2cd867d0b753b9e7768ee704e63b8a776c28904ee3f02775c63f051a1e4e13b8fd88c7f3bbc13a8ee6824f09c428194a12c0a565409391050b2f3be41aa8eeb0c4a071c2c8827122463bb42fd8ef91de215fc76884b508b2176477b85d1064e187c779867f0b3618fa093c50304e252842c891232b2a097c13b8fe31ef2154c2ec8fe1024e12c425a85968aa709c4167c5910bf5049e12f82771fae0d547ea85030b2209c48918f791fc60c9c0858625038e00dc2c882710bf617448828fdb08b215fc36a9125018e049c381861f0aa6166c7ee425fac0a140c7e98ee904fa3f0c882827105023fa413e8fc30b22448c7bd80370bf658247fa85d91fe617442af8fed096a097c4bf80bf018644943c98707059e33541a38fe6859f0c9c1aa812702163f9212fcff51fda15fc13e8fc30502)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc05784ef083e207c06b851300fa120c3cc879b21de488c3d292d10d7a178c36788e12c661e2c07284a1093a180c2448c7691c32b24a3c8b7c8d9f02bc20f81bb0d962e1233ec5fd2929035e28980d7103e02bc277841f0cfa045436784fd11ca2c1c29880c128f249a43d18071244605dc990963e8d9f02bc20f8c488cfb02bc20f88e10cfa2f6c4b28a6f146a1b3c0dd85e292cb2f6c057841f28e206e42f186cf170919f606b881f08ee02bc277841f11ca2c1c33e8c8091cb1b2c057467da3e6030433e931c91c3207c47080d726421ebc3d285bf28f2482458148e1883e2384583817f11ba035a470c535103e02bc36780d70bc64c84ae087af257e287240fc0af0d96035c40f8bdb0a6a107c58389bf0d7a178c0dd95c1170a3f8c537481f815e107c06b846323d1035e057841f01ad1af60578679083e4e2a289c0af083e582206bc6cb18ed02be20f851301ae02bc0dd938b0bc502be28980d711ca238420f8c830d7a05340578b612716146434c85e3083231d420e8c570f16207c63646bd8a26035c5368c6d137a144c06b8c7517b631fc276807d0d79207e86f8c7a8d7b144c06b8bdb18fe118c2948b05018249a463d40d789f6035c35e881f0a82146436686990bc658cc20c878b12ca299c5328a6921be29824b2c4192c6605340d691bf02f2017c94f9412903f2dec06b46bd96fe057c27d80d70d9a178c4b281a32c6614643c5841917021af457f8afd160222fc57c46bd89f61af46388c67136e31cc7f28c508d7b057c06b86cd0346035440f8c6918d626d4301811b01823bdc30d86bc917f1a6486f481f82be035c27d86cd0346178c40f807d117e26ea40fc0d51cb248bc0608147137626e4885881e9703025c9e985cd25e606b25bfc0d717b62dee0dd958296eb056433591168d7b030406a8ed11dea04ec35486ad1df20d9477745138a261af406b8b7d16f61b3429785e315922e04a388a35130e03545bf84f1018201f493484612896519c9ae864b16ea4b2c73083af2aca019a5c0c6bd01ae1b342f18ac916f62df45c0846309d230ec0de89870182423c5bf8631263930ee35e8b7b170213a45be8463159214bc51a84b90f7e261c3d4947916fd25962f185412b82068a35ec0d70d7a560c63380d715fe05fc4b281bd28e226dc28a8c7318e231444d8c4e9135f038c61d496598ce299c2788aff028a05fc27d89b718e201f4819495580fa038c6bf92af0b661a4c32d882fa7421b5c2858b788d7b1af406b86cd01ae14e42f1882f135e25540de95c112ca25bc4da85150a4e129c0bf84e913621a644dc86610292531a4d7c5e3105e035c29c84fb02be068c2a0896512de26d429389b90d32129c08d817f09121f24ae2482f81ae51c44b78955137220bcb0c89af188b192c438d2870d1920be34c853102fe14e420686bf0f16537c9a48713100226ba35ec0d70a7220bc0a288711602038c57e84f108ee53e4a3e92af0d7a142c36b4be1875639fa438c0d7105e051426880c102fe2f84390870b015a068499280d7080a178c0a28871022a1a5c634487181aa057c27d8c451da214f4438944b23b6164ca5b8e5701fa3b5a622c4fb0232311c8ed864b1889311e08d815f10e2311c62a90d70a812f86060917f0f4a49245f08195022a1ab424a8461289631e2268c53102fe14e4244947d16f2549426887210d6e1f1a620c17f11bb4e045f04871837e10e40d1482f905e2bf446f8c68905f20bc06a8b01018221c4ac180d690e329a40de947111ba3bc42318c78905f4c843db87290e0220bc2f187af22fe1ec4071847710e205fc92481a507ba4cf2438c0d70a722874a3887fb16062be425384e90cc2052436b482f81c6035c27d84052a724cec0d2806702fe2be4416c66b25f1144e2898b828d2f13c48f24513960a26f463a88df18f5107e289841f0bc61b4435a80d7160a1a5c2fe86b501ae107c2f1957f18da11dc308878b01ca12843db870105f6485c63a4697883e178c34b8513105a20bc29f86d110e1277621994a490e31ad406b841f0bc655fc4388a6d03722c1446f91fa90e31ad406b841f0bc631b403e887108c2118c63f84c3022a2c141f288d58182064c38b87190e1a1bf40b28449276521c603e84f10d6a035c20f85e32afe14bc93480c1160920be34b854109b6562a34bc5170d8e144c20f85e30d6a035c34b842d23f520b620f85e30d6a035c3688c748d2f1ad406b841f0bc655fc3688c7511be2c12289c41f0bc61ad406b86d11379107e20f88d51369107e46a8421130e23544388421083e06f4ae094710a2e25fc4db88dd241e118c07994431ed5107e4ee8477083e13bc46a8871087258bc0d1896f12aa05fc2998fe1028a26bc4db84890d2e144c32d8f768d2f23544db896f0a6613d429a841f09de21c434b84c11c5e1184354867d23351a5e46a882d105e4702289c53b0dae4abc28994430d2e483a4eec9b911ab107c438842111aa277427794930c221e2c0798c4f28863104534807d219205fc5804c4191aa524c308842110e2277420f84ef0f1603cc6208c4f8bfa2dfc51a847701ca01f42508e6f0f62186c956879d16fa3db4762848f2a59312e3e187b929fd310646a89dd10e22ddc53388df14392dde0718477028a4b845f449dd88422dec6348afd18ce237e29784892a96030498887a32c89) (ReplayFast.packedGroup 6 0x4d82434c4ed0a5a1c842df88b32a851206366884109020254a2d918510d2239449888c707662ddc42444819082025424089050d9a24343338c312b16479c18e85fd11d2050c7bc887c905705fc0d244818902210445c8095125614cc1f286cd127e4c44424410587c60412240c481012a21d429983e510624c444764481812a0ffc0a48481104a222ca7e888689030254073802508ba007c07b83ff029210e422d817f217e1c84877917f0f0614cc1f286cd032e484408a944b090210dca278f708903210427d80950cce562c41f85fd25f620ac4fb88c287a7102c33083d3015911767338841002e00a427d8e6f123206e44468139125e1b347be84fb1cde025400b802501a21204ae4845b127e513c22e8edc9efb5724434492f911a20cc9128821104a20f41cf8147238a20ea48cce67108213ec36685411cde025449795c9123214d4240884c9ccf210422d8017004a007c0688f7d106e2454488888501823e140dc8855111a024403e94511ccd3e1641b89150182116c5ed94511de13df60dd8025003e3f8cb1d80f09d0f08f411b8e909cb30bec24f492f829a009400f892e929b0fcc228493981c63df2497c44f01e24a62490c3fb264923f607393a29173199ca224895823605a222ec11908ba23f2433c14502fe4d02420cf85117224844208867112a005c012801f127203444978091018201f472c853d037e050434f894c91733e144338017004a007c45c80ef037624e40688e86917302544208fe51f0a219c44a8fe3117205140bf81a10e4a1c7c4208939264224ba7f2c0db01c622e47f1c18913992536366894c9f0b02547f188b9003e00940778fe5112a210400b80251f0a24e27f2c8411fc622e404a81bd1242225449c853107ca4c427f1c025003e06e4901844f01e13e368f380f09f0b03444664ed1ac6603c2743c017003e024422d8029004a2f6c09c8ed1110e223c412846300fa3a1a768ced112fe469c4964ed188b6046c7c28ed108c6030441d4f83912225fc7f1892c9efb03944514f6d873e2fa27b5c4890a62546c06392d69ea71b2c4924f4fa8964d74a33410781ca041a477c2e901e1117622d8115023611744a4433991de4ebc19783391f1931f663e9029203609dc781434ba1223d3c1a58a069e9f42441a08a06919b038c4664e7f828a53aa4a3c7a30f7212444a2c6a9096d250e1ce8301089524ae36688989233116c00b802517b6212449f80d1289e03047784481802e00a4012801f0902223c412888b110e051c1cf84ed17d201f4231870f120f1e7ca9648fb80fa29b2459c631218d223622d80170052512cb159466898f19ac18e445d89ee192c2634095812a246422e86cd0da2251c4a2866709f620fe8c292cf2c51117622e8947012a1b3448c445d812a246422e814d28d61b444a2445d812a246422e84ab09fa516448388b307fe22344a2883f28d5223604a86d112312186325881e88bf13e426141418312117a04ac88d012a251400b80291256218473f894311f6535c09b86370281250e1f88095128a1b2ca448946925702544a2894326d624aa4a1c0951d1a15b42ad864f083e241c4a289430c6a005c01488fb027e04841cd8fac883f06f400b802928e6107c09f4e8d8a6a518a40fc4f9103d24ae365894691df4ebc9e5832d066e40fa18ec4fb0639114e12495b4812b114c48380950ab615b4765865726ad114e04a8ecb002e15b4014855b027e114c43093db0cae482a229cecb1286025493f88fa812b0fc404a81b7116606f422984111d1923160de8456812b463c4a383f1111a3b2c4a180170052218409c811b269a241c04a863109da564c3dc90ef07e24d34483811b269202b447788b3081206ec7c1409590c2005c00f868d0b9a231404a892b0746020473a4ecb88b63b2c78ac64b28cd39be3358e6e9d97116c00b8029289651c409b4e6f82b20c72499c4e90c7a430241fc9331cde20fa746c025033e007c07b88ef08b64694499892b128620fc23195189cff116c08a811b2896250a737c143111a4c94390917f02fe116c00b80251c5e03040688115289639bc4a1819510c139be0a18e2f022a0304992872122fe116ca2589431cde3bc4231892a9cdf05fc92481bd07ca2462717c17f25de4c92641c51d09cd31f663e828904fa418263ecf2504e63c5263dc5df27c131e631a964298e334dc7ea8d4898db3b143418eca98d72f646a18ff31a9131a607186f7242d319e27983b11fc1315ea918192919f05144674c55818e02fc5054c538bf244da628c58d0ae1313e2ca92789893114422b8c4783560b7ca674c3b8a6e12243e4851297e703ec72c4be1814e4e4c7be4b81961e2c442318b1496ff189ca5e864e96f704fc0079334960f017c81b80f095f33c8477f82731e2129b623b8463091254b4925849c94d31ea42494a6588ee4dd4a964a4b94fe1b2c53e4a3586c6527a4dfc9bf149601f45f949bf80f601fc53b49bd9d161aa474647dd8386167c3ee45e78bce09bc2b383249377092c9a3825293731c7c97e49b7873e0e8453649b580fa2f824b2c21d20fd2396335878a91c31184a3c481f8266131a3c5c4fb25f11b3e32591da8d7b036c5f645138f46125a227c14d2179107e1f8844e815f02bc20f88e518dd035e06a8ef0815f02bc20f80d72c15128603e84ef028a35fc3418b7681af)) (q (ReplayFast.packedGroup 6 0x7dc497c2bf1be924b6254805d00b636446af93d7124e37fc6bd848f224924ae28f851d07ba0f5a493c043095612bc053951c924b12a4257891d82de04e248cc4a9095e549a48acdb102c635b2488cdaf02c635a2486cd5d02c63692482cda902c63582481c2df0cb1087e10f80330686058ca1695cc91f709d479e428591f60a1478782831e450a1614c828520bd23ee79590670502421a47bc8f705120a4413b902091ef23dc78382731e3523de13c828b1df523d614482911bb123be882926f0981237646e8d1891db1634ac84025a9021a0c718401f803e0094076433986820f0419c48e989d22f7a46ec6d11a85236636886cd19c5235e69088cd8d96348a3ffc6cd142d0d063ff8341276e3e3c1a28fb2866b0cd4503909086971b346a14335866a0d2a2adc5870ca90d063ff93b7067a0d047c843cf891e156a12dc5d7059a501c886825a879b0f3c1e648cb9e5e3c9a461caf91186409413b901691870a2413e905c917b11b49859280916718d4a7f48b1814e01a447748ad82de530c95b44678a5a285201ac03508cd156e020855a915300bca0548a58a5e522a451c0b1188d227627892e29123010457d44b989da12e2447c4f52bbd0cee19d8eea910f13b4ac9403f8afe00fa245c2a7277502de05b848a8bd302dc2f4487985b644742af93e090eb005c903486591964cca42ec00f14c52166297955490ab14a494e485188264332426c6752351212629a8c3c907b1eccafe4837a2e24922419c6690b4e4f9a418c5550ac219a42e296270cad20860bf9294841b08341c8481f951e046c594478f9e021b5e15980ae8adb010c8ac4569888244aa2adc583272207022abc2e927d5124eb00855709263efa2abc225044658d2263c289015d124e1178fce845b08b424990cb047a08ec74f4493845a3a6c825823f20b108b6249822d044a089c758422d89263a94116907e8927088c11582291d55116e249845b2b36088c115902c8927124cb12822f046e413a249d011201e08f4809445b843608844b2441f8bbe036218ec5570f1d055e0e68011004a02c40ab41418c6e30d204ac0e70802069200bc095063a050420f80170da2116a22ec2fb2c59116e41b88df122900a60ee90e8802f15b42ad831d0cf2005c328864f07e23a340a0841f012a116ca258115267200a427984930912310441d883108ee039c2868866805305fc41088dd10b9005e22d94670282107c18e8095002e00a422e81bd098e1b2c4a4936b1eee04fc98044c7863a050420f809508ba116c26384eb037a05fc31a92652016118c47b81bd083e0fc480283ed2b6e235a263c4eb02fe499447a936b0d9624c222ec45b28ce117442c84c7125a46d441d445d88b6519c22e85690dae21748da883c8daf116ca33893688bb116ca3392eb0dae117400b845b28ce00a409c8463263a3eec060811b10411b5e31a845d9f06219220fc45d012a221c23b8141063a107c426814509e6067c29b8017004a007c07788250122038c03e92af0cf6354c36b441f911619e400b8029004a007c746881f111e107c43e865d0292221c27584a70a6e11dc625481f88b618c431b863510f2207c4484493907a2174971892688bb124c442414188ba05048d58833107f1a7c9264833863a1b447a94141863a11744198189107e05042498025003e212476889cc9093005c00f8091004a034442a8915110a20dc8d3891090831394967414182861b440dd8855120622141d391eb123a14d40a0869f1ea520fe22e8025003e20fc2168f8d17d520fe22e8833063a19e4a6a84f5092620fc8ef8f52907f06ec41b885512062474488888500fa051c93d483388ba0c7433c814d106613f492e94d490671174414c42d22dd1f2632e81470f851ae62608367098515a631a89368ac75434a8090b70985131e31a892c88bb117445484938da20c7222ec45d116e116ca33886d063a19e404a80170ada00942ad801f1d1a19444289349116222b441480ef01a2024403e80c11272395222ec86d063a0254458845d11b222b2240c6351e8d11762fe9493117a22b423b85fd091214b430188a308ba04849a488a488bb4a74a4a91f2863b025422d80170ada00a42ad884108ba0c74240918f117a21b445888ad0d323b2c45b8463031e180c451841126be229409f86570c7a04847dd418fa5fa1ebc3d28531091214dc23195f7233a063c249448188ba0c744208095090222f436688a8890322c4456847709f6199ca22883f11464bec4368829113a24e417c91ca863b210404a84810ac6131c4928667258e562c18e83fb0bfa050c4428911227a20da263c563108202548c7889902fe131c49f893108ee51f442444c782860524263890c8ac71ae429e86b9002e0094068801f08ba03bc3e485190a2e1ad404a85632c76180c4768831119a21d22b1c0950ad2156c2b188331eaa17ec07180e722ee20c22b1c5690ac658ec30b483388b63d5480690091dee038c247883c8d731ae43e4c095090220dc48a88df11091ae642080952b82223435c820510ca051444884d1126d1ae6ae080950d72213441284ed01c6222c47d88868d73210404a88b3107a570441084ed028a14b40bf84a70a6e12244618721015a4c9441993570c62550c3dc86b90f91230e34c919c9167570404a88df0a5a05fc42e8145023646d45bc872122fe) (ReplayFast.packedGroup 6 0x369c1b28e0700a61aa470140499abe00046ef85a70396138c26c811502c605dc7768dff009203f46c888b100a6380ca1e85870d52381a029c2a901a90126254897f08c62582004cdf5045e011406480011bbe12a46bd80390512074c39587330e5a1c44375874f0092014c6af80ff010e00248a38dfe801300e406481d30e661bac3ca86f50e621c1c3958711008a00240b18083000a001c0658463024900261ee8d4d094a369c051836506ae381c6fb80090fee187c701400988f611f4259846301960014004809f010657540cb816106fa1f12043c0ff2b5e021c0428d9102c6001c6d3836506ae381c6fb95d506ea0e7c8a782b50605014e2d38df51af60a240e581d1095a12ac123806718a60aba024cd7b007203246fa822f0512074c39887771c020f3c7008df5045e01140e884a9095e138426c815f0092357c12981631b4e0d9409c8e070d22014c3408dff08fe3062024c15f1af600046ef81cb0a3e146c25584af00c60ba41878dff009200ac96980b8861f15e46bd8039019208bc14481d30e661e5402284a908d625fc06083f516050ba610f8da702be15e401c80c9045e0a240e987350f021ccc37a872b0e2201140008ddf0236045c89c8d91062601246ff84b51c0e0d646fb82e91c0a166c2db83a7061d0ba627084e3033a0ba41c681ab28fd0c4e01c80c9045e0a240e987330dea44e49698d90808b03240008ddf0952138426c80451b4e0c4c6af83bd1bea08bc25f8e01068a381c348868119be046c5934345808a369c1de8df5045e03240e880011bbe0c4c6af84bf068a057c4768e030516150c2a5c04314c5150e47682ea897f12a41238bfb02362b8a1dec3131abe01146d3803d019200046ef84ad095237d411784bf048e4f5ca108bfb1bfe0dd42c184b503b2381c39885870eee0ef432a44bf808a37d41178da7007a032470095cf0e621ddc6fa84459c020f3e3418449077d0d166fa822f019200046ef83131abe018c0e8834511da380c1458067055e0d7e0218092868b380427084d91c0e1a443408bfc862701146d380c90952138c26c8071046a058c0bb8a4d15160c4c70384b5299637fa189c0c909b20114271807102ee369c0b18235149a00f40008ddf03a223b4701953f0e661bac1a28d7b06be364402c831301050d7e03881cb0a3a146c45885eb095a12ac25482532abe156a1a2c8ed1c06074405d829705d70abc0574045895212bc175813f00a60d1447680451c0d0d166ff80c91af607447018297091e0abc6214045819212a409d815f095e04fc0228d5f046a014c6ff858305d635ec01c81d90e621ddc1af87330dd61bd41a283f886bf10e433f83be868b12a41388df501fe020c043800501960b4e231897e81930c9c1a183450656369c7038df70192380411b82eb1af612bc25f835f1bfe0b4c6af42eb809656c2169c8ed1c060324700847f052e0f3a064c5872b21000600080c9067a0cac6fd83c11bed032610e84a905a61ccc37580c90b0615f42c085791bfe380c7038e0128824f5c6bd8d5f0072016c2a1808302c61a546d340c9843a03246bd82eb06f237dc0e78445124e357c0538001078237ec0f981d109c613646fa824b088636fc0d580d1009651fc6d381770822058c5284445843a0b4c6c8800105d60de46fb83c11bf61cb43a78df508860a1c1608304862703f46fa42eb819235ec169872b0e221cdc000821d05d60c4c6af805b03ee152c2228d908a972474079431385d637d449281f903ee152c003805d062636446fb81cf124d24961608d9129a624760d58dbe85d70ad40fc81f70b3e017470282eb1b2111161608df481930b4c39887770e561c44000821d019224944968e07123a0dd4222867f077524766df80c900020b4c3958711124a0f740e8892d095e12b44958df7064a0dcc02284a9123924b600082d30e561c440648731124a0a4c4958df70efa0d7c6d38191088a0fba1afc4a9095e01141af813e92570f7428f851d061a0f62492cdfb124a36fa1dec6790779249610f8da7078237dc1bc87ec88eb12d44bf421f895212bc022891c81930b4c23a8dff00821ccc375872b0e2208740f984a91abe016c2a1821f0106369c0af80c902760d941ab8e0727a237da064c0bb03a237ec14982ab2869028e25480c9019a028c247885512fd11d639986eb08ea35ec49287350f020874254892b1abe4f5c70092ff0b3a457c703492b8072087425484af00b6150c10f80831b4e057c09c49258092014c6af8da700b6087c2a1c0ff1be911d639a8781043a12a4027854308ea380230cc9191b4d150e254804f0b3a16dc34092ff1c0d0b4e169821d09522492000c21d03e612a427084e30722186400087390e5a150c492c5830afa37fc70194411af64fa41448df48a87000439c872d09c2138c0f983910c320b4eae6802d006600f46af8da7124a36fa000c4e109c607cc1c886191bfa0dfc10e84a905a61c443958001250a07f470085432b9a01040198dff27ae357a000c21d0952000402d95cd2b9e357c2c18e0127ae37fa168c05d05a207da30cc3270656558c6fb42d39bfa0dfc10e82d3125e07e2169c92b1bf637f41bf821d0a960b4c6fb8313000e24c2169c59d1c0237f41698e0506fe138427181f30722087425684af039e0c941ab83591b4e381c30c95d31c061ccc3ca892d1263))) (q (q (ReplayFast.packedGroup 6 0x1042bf84590142162c0e284ad095601d40518dad1c5a01441ad85d703aa07b409e8e128147010400082770392011403a821f01420a8c15c80ff01460d6c6d78db908860ba2051c04103920114000807504ee087c05142e9857a26ca15cc51f0a3a4fb46ab42a38392162c25684ab0476088c6ab8d5d00a2169c62981ec843f0d841528dad1aae08ec033407584ee18c401d8459014212a427184d9022a12d40bb821f06aa0a94535806700ea08ec1d981a31ab101d60e28d671c2638b403a810b2bca075210fc4d909c604540bb827701420c9c254836d043e064415c8aef145a0a8c6b38e2d01fe0754377959e854712a411d891504460e8c6ae83871661087e26c84e302ee12a47118d69122208ec52c4129896a00ec00080a10952064410f959f0de61c14094815f012d087e57782f90126509458a41ef82be52b2020c61f0081075615e93fc82c303ec049805f1b1504f631280858e861f642cc8c5280830104a1880bb05610106124943109520d841aa82a507ee02140208e131c3a36ac6f18e09091e12d41118c1c808313842718085071e092402084b51b5a36a46db848f1b4a088c1bc8c02810b09242c581c909c2138c2d39411284250f4173838c808350c413882490076000405084a90082307468a80311b5236dc17b87f28083092425484e109c6123c7078e2b00820e3c6f7822306f23012020c2490b16072425684ab0b4e50442b8860b287900c62bf84a9183a449468a878d0daa1cfc7058e2b05ee507a000c4a90002372c0428031008250c422993d705460a941b1836106aa37fc6bd8e031c0e37e46d38df70afe3b9a020c0011b96021410f8e0703aa01046ff81ef027a05820f7c0011b96021410f8e071c0237e43408df5047a1364270869105d235ec0208dff0b22380c148848f183e078463a41618002372c0428031043e381c7008df90d021364270869105d235ec0208dff008e07c40f782a50486380c0b0848f1bee0cbc66b421f895a12a427084d90b2a0d8c10f41d58002372c25684a909c2136418181d51c0e165410fc6930ca907560208dff006236fc10f8da7096a18c41818e010952138426c8df90d220752181c031010a37d41748d7b1b7e087c6d380411bfe00ec70085770002372c25484e109b20d8c1aa8e071bf21a446fb84b5047a1a0436a8c27224a07740618c7e85d300046e58085054603520eac3470d02337a09ec4a906c211d46d340418002372c01ac4a908e500c66fc8d5f010a00046e584e309b207546d3817702c600c4700813d006a35ec02682a30082565454283471c0d00d60008dcb095211cc6fa8d5f01fe04f40188e010002372c04281d51b4e058c26c84e302ee08ec6ff803508fe123c5428e03068e23b4703413d806238046af80011b9602140ea8da702c613642718177095213841b18e070d221a041818ac08063357c0008dcb010a07546d3816309b2138c0bb8df5047612a40188d7b027a091452c82e906c6381c181c4b508e637fa174cd7b010a00046e591af0e760a946ff8e03091e29520eac4a9095e01441b0813e827b377c02d802f1bea03fc11d808502c6020c372813d02c237dc19686ec82c312b425784e109c6559c192413d9bea08ec04280011b960c9c1aa86ed1bed00c60008dcb0b16357c6fa823b010a138427184d9009a0a8cade81f12246091419383551b4e05dc6ef838f1bee00c40b186ed00b60de4372877114c2020c17f83b8810b00046e5808501460d7470386ab1bf503261bb87fd0fd9028e28e851f07b1027e0ee80ae810b00046e584a9095e54f46fd84af095a147428f83d9064a0dd41eb840f070e377c0428d7b1bea37e42218da7067e064458e40859bea37e422182230002372c0e48ff71c060a3c0428453124e38046c8859d05824fda042c0011b9601346fa8df9088612a42578d5f010a04f46d38163067e2a0a042c4a9095e138c26c95ee80a71674ace4049858654d2022c5a1014501062548052801312d42478c72800337e40e880011bbe072c06480091bf637d42218287045e01142d380410e621cb43bb874f010a0c0c15a809f1b220b247028049014712b4255858518c1027e2d38dfb1bea110c254914f223a0dd412383b91abe057c0b18da71b7e246415581a2810b37d404f8d9100d237ec2218085056a0c1204fc0fb01fa35ec6af808780864ffa042c5a70426085c12383751abe0ee407f815f02c618646bd40419bea08bc0048dfb050e03240e981d5008215f470140459bea00246fd828703a20114024c2ad015d01062548041007237fca208d7a808b01146af8df5001237ec1438e0103a20124025c2ab015d01260008ddf00c637d411780c9001237ec143857903aa1cc43bb80430122057c1e740459c0237d411780091bf60a1c0e884a900e2094c0338049055611fca208dfe801336fc6fa8009008a581410f8da7007a032411781d30e621ddc0008ddf00c6010c0498091048e057c2224045801237d40e884a91abe012c0228e0104a60124029c47f260a37fa024c033019208bc0e987330dd600046ef85b9009238142ab8d9080970a2c0298e02808b357c019822f019200046ef81d30e661e5437580450092364425584af039601a4053802b0096369c2d380531c0615f49d688b11bfe50f42348587096a381a024c05901fa0212022c0450092) (ReplayFast.packedGroup 6 0x976005833b007e0954254825d06b60d5471b803108e638d21adc63106e609dc1a3c3f5015d097601b803f04ee028419382a506aa0d1c7168ddb047a021439587350e7e1e048af854904b90d1e2ba81d50e861cbc3f181db068a373a152c5751c76388c0ea8fdf068900fe13b80a104aa0c9c70f8e1503aa1d0c39787e31c2602146e683631c420a9470d859b0aea00fa152c3631c42072c2d382450b1600c4a1e8e19054a43f21a2c59b007d0cee005833b088636b470984431c5a064401b843b08860f7413b80a104aa02ec19384a9057a07543a187470e5e1bd4acf913901fe0c049f4834506ba11cc6b38e311c4e090c0238128868b374c1558d8d05ca2bd219dc27701420cec2d383451b7236d415e81d50e7e1d340208dac868b064401b83dd04ee028412a83270a3e14741f7880d0ef61de43bf83d9062e0ad415e82bb0e5e1cfc37a8d9d04ba567ca0c854501fe076c6ba82431bb50cee28f83dd04aa0c9c28e833b07b20c5c40682b5057a0aec10b80691b390cee1ee8277014236e415e81d50e7e1d340058dab04ee095428f851d07ae0c5c19d8411042e08440348219225a362a19dc00b1b560c5c12a851f0a3a0f5c13b80bb0bc646cc0ee8211042a36b417280631b16355c11d912c8017095428f851d061a002c1ee83d8865f0ac4057431384363792188c4ad095649aa181c5ed0bb20c0a187c24328210a8e2398dea83f3088c1bc859f03f1087e1138dd6841f07a4057400b84ee0284005820f043e373c6d68e231bca0d8c15b8e310676448412b421f801609dc05083270072087c0858dac841f002c13b80a1064e083c6d68dcf006e042c10fd15321b60972107c00b1b5a0744005830d04ee028401b810b041e1d743a281d5061e38b2107c10b006e0c3413b80a104aa071405d832706760c543f685510a9a09743a1800d00ae087c10781dd03c6388caca8e30841f09541ba80570a3e147410782e507b5087e0e5851f0a3612ac25780b9005606760f380ae80170c3413b80a104aa071405d83270a3e146c25584af0016087c3958085054600dc085830f06760c543f685510a9a0dd41bc837704ba1d0c006805700f2072c2d5819d042e085405c82e70056078c6e9430f838a1d7c3ae87452132097412b85d10a9e0ad415b86dd00ae0c0c6f38dc91bde0a940574303895a12ac0e585ab042615c40f2836f0b1a3762151c32704ee0284005821f0e56021425684ab1b5e368c0e4836305461d743a2909904ba095c6db85d1056e16446d282e98b5615c2151cdbb0c4a0c9c13b80a1043e1cac0428da30e9a138426c93d1062250146d283751b620674a0d82e71b16086412281dd057644b434883a11871087e39f871104ba095c8f6854d056e0c4418a83750216362c0ce8da48017002c13b80a1064e36e471d810b043e376c042872b0e7e1c4412e854d0629087e13b80a1095a12ac0e483631ca60cec3b0875d0f021d1484c825d04ae393c2e885450a920adc2c885711be2169c725803f847a1a042db400b84ee028412a832709520af40ea87430e7e1cbc3a68449001600fc6d780851b460d8c6dd803108e636ca042c039045e074a01fc75b0e5e09dc05081c5064e00dc085833b0fda0c541ba837906ee151c2a881db001a015c01f8219284e01e66f38df306c6372201fd12d007e36346e48dd305ca453a005c277057a02840ea873f0e9a112402087430eb61cbc2eb81c5064e002c6da8e371c9a00dc0858363062a375c2a3822f2169010611e83048017189419d83151b6a002c11e859b0aea1a043e5403f807e09140ee81e31bce56546f9403f80ce509c0f38de7146a37ca01dc58b0a3e14740208031007609140ee803f22464fb201fce0b0952138427184d902ee0a8c6d4890506aa12d46f0838f153100ee0188041000202842c581c5010a09c40f6805109b2138c0bb857f0076116419384a91ac2382c1518da902c60d5425a8a591c12042c36a95d7007e1c0c03c86d2810b00c402080010b16087c04281ed00a2136427181770952382c6d4890521f502160e480450afe116405081c5095a12ac1528e110bae0a8c1ad8e090c4a021412e42a39c16383425484e309b205dc6d48905096a0644516421f808200c425484e309b2087c0bb8da91c16383c4828596843f0104018821f0176459a10fc58b09c613640f6805102ee01d46d4813d895212d45358c7302c6123c7154075895235cc0048d56806301042c58001095209dc03a813d043e35cc247803103da31cc02884b51aad00c66b9848f017600ec00080a10562459c1aa83f71aae00c46b1421f8176000413b857f0952138c26c80ff043e0ac48b3835507ee05dc151823b05d236dc25a816314b10ba613b803b0142123c2ea90fe854700ec0508e2b1b5a384c2478031896a00c210fc4a903da019c028823b1b5a0024715413d80020774051c277015d01d60008277008215fc22c80a1039212a427184d9008a01d410c824503ba028c09e8115096a05dc5358163121a35d46ac82b70b3e07540d18743073e1b640fc413d848a08640008277014204f41b08db91aae096c6d2413d848a086400082770142087c2eb81d50e9204f46ab8d5d06b61f743128d62827b09dc05080ff0279087e28f851d27da36e209ec25b05d2110c6f340a39ace38b412d8de480eb0724022800104ee)) (q (ReplayFast.packedGroup 6 0x1bd40658125007f177c91b400b807e002c6d6403f8016001c000803f27ba0fd4711803f0322111c02e8007000207349ee80bb07ea0acc022800b007209c404d808502520c9c1f780a10ef504a610d821e810b0c9c0428dc903a61cc43be844707dd026e2d5831106e5021610c855703f900fe04283dd0322026c094805d000e000405d8255056600fa12ac1cd008a0dcc18885ab03fb37241198dec82530a3402e803900160c9c6ca91390de6028639793e91b9d026e005805d00720a340038001039a028410d832703a61cb43a7809b1b29028e14680ae81430a3405d8d8d22721bcc36c80a11bae014e113805281430f7402286d6813703ec1608306810b021400583f51c45021602e800b098e373a02ec007000207342f2812900160c9c6d68e2900ba38940428e2305360f141b193dd0142384c7188d951bca042c1c0822700a61d64aea4085801601747128dad000e00041468191010a4f746ca80fb12dd02160e685e5025238a425684ab03ba07a42b885ab1bca089c15f943f15c101760038001039a1794094800b1c5236b425684ab095e0b841e18e23051a064402e81dd03d2079c2b885ab1bca089c57082c11b2a02c4015805f1ace03fc4b6405d87860b842f281cd095a12ac9ee8af51b2a0f2c160836d1bca1654174400b800e00042f281cd09c2138c00581d1010a09c4146829127ba04a405182e104de0f0c1e58019013636bc71c8d971c6e38541818037047a071c0858de7071e0b0402e805306f2239ca7140a38016147c28e80a306c60d741ea4129895a12ac2d0858b0ae1028e27084e3000e0004005808504e20a3414880a303e60e4411184d908921a3c0948e3d1c66114433f837f19d904a69ee83c50c3604a20e1c683290104a627084d90d1e138c0f98391038638fc6cd8db71ca238741bf82d1013a017401b867f0216242ca7140a3a7ba07440e684ad0956138427184d901460f14050838d00f2378c6f48def0d1e19fc1bb85911b1e0b14a1f8c9281470db46f383170fe9021600580070002021414d80ae8143138427180a2810b002c00380010bca073425684ab010a16ac2b881e50b2a460c9da40858016001c00085e5039a12b425580850ae207940f4858b0142019a042c00b000e00040e68327095612bc2d080a1010a379c6d282a30886064401b877f0efa1bd43a991391b1e02c49ee81e70056017c18580ff1ab902162d08599001602bc05080070002073419384ab095e0a7c0ee81e704ce09840158057010a017c09482551b5e36d46db8d57088615cc07f802f06161d443f186d90dd216dc0fe83a70105095626c84e302ee06446b4891101fe254a094c4d909c605dc2708ae114360afc48a83cb071e2b941bc8dab02c6358a042c2b9025209740c8877b0efe2b8436c86f5057e07f4042837507960952094cd97025238da15ccd8b025236d212acae515c20de41608d928143088c11e8dec810b38cc6d8913b1b31002e00380010bca073405d80a104e209541b982b300160c442cc85ab049a116c1b4800700020c9c18b83cb057202146e88da31b92374c0c8837f15c90ae639587310e6e1df415182a51c6609746d842a5857e500a151cde71b4a0976221825b83220fba12ac3f5014104a607d9118824b36dc2478db28143001c00085e5039a138427193dd007e0f141b780a101471fd41e1838c8143002c050824d08b60a2447a80a31b1a0b046e440a39b9212b425584e109c60d642c68dcd071e50fc1bc8bee807f001c00085e5039a0da41b983170fea002c050803b85120a346e8400b895a12ac99840078176002c0038255007e028a005c00b0076001a050c24d08b6019a01dc3550075012e1fa85e2807709dc12a803a804b13642708691047a2bc43408024807f186c1584039807200dc6d14031847a373a005c00b1b56001c018827704aa02ec30d832e8063095413b8031007702ec30d82ea806312a427084d906c6384c71080351c3200ec25a86911c3608f43408c2703ba31fa003c00b04ee028419384a9007e012c018835506c6387c6d58de31c26388415e85d703aa00dc2cf82230e860b2c36c87051b26500c9f88e17000e370c22681ab037e057c09284b508e63862018c03f001609dc05080311c3e38546f182bd03aa1cfc3a68e130886088c1824031809600fc13b80a104aa0c9c254835d014607740f3825b006236b47168de51c6207543a186d90092359c09484731c4d00c601f804b04b60c9c22180311b7237c415b880c806300fc025825b08860d7413b80a104aa12a415e81d50e7e1d34020825d1be637b401882a284bb09dc01f804b04b6110c15e80a103aa1d0c36c80a303ce077412a8327044601249f88057101a024c15c425b86ba09dc05082550952379c71d8e3d1c46088c152825b1c6e35a401893d71c69095e71884b51c4d012e01f800b04ee095405d832704ba095c025425d84ee028470f8de31b9a075410d943684af09dc050832704ae376c6e78dc9057a07542cf87430db2500c1e08dd284af09dc01c82570e56021418981d284af09dc050873f03aa37c415b8256807f002c13b80a1064e0cec01f8daf1b5636e46d6835503aa0df46d1403f80160cec01f827701420c9c12e835b07720d647298e31074237721dcc277014238ec7118dd1074307541bed14501090d6e1ae83551c79) (q (ReplayFast.packedGroup 6 0x35a46cb80ff0b79009601780050012002c00380010a3e147425484df09c200d40128271051a021487e8daf1c6e164404d8e3503da16c402387e91ad20b6423f83d5182e12d41ad4025801200d403381e9000e000414f8679005e001425684a90c9e00946da8dbb0d0236b2012c679095212b4327803103222bbc31a8129004a38c201ac02f03ba00d404280ae813b0b2489c86f1060d02161468079852238e2022cdad1c5a388c6ca8191051a0b2457a403583ba00bc002800b000e000426f84e109c6136404d85b125b6090c0bb80350146388a01ac4a9006a0a343418e36806b19e401a85e30346115a018ce371c461a0471e402f800a001c0008363005e011403c80311c9101e614d85df059d011601784d9000a0d8c2708691000e000414d8009001612a426f804521fa309c03c8591013607b42d887e92ade0fc461586cd182501e66db8e51096a390a022c02f06c6001c00083c505360014004800b064e01147248db71c9e38747288e2b021618942ba83450fbe1f9c39b87110dd6575486e83751bde1fe41218d9b1ae6058c454404583ca001c000829b0db500d61da89b714c100c672886811c5500be2548473052217b426c800506c61384348800700020f1414d83dd0012002c0178031091e39147208e191c8e389c2e9859b0ae6071c312868111c61f2a018c06709b2138434881d1095231cc63a82570062394c7268e471c42174c2cd85730faa17d423f87eb1aee1cdc12180cd00f100c63408084805f136427086911b6a04946dd8dad0d0231d2002c0090016001c000832709c6136430f8035000a0a6c1e28363286205dc018829100ce09140228db91aae36cc09285d3005e04f2022c4e109c60e3c04e8d6f1c32389c0228dea813b12a42478c7314ce12d412b81631aed00c626c84e302ee00d42548db71ae6390c70e8e511c5600dc25a81632bae296438182450dda37ba002c61f006a002400584a9000a0924a188271013a38e46d78e3b1c6a15ec018848f0fde028460e87750236032c71140cd858607e2065c3270a3a1384361955708921b2c1df409d800a092430f8035001202740928191019a12a4577846315d10276a1882710492011c00480a1032205844d140058c3e00d4004800b000a0a3404e8d571ade35cc0c8848f01410276146861f006a002407f809d024a064406540cd8d5a390a065c0af03ba25b204ec28d0c3e00d4004800b014206446dc8db7005e36cc2bd8030805f00bc07f87eb0fe21b7c39b86f50eaa012406583071b4a027415a82450b4e44746c540a195d6077457f40059c7235a46d78e3b1c6a0a4407f802f0af6123c01887ef0fe21e4437486f50fee032c06680050236020a022c16306f22982004c0070002011405080750011048e15080ae8013002410d82231b9d0286004821b0446373c0228009044e0894111800b000e00040e684ab095e02846d68e2d1c56359c714803703220b0c0239431006a389c2bd848f00622c443f882630dea00ac89c805f1b2902860048227044a088c00380011ace388c14d94311c5101160048223052238ac1388009044a086c11182191b9e4ef46b340098012001c000804501420a446f780c98bbe154a050c045095211cc00480a11bde01140e88da5006e002c6f88219064e37ac2bd848f00621fbc3f887910e0a1bd489280791be606441ae9139019a2bfc6f18d8f01fe079c09181ef1ab902860228007000201d614f80ae808b00246e4822f1bc900c62e9914c80130864005800700020c9c2548045006e0024018956b0b4e00fc47a8075045e08c46b393d71c561f6c05087331b3a391437a809d01f6123c06540a189524f5c193857d0fb6174c39a86df0bea123c71340758b4e00fc47a82192ad612a46ed8d8d01421fc46ec85d3019237549eb80748193032409ec57b0be900fe0e684ad095600fa050c0fb013a00dc0e684ad09561bd43ca80a11baa032489280cb1bba23d42c685df0ae10326247861f1bb1028625491468063002405080311bad028611782331c5101d66ad823b1b9d01761638b0c8013011410c800700020734254805d0136028403a830f00c6076c16c821504c6574487e8595019238e471e8e3505220022064c4e109c60f141c640758142001c000805d01360864064813d1ad235cc6bb829b052243f403a8d6e827b028406480070002017404d80450432138c26c823b1c460a6c87e8e3102ee38ac7138291027903261b18d690476388a050c0070002017404d80450432002c0e68327051a064405081fd06ba1654ae881db1aea35cc6b18d67047a110c6b880c92ad600d46b68d551ade0b64164848f162107f6146809b039a083cae881db1ae61ac46bb41db895612bc02393f8825339243588e4c8143026c10c823b047e02840c8828d006e0d747098e29038e042cab580351b2a04a471340a1814238c2094c09d00b244e422c910681431ac4715409b839a12b425585df0b2215c202ec5a700ba08ec11f8e28810b12d4720405d8b4e01746b8823d1acd017610c80070002155402381ed095612bc0e6806304ce00aa022c0450b4e36d411e8dac808b0c9c0038001008a01746ab823b1b5901760e684ab095e011c187806304d600aa022c219039a12b425584a90072368c1448233046236d46ab956b0b4e4f5c6c58db3013a03ec2c181db0e66) (ReplayFast.packedGroup 6 0x14922a3d1bb071915162c585950d21150e1099411001e57ba292c995236246ea271c14508024c92264cbab0ee62e7220cccdf1a062d6c5ea961f1959105e420919684b71a7c12d4205840a2f2420b8d15084206ec6a086990d9634a469f90e512fe146469c841919ee1984b198ca301ca180c204883d0d81105e3668d41040a2f2436895c91a7d0ea620b9602840b138c69f820509922ad45a783a91a2a138c69f817f037a2d84293851519ee34e40a48b790e4245fc41095b718e5138e2648ab5075234540de8b610a2e1b2c6a0841b241e25fc6948d3919ee328c26fc4ef02924cbc32e93a0899325fc69c8d2901c6051429d84f100fa11dc95784c91a7e19ec41744c9828a13c403e8d7f0b66038c27d8693169e196c9d092a484b7062421692cf04b6433a1d4c9370da234fc49a86cd1a82199c1d48ab509f62d3c1f2853318621eec92c8cd4875313243688d3f169e05fc4bf8937126a56148698d39183a335496380e307ca0c041d483fb261d136627d925889931b346a044c7837246f490f44bf873e0eac6828c3719c10b461688a52895b0b9488e447d895a11f2259c0b7079912b688286b889574e9497244a5816e149223ed3a511de527c264447b8aba537412b447589fa06e40a68172816701ac26f80b30a4911ae02695b285770eac7d1412587ca2882065c1250196289215bc2b705763d72234c51907b11116254849b2a81110e3138676887b32e41d38a8a88773b5c72f81631e41107e8328f29050242121f7d0831e4e0a04831429584ee0a34837427b87420bb2139c273052a09ec1438fd2852b3f0c13a8fc084e73f247ec82731fd10a0e0578fa9052a0a0c13a828f20410a0e817828320290a567d4936d052a51ea13cc279015d0f3e1e783ef1e420a3c79a43ef85320a3484043cfa0f63ccc14890a4877b18843fa824c8773051444387b908a243bc49043b58a5223a21d0c017287d0e0600a8027027252121bfc53729cd0a1683582851e8209dc8394285851a09d478f4279850a09e41bf827711f50dfe13c9071051a3c6a13cc28f052209e4789437d8036003c09f4377824214b4a30921884fb23dc13e4375808e50c49aa868c86df048408c8ac2852f2344260427f81862c8213ec27d04fe0a5c5b9427f9dfa09fc787436d8c622f9a1adc35b1dfe08c4730435b845e08ec72d43558042004c067432f865e3c921a2c01119090cee1d8811909e6315a197cf4305163c0a189c5552565043e091810f23010c461f980ae861f0984057430b80fa2da2183c02127910c0e5ed813e85d30f4431683d685a329542318a58859f0c7c31742cb859608d411d902c859741fc118903c858f20dc05642c596da30144bf8c17183a308c0a49498857f1a7c8e842b9ab722dea151c41326f50a8608a955884fb23dc817906704fa3caa14fc0c10e361eac14dd2bd249109ae13785e9031a149212ec17f0715096e27085e084af519c8f091da84ab06e4a2b423387be04844f5821fa1aa482210ac4f10f3a1c3496e848283fb0b8c02f81ee83f30d74a4f41ef816203c20f2c579047242d20edc64d0989074e34d869d0c2a266a0e8ceb90d523ada0e3d1d50b2a56620d5c713099e49020c8c0bb0bda0aba0bbc2332525058600792c8827b04641d7960c825313fcb1b4039a4de00e2092c12102322a92091c0112569042e8b28392819b046403e9252814313dc05086470d15032e08f8b3c81470ec408f86391f59027604e8be6814316242c384c0813b161c349409b9fba04ea042c1b917a9019e27a914a80bb191c8ed40458da22b6a01fc4f9229500ee0a681b9035d00e639d80358b2a5682018c0512b6500be1558025a6d202ba005c4ff17cd002621191b0800f10a497b40058062002c28e84e10d860c9c00480050072009401781d30e5a1d3c3958711000e000401a8439088e11046d78e3b1c66371c01f803b1b2d00fe16f81ab079610dca898e14806b0c9c00480050072009401781d30e5a1d3c0058007000200d46dc8569061650346d880ff1b16355c4518da0806b0c9c00480050072009401781d30e5a1d3c398877d0016001c000940d04b638ec6cb8569061638cc07f8d691146371a018c025068d00be012800b000e000401780af00620a843104031804a0014057800b1bb600bc6d180390012001c0008dd1032200d46c68031007e02c462494548063111c0188ae71b924d94876403f9ba20da41268dcf07960b6c221805d1ba500ee07d803785920c1a01ac0fb013900be0028025005e0d1c05d86d6805f00140058da3004a00240038001007e169c6e481231ba2064401780319bb60b0c570851d09c21b0c57984470d7e57646e982df1b1900be2e1803e804b001447a861f000e000400288f50512368c1388009004a00bc6ea8dd70952138426c841f1bba1a2c9e3402f8bbe163c2fd402585120014003800111ea00ec138800b078a177c0e684ad09560094628836e804b376c1268c7b1b1a0b246e784df04064b6c1f883c3078a374c6e6843d06ee3242002c00b000e000426f84e109b2001401780250062077401a828d010a38ec04d85b1040631ec12180451b2e578448882c92c6e29f201ac09f0063002c0048005005e009400380010062019c14f86208063137c2708271051a021487e8daf1c6e164404d8e35006e07b42d8804710f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0a30cc4e9100d174e67f89ed1fe633e22e4c5550b9256622c2c47723e50236097808c885b461409284b10b0a04ec540842d151a0484258863d291d10b609285851502174c258858502760494540811b0d3e495c09284b10ca63eb431e8af7085a32341fe8faa8ba74a8c92292a3023614b425883e52b4630cc8ba8af68b0b04942c285d307ca291455e89671fe62ada2e9c12523ce29f455e85bd0bfa259c17d849f156d1616092858523ce18642e98bac8c33479c08d84ed024a02641cf816917221c341fe878707ca112c17d89968ba755e4ad24585824a479c2de85fd0b0a324c67f89ed1cb233e22c2c12523ce10b400b869f03123f1496783e50ce219b42d8811b09da12c41cf924302d218c4385917f0326049c05785d307ea314c0f793c10b09182e30584408c2b05645f1460b889210fc7f544419fce11047fd45f58a5a23048c884b88bc309bc00881ec8bab430c19245d387ea48ea2dec42d219d16e636486c709ca572a2d8d2cf085a13945f545ab885a06241ed45a196c6267c5fb851317f116760218569a06e0342092c5690249162607282d68b030ab423582b08ad31a7c97886670c3a4f9a269c5691ff10bae15694db05610a0e1568282835709f4175412589a616042c48125258e0fec27d90c724e618c42d981ab150a2a240448a8689a716042c4869f25e217f4ae48a39147a29042698a3e8b134b1c1fd859d023613b4333878b218e18c444387c10dc605a433392cf230a2d945d29019174d160627d8667087216040cf92470a2e1b141fd85890b3b21a49b945818b02162600b84fb218e49cc92c86310b66217c42d808910ad16167d986a91f61160633392cf002e13ec333878b24b222ac44d9019115d15a62248fe889af05a490d921089a70484afb41ab82fe27ac0d590c0883301c44dd43e38f0648421c2c17f028a45cc5bc43838912039c98b84d3258904961ef812486e310d48b741f386e20e0c56081f3083232b45ea8401070a4614681839f02fe351407383e5261e0bec4bf438586e2153c0f9438383e610641b88cad0d9a352c21690cf1a8a17f44bf8e5904090dc636881f3883200d46908c9b07c62edc26b8035154a05140bf84f3230a346c675886701ce101c32e83a70e421c8c91c9353219245fc3e8876d182204540658071070a0e0c66281f3061a08141b895f90bc50dc61fa81dd049e1a1c1b843e387c6155e20b853d04b51546072853709e64aa423b870924464e7c3e444d7806a233220cd1e70832135c2a7c6cd1a95135e3688419a3ce0f8e01a88d6858b0394afe41b787c602ba01ac2c5006a10640db8ad888330b1401a82050832463c3fd8b5d16621a640de963b168e2d5486f8b14883325fc162853b033e00d45ad86cb16ba4dac1c4933f1eee10645a38b250ca62d540798b310cb61c7c277863701c611dc6cf814909ad10664bf8419058b00d40db8205037a153cb17963b058a115c4bf8035036e03cc10280c107ba0fcc0d780d501c23af22a7c40f2c0513762e681dd2b3105e69d482ac829f053c0bc443da1c258c42b843bda75611d20d7cb8f1fe632a201ac205006a06bc21081bb16ba2d1c0c48fe32356477c06d8b3109ba1a642a0851712fe2d5424490df254e2c543d791770f4a229458141af806a28b456c814512fe06bc58a83bd16ba4cb4392871f12fe00d420cc205168e4c845aa43bd81c200d4102838929262cc42fe8b55265e122496141af806a479c5ae81af0d962d6a0d7c97f145a2d1c27d856916a900d61028035077a10840c4841303763f8c8d58ac3035e036c54c869909ba2abc2a0851712fe2aec24492a721be1ebc53d87a522ee229453543bd806a290c102803502fe2abc2c08aba806b00d41bac4130376115201ac97f006a0ef4102962f08aa103c1ba84fb0b0a0b1421e817f0ad233f422b83dd058d0dd64bf82050aae01f42a78584858b2f5c5e08bcf171e22fc5d541c78b0e26ea01ac3bd006a1134102841512fe16141ba840f083210f403e854f09f658dc162878b0b9a47543329599038e077432b42c596da05fc162454f8b12316c2a7443d8a6234bc5e0869902fe39fa1bac97f040a10e406a81a306ea030417a83ed1e4500d64a68034883301ec2c2841905f23bcc5e7876f19f910665c78c5b19510dd65c788df195100d61de841908a203541f8813b0a7a13ecb1b8439034600d404b83750b9a2394acc441988a210e40d180d5040a25fc06083f1087a14f420c443d92fe15441024419877a1a7c1c48f7729261064270860904d6186ca2f83b108790ef6b1d853d077a16661f993388b2f186c73543bd882210e406a81a308a20fc42cb813b006a025c0ad83750f1617348ea88e50cca56842c683bd04f900d6102897f018210ec17e8035299a2fec08c8e56806b1e2c2e691d52996199401a82528b2f08148f3897f0aa316141ee85511fe616263658d448b0f003ca6145858a622f5c6a3817f1cfe3fcc3538513818214c4244954b0a2516064bf80e31fe64c841ee87b708a21ca4abe457f88ee039c46d457d87da3cf22bdcbd71a0a55146574575aaba1da440245738d1a199432b4569828a13c429d847712a9156e0718477262d155e69a86cb1a65154e0c9922b021115465eb854f8d962f522a1c5430036084a2a6c5ed27e9150e27f963725f6150a292c42302a2) (ReplayFast.packedGroup 6 0x15dcaa940c589124bf495385fd01b6039453f842921a1028608a81192896334466c8cdd08c2030403e84f124d101de29a84a92b9213ec423884312d20f9426b89e102320eac5028a0b14224de423b848900ee27bc3358159084a2fb405088d301b6095c1c992a70c620c341a887ae80ef13c408c83e50a6a47640b4850103060604385870f0cb6198c32f917f0f3e02840c98257018a18c490e85f10bde123c94480770905135eae483e512d221144468189186e192c4f791db022a04d409691d522d628144d584e509e2135c00389d0897f57244bf8ac307ca12fc2a68ce106de081406081930e2e1c340b2807d1a691536ae48ac3097e14cc1f2897f186e34140a382051a6a030403e8be90e161c3c8bf87a50dfa49249d9850f06020bfc17d8497185232042a68cae8167062405945898c06162210fc64b043d02ce33580b2843f04cc4309151279a1a32092cb9117963d345e8403b8d9a049401d821f0ce214b421c8bd9142e32c446e817f2c221e22316c52d0c59087e36686710076049421c8a171962237417d821f158a480c06d8c70843f046c01d8125142e10e446e80c107ca087a338c6cd007604943388a1708722374afd8bd911be3522338c03b024a10e4562811b11ba0f9450b80c1043f087c69b45d389d229b22a1c4e9249d11b629b93068403100c2028b90813323948dd84ff2c6e0544335838d071e108c2a1403b8d9a026401d812504010e76505894318410a6e65e8bff2ac21b4c647420189fe12c4100866b02a20a6c4729251001610b48dd85c708460e3cac88670853708040a8866b09fe002418b838f11ca4944005963704265044007801922a203441b283670467187c3c74201853605fc10083e50cee0e7467d8cf5046632f21ced4530d0d080614d852d08720f94100868107fe174c21b846d07ea427c1ce8c210e2a26aa340c17f181233ec4f78cf50daa49222e9c4ff2c6e05fc29684b1217e45d4390811522fe066405d8c55015e0fd4130948505560ac4a2384730bee174c1ce88c70cf7475c9f745d3822a521425890a1096a513c8e490a684030f9427f96370a5a4754318820109ba11b467d8cf518b2174c269c5f3263d11b60bf90bf0e4202bc8bf8c550331080627f878b09ca02348ea86490cca13842e6963710de0e8400b8621239217dc2ef80af00aa14f42ee91332612022c1b3820088bb0ffc67d89ef08833fcc680429b87ca14b45e68999178a0304231844116e20c0436386f922fe1e9414d4441979a2f1423184e923aa18c498e8bd2887f19a43328c5284db4c2caad846c8133049401d826d0d9a026433584fb0d261a3c1f285b30c6210fcb218ab91562022455f443f948e2dc45e690191789026621f86810a5a12c4220817f087e1a7404c90bf07ca297455c91610e4243bc8bf8783033254bc90880bb015e29fca2383f508da4282220c67b175d10fe54e8c0919f6406467a426d824a00ec22e86cd04da23943408cfb1a02237c5d7426d91ca10e40df85cd0962475421f84fb2c6e4c2c437801707ca4724136843709ba401c348916084db09b42698055068d10fe21c81bf07f610fc220445d824a1b34472896908ba282a2a3c0c1043d113e18082fb17e900ee2a384b1037200ec227814d0372487c28c81ad0db30ae423a9303160d00ee0a681b9243e14640d6803b0a2a13fc12a96372346017c9d5941323aa0d9426981b709ba0b7ca5a46d786021b1a36ac30124561b1a369c39d03ea415a0c8c26103211b264f783fd13a11b1e03f93b28a8f1b342a3421f843e064a2a3c547024a1b1c3188ab912d203042588ab122c213a498e8abe8d8f475452e8ab912d2030429684b115624584274807f24d22afa2a3c1250a8e1b344728c3726ae18c444387c10e3a046c36386c90da60f7c90646d3940a40644d546c798420ecc36346c999a240645ff46c7984234b45058cd900fe56fa2a3c11b024a151c3189465110e1f0438e86cd19f627bc1f2920c8a8f049436685468ba7031c917454787ca151c2e98cfb13de33d44da8cbc8ba7051c1cf927f0bea174c2318cd08a8f475404b811b0d220fd4363845d0182064c38b870d2332151c9048cf488bb27bc22e8a048d8f30846968a0b01020c047534691823614b43638c5503261c5c38691990a8e1a4425c46c798b231bc22e8c768d3b0e7c1ce8a5c81672fb405984e68d3707d470594bb20951a56338838e8d2333ec2318cf48d0f1c5466c400d801a1d0cac446818cf60264a298a8e8cf7291c5e6845d178919de4f089ef28a62662004c151001119c627391652bd519560c484291cd9099e090881e822744cc0a8831702260e3c015941104ce16bc64183d88c5b461c9044207840e09322e9cab92b4633622a3c4ed112911760a3839f238910b633581510a8d049622e83df085a20a409291e7230a18b4a2985d28c5b0f7c4cb8bad17a22e445e5839507fa0bec072844b0dfe485a22ec42d105218b40928b9f13be05fc8f3918519563234abc845d19ad193e23b9223252118b6216917b07ca10b441481250c5a174c5d6462d885a20a409291e70c5a049421688290a5a479c258817f217e45d439090ef022a45fc3c181990176049c05783f50c5e03044e7921113520774aa8462f9412329417d80e101e63d92316cb91132e0bec5e88bcb0c4f03948e5862588ee)) (q (ReplayFast.packedGroup 6 0x2082092c81d185e03f45f9410b8a6a13d415982ad0156542a054c0a92a1504161d082f3097d02f6ab88708810b05ec33a810a80ef1c7ca36403fa4aa3d3a01dc6d107ca021401f803b00ee02f41028d0303e625fc38a86cd17aa498c6a54085807e00ec03b80bd040a340c0f98677010903de21a80f6812b10d43089395035e16e201fc095007e2f6c05e80770696041409881b9024a0f9438a413187ca1b3403b80bd007e041404a834b018214c429a84f5158a352469b839f028e2fa4278807d0e1649a48bf8200820b1b346834095861a00fe1f291e7012a1a7c29a80bd00ee06dc414839d026205fc38a8d3b1a561404082855b022a02bc336862f07ea00fa1ceccf919fe237c5d6409580ee479c0db8829139e01dc04a8a08836f14d421c81b584b63f720a9c35706b2476a084c07d021104c603b8bcb17220bec3138bd0824b01dc0da40bd807601dc05e81250862153a05ec125036e01dc098801708621ffc1ce815301790e76366894a817b236403b803b0d9a2b1408c80bc8367540c0c9415397da03ac0748189085e056429a84a9062e458c322864d0ce104c6217801702b214d40dc81b302a647e4098847b25e90dbe90a9548836f049403b843106de0e741ef81b72a2223621cec0770d9a31aa1b7c12508620c3603b87fe84034b7c0c941b58d9a2f62092c0770076049469f81b500ee049401d81f317aa31342a741b5807601dc09283e5195a05fc4bf88370f11049603b86cd024a4614658412587ca04943668077036a08046a141b582b206d2100c15900ee08040da82fb00ee35247eb8d368403056450b81b58ce610cc92689dd0a4651d40da41258d9a01dc09291851a85049604a91850249025603b89971406283c0bf847701ce0254244850c824b01dc6358201024a05fc655882b0e421c948bf871f2492329469582c51a75049603b8124858b180c162429b85f64d2a0e9c62517a106be09a812d25e903de0e9861280ef00ec03b84fb01ee06bc254853510e20a6c335882d02a24944469838f08fa02841c8800f003203441e583c1005d0a6e36683e506de13ec1d984a9061a0e74a5d821f02fe10e41ed844f086e1a0414d83e387fe578a1b7c30d07660e7410f84fb01e610e41ed84370d920dba1cec53509f611f40bf88b907ca1a041ff90bf0e4243bc8bf87a50f060e7429887152a5e45d40cc8a11015e045405d848928961184a8385ed09210ece186817f043e10e4ac283e508ba0adc079843706de0ecc38a8440876733ec6538fdb19b10dbe4f789e113a228441ca80e71ed10ade97d85cd10e2191c32080170a6a087c5ed84fb27be21bc15b944a861b005c10f84fb07ca0c341b788710c82191c1d983db179a2f145e9844f1fae2e4a1edc69f2c8d0ece2a6882722f10dbe07984392b0a2ebc4cc8ba117a610dc5c983fd072a03947b4430d861a22e45e68999178a2f4c5b880c100fe0c0436385530df204543d288e128950c3600b8535043e2f6c27d95850b9a4bec8ea88bb0956199432394b9056f50fc0b7862104a610fc46841af8d9a0adc27d882d12fe08141f2830d02fe4924389871921de1bf43c4836f086206ba1b7cc290dae34d2186d18517ad0ade366897f040a0f9415b8bd7061a1a7c9788b8f179e17f472c430d91722f5a15bc7151fe633f207bc6cd061a10e427d8fdd06de0f9407b882d056e2b0c6578c290802138c17b83b30e4d0ade1f2918501ef0dbc0bf830d08723f7410284fb01ee2b0c2bd8caf1a0a0f6cb0f872119c245fca97963709ba320207bc3e306de0c3421c84fb248e145c7ee865f040a17bc00b92f10bfa182430680f702fe198c54c8aaf14f615fc55d40f7a39200740e58023039a2424431894111e203dc1cf80e722fa0adc7af43e389f60f945f3830d087213ec7ee91d5247a0f6e2bd8caf1a0a30a487783e286df0c3421c84fb248e145c7ee8205116e22d45218bd7171e0f9433392f10d8a2f3c2fe86090c1a0fec244923d23922e741d5811907b61e141b7844b105a0bdc5b643db840a45fc0c980c112fd0dbe5d58b9d07561e1438587af0ed6112c26484cd09960b04251430d8d9a13ec343882d0872491c28b956d0a323f7432f8bd7158630a40bf83e507662f9c318843d19c258641b783fb0ece0c348fb915507b510f627d89490c92190cb1b843c8d0f1b3421c84fb248e145cab68fdd040a2f5c68283e50cef1c544bf4671909a05ee870817b0ae114061f285008cc705fc8dc87bb0e4a33344dc8cda8cbf14c410245ef87f64b1a21ec3172442108c0e5843c8a9b1b344cc45018a6645d226bc4f70c8e55ca25fc3a12359087e325821e86a30fec3dd421fa416087a0b4d1c923a901de01d807681431a242e0847921cd01de36695c900ee06e4afd920301b62f6c05040c583722f6a050c97f195e0bec1028d471faa34d203bd5c9097e01dc05083e50a662ae45588abf0182542431881690326492408a85112896118414f947910261e8c35992230be6031453741698e261c6491187a9018a229453740a1897e01dcae48533188a028405ec53307ca02f46968cd11a6203041d59509032618c438b87190eca1c343d4835302ca51e4452807b112102f603e88d509e201f466c893d127634f41d5847702ca4984384870b0e1e143c0c18181244645fc3cf92a70326120c24280df017a) (ReplayFast.packedGroup 6 0x304275889b24b63374b0b8bd2915700d466c9617083a2f3244dcbc5112b3fcc698477b8a56099c01a8635037a228c329877b0d962d2c5ac88b324b61ee405d9223268651b220ed16f2406053420e82b927b5099e44a852b113607cc06086cb0c6a228c329813b04ce3b84454c3f301a9228e1f8852a913714ac01a852b0d960fc432987f6912b1dec102852b07ba1b2c55c882118aa0c42295c3dd0a5622543bc8b3f1a2e226c5ed81b91145226e59f8d171a42226c451c50d1771226e59f920301b6343c68e846328da43e4a3c48958a561de43658b411a320f7444a8d2317b606e44478bba912b2d0468c80c11a22496c68f488f9fe6347a43ccd1924061f3406d80711a22174c68f486982de5772431c0c10e261e8c0c994f128f120461028cc104ba2eca3f7c17f058d0366a5580d8819b0ec406647e789e201f493e4703a8ce476c23081150fce54b2295c7790e062a9c68b83dd167e14ac1fa87ef1a1d14ae69286991a2e2cfc06085310bc617cc43087d11a3a14aca8487a90c62204435948619a2e2cfc553811b0a8e343a3f7c0c1198e04640c987190dfa1c5c38684f100fa1a5c8c687732b0e051406d8ced17da1fba381c779109a1de41ee84f30d961c0c2998d19018220843e88d1f1a22542403e926908c2512c1b28cc90762561a42fc15111a60e3a42dc66b02a20e3a42bc2c5258223f2417c47709de14ec0a4865d105e4aba426c6cb1551211e0f98b5a908b1b443658bba908719ac420d1cf119d20f607188370dee553a41bcc3f0d7e4a3a413cce5197e34340a3839923251f9e914816483a74a8c5e18bd10fce074c5d684f10d2e14dc1cc87091aca1f0a406c17f028a2032410c11b03261c5c8cc87ac903f1b2c48f47d9828e1d8a3bcc03b0ef114ae68b88a51a39019629587d880c313d4897809100c20194873476389da046c3b18192903b339c1d18c0c901b13b43de811b0ec5201e489803b11111ffe5db803b15b11ff64c6803b12d51fee5d8803b15a51fe64f8803b12f11fde5948a310276028a3faccc3073233a23f9c0e317451fc6a7b90b88fdf2ee41d88b948fdb2b341cd8ace8fd726b41f247e9828a05fc296811b17ba23023f3cbc300fa265a3eec0ad19d11f6e913816a8fab0c6c1c644a593022c145a888a516ad0f261e484a48f9b06e43ea46dd8a525872300c6dd0c021f323ecc52f04091f5627e91a2880b101456547d183e60ab23e4c07d1789157e2aa855e8f8f17e406a455f8abe17ea3e2d48523911eee06095868f5713dc320868a8f2b00649ac47919db63ce425a8f4085db104417647058b1a576a23dc70508f51e36161912700911e264e2803b12e10b06030910880a70b0488d80528f0f165434647859e1a3ccc1148e628eff032c541460d8be618323bec9111c4507be03481ee8d9326fc3648956865b0cac81a832d1f1d0cae19583431f4908de11b90411d2a090481c42378efa08d411b8eb48efb428c11c8eae8c2f13d423e4313a9560c4c30b477b96a21b2c5a947798da21dd63668b5e8e931d2436887fe88f711ec7914771946201f45a5476b8c8245a23afd40915cd0bde3af950505f60bdc4b646f38de625da3b3c6cb13051d864c186cb13011d7e5868ae705f225da3aec6d112ed1d6e418868c8ea727544f1927f12b91d264fd86cb13f11d1e7ac8f67066e3d222a5c54b04a51d16023943a8e672b2c34889708e631b4459c472781c6174a38ac44913411c1e4d28963010227fa382c6ff1cc603ec7384703967e1b2c5a04279856209e237fc0fd01fe3b1a37cc4fb0d251bd671e8e35096a36ba0fdc73f03f51bce36689828de3228c80146ef85864fc2182d135060900de87b80fd006d1bb62c792e68dd32c445a680e715a91b964bd82d385a625e236fc96d143601f457446d78b7e0ed2069c27101a51b560728b3a8da7257454f807f14a10c2e1858a3d00fe28ca364c9c701022672185c07b06151b16362941701c2039c4fa46c5931a2ed40728b888d87474c517469d8d2225f407389708d2303840718b128d0f2b54569846315b11a06231898e8cef2d4c2318b4a8ceb260c0618b528ce325dc0718b3a8cdb2cfc31a82ac8cc728fc52184631479197e284895c8c5b1224316462fa8462eca313c4fd0c4d18b629d87c70e421ebc6314627829a497a312c03b131a03045d9461385123f22306c0c71e7917be36589968b7313ec0ac8b75016516ae2ac96068aff48ac080457b9fe6346a2b1ccc108c632fa2a7c03b017e031c4f9454da2e64a92054c4a90151148e6068ff3181d14367f98d1c8a1314044d0808113e1140603e807b1815138e08d854689970fcc9a640bd828e19844fa84f108ee1dcc05e91d889930394a3644b981823032106c675041907860f085c88957078405744a389de142223dcea701f23d92003c189000d11769dc8f3a889f1874361444b9526118c54a44418a5a197a21acff3040903d621780f50869056e0ad961b08e910f608d862c886b005c9384433840609ea1f2c13b291d0f7e974944a87b74b2c44743cb89ea14d424d80d1024621221d9c04311590e7602780d0869705fca3e417b82f630ca04ec66b01390c3634f85aa83cb00cc0f242cf8d420b3a179c52d09710ab601a8b3c84bf54442b14201858257620dbc3eb126506be2c6825e82f719e461641318a66))) (q (q (ReplayFast.packedGroup 6 0x3114299803b07ba0024102897f123633ac68686990182091c60885cd23aa18c432486431a36122486f8c9b074218842f68a00848f13c40a386610a7200ecaae87090e1645fc9248d1b0a162922004c0090c62221c3e0871d023600ec1ee81930a9e012a004c11b188a0c9c01d83dd23aa025c284868d228e091c1ab83610076142408d8009062a151c95d89a10746278a18ac03b0ff2339406087d88013046c299803b19ce20749218ead1d2618cc31d8008848f39d473c881d08c633941d18c0a801349840b281810e160c548bf871103261cac2a7941c800b050427d866b0d261a3c1ac8365000a0544933838f048e018c4198009042500160a0800b000a13ec335868f06c60d941c64391910e590c08d87c10c4a56aa1c6c66b09f61a3c31886930b66462c01d88e5071a0e44552438d812e06fc01d850900763a0c7398e7b1d02046c1178c10800b050433584fb0d1e0d941ac800b007619ac0ac838d085e0e3c27d868f0c621a4c2d9918b11ca025c34a940f0b0e001428494cd07232a7c5508089154500166a880051ac105ae1d18081100a1da40b541a7891211dc3e187a30921063e27486dc81671ee41da400b8de602cc0c7800b168228c40a081a715ba2d64071849c834f14bc5ac848908f1002e37980b3031e05043668a250d9a1a6426984fb167619c426b8b3726421edc394842d1676069cac681430292180c5958b0d24a2002c33584230b8e0e44ac888d2885b0fec205840d16562c34928800b0cd6054421694a90141135e1fa80af166e229487c932089a72b443eb8515166e2cec59590df2bf62c3224ecb4b26421edc39487012a724cec59a88e515e511e60a09203243e036c29a8b4b04ce4a9c5ae8b290f5e19dc274863d257111ce29789a70921107641b87a311490f1e3179269176902ce05986f284af16cc31884868167057c0c7814101662d0429783c7163a095c7ee8ad101962cdc44e8b3a84af14bc1e38b1d07f21a64440888502be10741568535166e0f6c59d807d08e62cac335808589ae095c320808488e711dc27885390cc2051c95590df0e122c3491187c3085248fc35f8d6a883b2c7493f8b2b07522b9c03d83af2b7d0f1e1fa80af01862cdc278807d16760ec636e9269055a118478a40b382be063c0a086cd076210741fc8b29016614d45ae927f2c462cd403d83a915e502ce1d58189112e22640af814116961dc45ac89b509e2122423b8b5d09521c0c32086470792021459a92ab0e12488c91f849d0bfa036c0728b1908520bc2042c425095213ec0c4866b02b22fb404288d321ce0f1c2d49497016510760c7815f07620fd405780c305fe057c0a08c37166a2d2c3b88147073e13c43ed8108876306fc56e8bdb16ba1dc45a5872716b10ea633584fb24ee1a4c34783c70b964d6cac885350b710e4e0af807b0dbd01ae33584e711a601ac1c9887508f215549ad42a393b2332c5cc8cd3108632d2133d2030c4e1f3402f836523aa504a0c7cb390d9a2d4a0bbc0c709a5050620e852b04ce05041ee8a0902ee25fc5ed81bb132e05fc1f980af0cfa283a0bbc52b0282285c34c84a70a72099c5048531083a280c274817712ce570428c8a0f091211dc0c786bb0c06273c1518997075205fc4f68149298905de5048a0308c61a64258853100760f740af811b05e6466440783f10ca6297c1d8813b0d663eec2f88473228e11bc7d08f911f7a00b40bb477b896200ec08d877e8ecf11b436dc7a30f6914ae20e826702820f743658a0b0a5625fc5ed9471037625a4508899902fe319c4f083f7015e19f62f98f6a8a57099c0a086cb0a66282c31a8a051166118c3df87a91422122404494e10cfa1242282c5fd234110760a08748814704ec32980a284cf05041338980876328244b389df14be25fc294869925990cee23b910084cf1d9c0a0c3dd0a560504a388bdb03761134133833b11460fcc29a84f501aa00fc0578127065e14cc28285f3083a2e7c522811903264b541d845058a66350c55b8bcb19ae102c206817f027a33e46528c1f07b653ba1d8cb83114a2f4219dc2670a5605045ed81bb28e20f7445186cb0a0a03041d88ff319ba0cec55f43b1948e2e841d887c92b0d141666c8ab918ce2f3220ec1310e321c743d488150a0a57fca7486b2865f31f419795290db5099e295814117b606eca38826715b6228c1f98b27145e0354582803f024e2d241ed8b5700fa22745bb83431cb5099e295814117b606eca3886cb14622b745ac84a11695050629583f3083a228c44d80c10a5605040de803504ce1dea44dc52b0282570428c841d006a099c1f88cd71a5613a4b0b82a317950506295841d04ce228c44d83f302810aa608d8f8927061aa41548f868283050406080350ef7035405785f30ef5226e20e852b04ce228c0a080c1006a0f740dd88a90ca604ec44d8a8d0c7a0484770489b8ca6046c0c98ee11dae1c4c0bd90ef101a03f495241418ca604ec01a8ab719ae050408d84ed2c2e3e240dd8bca883b099c295841d037a00d45a883f1164e194c31e889b1692118c274931d16ad226e5a880bb16ae2d247fa934301fe174a3bdc6531df23bd431e94fb2632333a20ec06504ce14ac1ee803516be2d44517869911462c9c31e81d72332203c35985f307e62c12133c52b07ba099c01a84eb0ef6228c36588ab083a) (ReplayFast.packedGroup 6 0x2660a08005011202144b584fb028a068c5ed803507e202644b941a382820014044808512d605144bc815f09f611340068973013200d41ed83cb07e614d44b9897b09f625bc01f85f3034625d42058399065e40ec144907c834719ac416869312da187c04083af1d6502669b7927f075e25d4416896c81130264002814103462f6c01a808507ba0a7c044826108c6091c8478631076a1ee43df92230f524c84aff836084c30f740a08005010a068c04c8bdb006a0a7c0448b4501c60984b1d80a10c062c3a044c69917b600d450c8ad315ae1a1c244908f0c620ed404484730f7216cc2f692232a42188214fca2916862b545a6851509d2038c23b8b2d0cc2052420589af2b1e143c9534099800a05040d18bdb006a13b42538539010a13ec14f8099028a0aa45a2807d08c6319459183f704da035458080c31de102660a084fb000a021429c81a317b600d425384ed053e43942938ad315ae1a1c03e952d24d2174c3cd80c301ca1ccc2df8ac92c72075c1fb8098853f2d0c56a8b4d028a038c14f41a3800a068c0de8a27010a2864514824794564c843d787a5114a0fcc50e41a3800a11340de814109f6091c0d18145001a0aa418a83db07962d1403e835306c30fcc58043538be6030c02586bf1cc90c5601a8b4500fa319459142a9828a14bc34c853901c639fc20e850b04c213c414fc84108ee196c958426187e62bf20d1c08515ae05040028085048e14bc569807d09e2068c22681bd09f614f413083db07960fcc564803f0be6030c19782678d7e012a130cacd15a613c403e80350d0e09b409d811f0ba61b7407d8f9a83470504002808515a606f421c83f7188a068c06183b115ad091e042814109f62d0c56a800d16422d344208b770cd60e6459641918d66123c25e418382fe153205ec7bf0a1e29a2050c8a521f24e1a04cc4ed0a72129c58f8b1b1646118c0a3807d0cc22992042c375000901ae1c986df00fe289a025c5971cd100361f88004801700ec6618ff3172900265f685d4800b002c01d83dd000a3464004800d177627ec01d888e801b00ec664800d2406487c06d85351a46048468892090f72488ca368d1e801b00ec554811913f6003438b87190e1a1bf468884f100fa1dcc8c686bd19dd003601d920d13f50026005803b000a34640a08c451a46002468889fb08c600ec5dd817f07ba492438c87a92bfe012a004c00b0076001468c814107ba31144fd8d2310f22aa408d85471a210016004800b000a05041fc853300760f7405e80850306026429a88710c62028434c800d0ffa278c3fc89f502fe02b486f8721138a45fc405806a801b1a64438863100760304006819103261c4c38e90ef2446205435985ed048e3fcc3ee4247802e21c43238641095213ec4538ba3176a1fec23b90df25224bf45c480db0bfa098415b959705de1a242e0904483230304318803b022a512ca5c884908c24414007801100260a7c07793d910261acc2f695070d8a3b0c19b8ebe814321c429a84a909f619ac472925102a2185c050861f10be161c1e282ae8133026418a4183896202640c183650ff9060e01d8365030604845ca41838076151c1b28bb0810b0f741fc80bd00763f7404287ff027b15ec4bf408587ba0fe405e803b010a239409e87fd12ba197c406413d9fba04ec0df83f90a6600ec1ee80c1048e0e4431882a8817b14cc01d89f31a1233045d9869902fe06dc10285351fba21c43188d1310ae20dc64b8713101201ae15b81990d66185c0c8400d8076330c46f8b94801300140a080092406487c0dc95fb0a6a1b62004c0050012002c1ee806b010a01ac0c483f904e214e4299803b07ba04f4254853507960f6c1e48267001a25744f180bd13a90036138803b001a2a44551869910c611dc86f9223252248fc53a885101b64772006c0c10a7200ec278807d1a9e397434c800d0cc2051c0c087f52b0e330a0c0ca4910c500360e2807d09e2030401d8901196633a408c886308ee49a4236855324464a4491f84650302060c15e80df0019099e09e803b0ff22a7c65f8ce51a16030408c839903265424ac387170e3218c403d87650f520d4c4489478827b00ec6758cc5154a25fc686839900fa1eea042c77b096200ec3a98547153e32fc31e882680d714e401d8d0919822a8467384f10cc247643b981470a161c243e184771a2500260a0800b07f213ec1ee866b084a2fb492e83a91cde0564a9b80db001201ac09e8535010904f601d8cc5154a25fca668c1101820ebcac3406b884a056433584fb24ba2fb401d84b10ef604ec45e806b012e355c6d9850908c62a7a004c533007627cc6848cc11542303403e8119027a0ebc0b2850f0e12488c9538d12800b002c0a080050012099c10f83dd062a0d841b183658d3205fc01d8365058e02b4390837f13e90d960bf803b13c63394060924908c61c5c38c91990f520ed4354849486c70f7410f831506c214cc01d87fb09d2189410f862f06c618c41da87bf23321ea495e926c86c726343fd821f23aa2d9c03f83c686c300ec4f98d0919ce2ecc2748661015a05249d08d1284cf099c0a04357881650ca18ac03b0ffe25fc10287ef19d50026002800b0a6600ec0a08c4500122a7c552895d1542118c27480c1048e4754318931d1545091e54f8aa112ba2a94274846314a201fc9348aa28013)) (q (ReplayFast.packedGroup 6 0x9c4006800500ba2d44963841507f10176002800d16421a7c02e8b390842106c9078ad5165a2c4437480f30736101c20a8f6880bb0034138843907f10116231852906750036002869f001a5904af4400d801a0fc400291e70d3a0fd48c28045167e25dc5958b37105e2cea022d50f0da212944c08b57251e1e8a006c045000a003433390e52bd2145c227400d808a2f6c006805d15b22b6c56b8ad30d0e13ac459925b0f721efc911879f28da54b407c896a80bb105c0024045800a011427d95c910da21ac92c404587ea0354002918507e2003402287d712ee28942f18ad1167e2cac061940104b60e9c186853506b219b479b4045808a0fd406a8005230a00340dc86d113022c145178b3301860bfc1cf8f20801b0014444888b09b22d4436883f1167100161ee8089000a021402e809d013200340828bdb006a05040c889e10c7a05dc188419189d23fccb0b8cdc82830014042805d0112027404c800d020a2f6c01a8ba10c7a05dc1f98b84820b2f6c01a84e9179a585c66c409d811201740428141000a13ec1ee81bd0132003404e899912d227840bf84f11fc247641d789ef105a26aa04ec1bd013a04147f98abf018214c40bf81990e2e1c347f981450d2e046466e4105818206f427d8a47174201f4ac38399075e2ebc4168b70813b2f3455c8a0b19b205fc299814500fa13c408c889e8133022402e808507ba02645e288951409026602e8d2c811301744c1800501122f6c01a805d001a2ca431e8b5316960ed43dc9223010a2b749908b58811301740a08005010a2b7427d81bd1462260c0068b2916962d644208b770cd60e6459a405d8112003404c8005013a2f6c01a81050322017434c817f0622118c2538531018e05dc3b3957483230224082817f000a02745ed803507ba003404c805d094e14c44eb81210c7a1a644ff846d0e261ee440481910335060e24786b2820b021402e8089001a02744c7800517b600d404c89890c7a05dc082409d81120f74006809900ba050400284fb037a113404e818302fe075c4ac81b70345075e04483dd001a060c04e8005089a06f404c805d028213ec05981a3806a0f6c1e583f30a6a05fc057803f018e17cc33e832f0816103435f89e91396012ca778706830700140de808907ba003404c805d010a26244a881191326122406b810587e6261a06bc0c703264b5442c409d800a11340de800d01120264298805d010a050427d83dd131e257c4eb883b107205fcb0c81191002102c206963703061c5c4f289c701b646645f3809d097e075c3208034816705fc21e409980ba02240428141000a27f44c8817f001a276404c8bdb036e00d204cc17f09f606f44b084f11fc247641d789e7105a268a02ec089028200141ee8099018202cc02e8bdb006a118c271810502fe3fcc163932701ae32dc28a8a8882e3193c3d1410587ba022404c80b3000a01745ed803509c6118c27480c1010a151c08a812101ae28e45cd817100e21b7206bcbdb028200141fb826d01ad01760598089013203040a0800509f60f740de81a302fe3fcc16392490e321bf402e8105006a14d462283db07962a5c416861714ae0d6c3634105a4921c5c8cc84fb076a18c45f38a9680bb02240d1817f01320f74924871321de517438b870d058e3fcc002844d037a02cc0a084e3028a4a9401a869701b6223462281150232476c02e88f9196e322c32081048347001422681bd0166022404c80c1010a05041ee8267051200d462283db0796290443181a324461afca368f2501fa3992144c3dd0a8e04841f88a3884cf001422681bd0166022404c80c1010a050427d83dd00fa138c01a8c4507b60f2c7328e610d7e39ac30e86930cd6068c5cd83991751068ead48862816702640448085000a05041ee81a317b602cc133817f1fe60b1c556851519e5099e00280850132068c5df83f32c7602bc5c580e504c3180c05040b3806a030427d84ed0236064c38b870d2332221c3188be723aa02cc7f9835719e5068e04c8089010a00141ee81bd034628f47f98aac8347050427d80052c6e11340de809901120f740d1817f1fe60b1c92487130e2e43bc8cc92a528ba036c1308035111a33cc4948ca117ce027432084be84c3221c406863100f62f9c8ea8c00834702241ee800d000a02640608085172e04640c987190f522efc452831081672e94aae8b68813302240428141000a02640d18bdb006a13a4059800d04c205fc9328a8719a614544d78cb484c32e645e3863d024212ec3dc9223058a58ec5c64247a2e204c20d1c089010a00140de81a3147e2acc41b871302620fcc53341a3800a050404c81a3006a3114044808509f60f7403e84f10a66091c0bf8145113e046466989af0545091e04480850132050400281a3006a311403e81bd07960f6c22684fb07e614d45be803f2892396c1978e5f0516099a0d1c005037a022404284e9016628fcb0b83f1150d02ce042800507ba01f408d880d07e60fc4a248b99032643540eb40998112021400283dd177a05fc04c8aab28e200d469388370e2604c44f580af07ee332a04cc0890a6602145de8141000a13ec1ee8099006a31146658d2702320e1204cc357236a0db46784089811214e40428141000a25e44bd896b0132253ca3881bd0a2a00d44ba84a709d225f43308149211e11dc3e186310165) (q (ReplayFast.packedGroup 6 0x4f60bf803b1fe649246748c99293a1c4a082c03b176a1ff43fd8863244651b48f386c481ab1a7c01d8d1313e62ecc071817f1a12156c417867319cd028e04c809d014200341ee84b10146002c09092190f821c7412e86250325028e01d8810814320a4002409d8132003401d800507ba0284298809d01463f7406a8847154a1ffc6628351258d035600680a31fba02740508099000a00ec1ee80d509f64b1c45c83fb230a48f431881051476002c5518a9114ea05fc0a480e7142606a2082c03b2c862e5493f8ba281ab00ec5dc8aa7135a590a051c09d0142003401d800501321a7c92680d5154e028c3f8884709ea14d40548d0f13f20f6c5f240d5ab92001204ec00d0076001433c809d020a1f4204ec6790142003404c800507ba028c04e817f0716002a04ec005001a026401d867901462e5404e8a3a814712c43bd869f007649343f887ea81430264002800d0076330455080a11a2e199c96383fb2c324b3c5d940a1801a00ec55080051a261a7c05082051fba3424926925713e6339c2a88c9681430264006803b1982027633c80a081330d1c044c0050132463c04c808904e2001400683dd0146031ca49809d028204f4a3881bd0ca6035430d85f31e8e47c452f413d882a1a7c907841b027a00d4329813b02ee29f45468a9b080e3ed20bbc7e92c8650cc65d8407073232320a0d493018e09c40a09471006a194c06a861b0be612020a0c17f018e04f401a837718f22a2492d8a84827b524c3048f7709c21a7c90782710281027604c80050112003405194930bfa108404e8b9f17a204f4a388035024257dc5e1413d800a0264210800d013a022434f841b175a2e7c7bb865b148a04641cc813d006a265c1ed81d2827b12c431e83e4813b003405180c7000a0264210808904e20f747bb84152926136c270809d027a51c4329817b01aa186c2f98f46827b1824063869f241e10841388017109e28e415f95ad006a14d401f83cb2a5204f204ec6090d3e483c138815f013a05da051c005001a1a7c04c920f0836028c0c08cf9194a101c69d80e702fe05240d4872122fe04c45044181800a0034044869f0132483c20d83dd1eee524c270865b0bfa06040c19471006a13ac0c8961719a506460bf819106ee322465a89d909be332a0c8c17f017e4ec44e4937d13f9060e0bf869f241e106c5598a79152a039c20381490352128c55541818c121a7c907827102be31e40bbc035028314d401f83cb0c3604f6135827c8147001404c842101122e645e5800d0d3e106c5d3839b241e2e345e382710c6e028c51f94710ca603544c880f32892039476740a3800a02640448271292618247bb84e10d3e483c0af80a1006a14d401f83cb04d6230a050c15f0962028a04cc08904e20fe2005c03b00162752044c3f10142003404c80c704e2001401d83dd23ce04f4044882901aa03cc36281410be63b340a9861f2bd1054e01d850d13f10226006803b10a60224553413d8142003401d800502be041409e88471236022209ec15f000a479c0508099001a00ec1ee811b027a05040bf96430a0e18c438990c721de34744338c9c8283003401d88a701122ee209ed5c910c227e206cc0d90ffd02860068099018e09c4002803b23ce02840cf85f301aa03cc3628ecd0c3e31b206cc03b0279028604c814101b200148f3869f230a0034063827100760f740508ba3176a28ec3ff865d0a6e13f429a8153088a1ff407986c51d863b143fd8d7906f61a140c040d9800a479c33c800d018e09c401d84b102ee067c2f9863501aa03cc3628ecd01b23b3a0bbc0a1176a496c3fd40a1905216c42de8aa312ba036c2fe80a08283057c33c8099001a00ec00283dd020a1f4404ec0c7104102661f8800d007600144038089230a345c673809d1542026410281058a6a06d204ec03b23ce325c41489f31766091c9974099807646148f78ce68113001400b84d880bb335c6658b9913b22a1c2508cd2801b001402e8089001a0fcc8c78b04801b0224006800507ba461404c809d130225cc96388b907821e244b5897512ee0ffc1ca866709f6208c41291c712fa18c48e6897f1006253c97d82f722f90276044809d000a003404c869f07ba479c082814102ee1a740a48191080e4cbc877878305362cfc0c18b3a83232c5c58981838cce57c20bbc005001a479c04e80990d3e0f745688adb15ae2b2c1ca92f105f60ff407285fd0dc24e1a0a0c69f164e2b34591866702921a74af8410596422ce456a8b4d16220e5417d917c813b00140068099230a1a7c1ee8b2b165a2b3c59992c711720f0458582fb01c24bc42fe866709f614bc43d887d238e2cbc31891cd091230fc96294f507062cc43dc8809099e14440c184b68133461441495c904b642e45178b27166614d40a3936f108d0226044805d062102263ae8005230a479c398808901321a443688b2b16762c3432e8149080e2cdc27784772b1e4c8204cc6d115a102262ab800480bb0264002805d23ce02248c7949313022d5c58b85fd01ca028204cc679000a0174138800d230a479c0448421082a03cc04c896b12ea25c43e9869d0be6101c7b981af1ee90266002808923ce10548c2845500ba030c002842101e609c406a800d037a026434e8ec11d8a0bd4538409995ae2b2c3f680e51d890226138800d07f10216203958e80bb) (ReplayFast.packedGroup 6 0x3ba477782871dc506667f3823f1d05065692a829682d706c430184d526e105862df917f032a1234179414f82fe547a0a0c07f1509043e2e29568821b3e8c0e9833f06523e2a082c98512da0ee44a9405da74a126c159401f8996007c02e84fb0b320a6c02e8599003e06bc0de84fb03de17340f093df0166512c1ed81612c4102ce2b9869280bb001400f80ad00ba0774228934903c202cc2548535033212cc15540b382824f0412e405d815a007c2cc81e103ea01740ef80b309ea14d408694af0c52043ca9d40b3800a52242cc845107f606bc0dd80ad0165017600f8005291216640fa8451035e06ec056824d2b32094c42e854b02d616b42d78105256e4b640a7853d067200d4259805d0dea071c35582a9018236220fac00508a20fec2cc81af037602b4a4480b3095214d430f83cb09660ac2059c0350ca602cc0e381f50d962a340f38b9e83eb00d4671833d174252cc19d40b38ca600d415180b30d861b2c93f8b32838f02cc3658b26833353640e3416b8a960aaa086c4f509524e648ed801b021a4b2c9a88250829f4e648ed810d21cd02ce3fb8b5e8117022c0a740ad800a231200fc4cb003e56dc00281bd037611441fd80ad06d602cc6048a4f16ca1b2c0f38c07033200d2059d5b7003e06f40dd80ad06d6001422883fb016605ac0a38199006a046c0f3898516d62da490491910d2d0666002835903320d820b5ca3314ba254c52a8a53029203043f78e2f0d5a0fac3558115263e2934367803481670cbc17b82c906560e9c10588df184902b600f836b15e61a645758ae90b322b9457090df15d9007e26595b7037606f4002816b0b3211441b583fb05ae00d405684fb2c6e025c108822d0b66007c08d852d016601ec0f381f5174e467c5d241f5874649d43558eae83cf0ee4355943281670da44f389e513160a7c059401f815a13ec1368097000a0d6418881e7003e28dc331830b05f23aa200fc17f003d079e5398a9308960be403f8ea8803f58dc1088097045a16cc94187230f3a007c53b8a790d92150a00fd6370422025c17c81f503ce413474c83970d5a1aac03f801f150902b6002827b015a0b6c157836317590abe08d8533028e0e8c93a91eb0d560abc83d42db80f6046c0a2942924f638bc67c40ad86ca02b418a42d7800a11442cc84a909ea14d4a5d847d09664fcc22d427b86b609ec16d817f2506292c391872501c21db48ff83a505ae2b143018abc803f0be407081f520a23d6c82985f7003e47220b5c16b000a4d320b5d5b7037606f41b9836d000a11440b584fb2c6e10441a3419989f658dc446819918a50d1e04b821106a60ddc56783471616288c0a280e1265a01eca8b4377845a16cc002837700f60e8c74d8eaf2c6a07d435581d7161e2c44243803486ef287c51382f903ea01fc74c416b929e260c4ba8979236e13c40b5841112e10dce8c7836dab6e0dac00281bd0376114436180052672103c3b083530d962ccc58b876f15b50d4e1a98b3486d70fcca444369828e0e8ca1485f50d0226421b2c3b7074627b2157c2af17210d4e5188b1915ba0d4c1d18407265e1c8c386876d099a55721b1c6cb175d08ae1158fcc86c3075c08542a984f60aa436589cf13be265c206961885530aa44cc435b953a1b2c54d435980460054068849886a72c640fa8b3486a31ab475d434792ea0be4585433d951e0a8c518433b828a56048f58cb1080e341a154c9e118ce285a151c03502764c52056c11b09da56040bf92350e1243bc15180ad05510cae195832f96de1b2c5b8432b828a4dcc391870d17d2306c3658c18862b17bc4cc431192d2255c4b1896112b622fc4af430d8d5a3a2a17bca5b0d96297216dca470d962912164c9a90d9626aa163c0e3105d0abe17c89968553270c206898a84f725a436589668417551c60f41e985660ac40f4915a83cf0be434d417798a600140f481e7074215c40bb826504f60ac41058ade854727bc91689d0853f1aac1dc429bac6e1372083c07f020d0a2eafb944d0b0904f609e9201051105e60bc82b285131984204948284fb179c174426b8076339c9768d1684cf0b240804193817e0fb40c9425da56e26ea123c4f910d1014e113805283df17143ad41d78a6a185a0e9c33d065506de00294be836b00141c041af800a115a0d4c0350ffd069616d81ee834719943d5419b84861d120ccc6650ed5064600291c2830700141b94181800a0daa0bdc00506d1044ea888112821f56c40874029800a00a20bbc01710c9025600b809482a70014a724141800a51ba09ec4090b11019e29a8066820b20c498640d9802e4bd206ac6a318b9028e0a8947681432b7401d8bba813b19bc3ea40998c924cda044cf9f211612d48464085896a3fb2006c23d04463f42005c5170ab50016002808906210016006800501321a7c044803b07ba178c04e84fd01420214051800b01b212a429a80a9020a054c33392c72b0a532430b84b3055d002e005803b01aa054c96388b907f61b140bf89eb22e220aa06ac03b17722ed43fe9577117256142fe8b8916ce0be424f40a3810a02740508005001a00ec68989f31766345c071817f258e55dc45c958507f617f464b8c0d230a06943a58ce6810b02740508005001a0f7405180d501b2041401d918523ce1b1409e89f513e2278c4e284ef08ee51b40a4865d0109))))) (q (q (q (ReplayFast.packedGroup 6 0x2e52110c53102fe144c7f986a70c59012e0ee8cc319822c7465f804b09fa0884afd8b94844311dc0738c5b18820d2c03882a08097077465f8cc3163a039c66080c1150601f462d818f172a33141e583db000a398c0ee91e70852332473286bf0d5a012a073c1dd000a275400f80e7131252344ec89732c0a25fc06389d708c617cc1f68f3d29f63ce2073c1dd13aa00140738221268a274a110c1dd13aa039c99f89e112e627640bf801f081602b44ac937322e257e2073c9d903ba275400f89732c0a0fb406380d9033e00144ed80f301ce3b1a108c39303e9055e110910281b3270406c801f042103660ab8b871612322406c8c8a82af00140c48211082646ac0dd938d04fa055c17441dd807625cc01d8b231642122401d81dd159a038c1db869f0da22c9c3339185258a052458d43b780761b3459441dd80761b3459486d12b922c9a030c53500c106c60d881dc87130e24ad343938aca0e4a103c5c5040d0ec60028450836b06d400e43298652007a06ac4232a6207d41ea80d50646065a0e7c1cf0c56065a0d3c537034d042e002810a874f0fb433e40d787da035a15fc005057d05c623183a701fe03f40b887b487531efc48387bf0f521ee491184630a521ed407c946c874f174c07d818e8147173404c91d50c8621bc051829a874b145c23443a38d96343a1cfcd0b00fa2a8a1cbcd0b00762d121cac6d5161901ae1a8803b00d50e4e2b0855508650e46687803b16910bde13c82f726d10e3e31a8192871b00141a0944b0ca50d4628486d283a30744355835087170fac59c438587d62cda1c1c25d0d1906c601d81b1080a2c620d8c4390802100c050418b831606c41468612831706c47f482931f8502962eb80a503150e0613d83d886ff0c5c0bd437b92fe27c423189f286ef08bc755423f859608fc11c902486e704ac00e8c5f0c56444c27b80a2847f08fc165436d8a6e57b21b5c03b1461011697e80450f5e1aa436b41938236221c86a81928517122442a85ed051507de3ac81f685df388c13a8e0a84e34114177408d84e202320cac271032902be13885aa8147028c057405d80ba02ba1b4d385015d0d661ac80ae82f305e4057417782ee02ba00fc01f015d0d96138855e84fb09c413e436384e246521b0c271285d0d6e138915c807f09c401f41b7836e02ba085c10b015d0d5626e80ae8227044c05742b3856602ba1a9c655015d05b6138816c868f09c42f0433d8b0202ba175c2eb015d0cee1388f4e867309c41aa425f84be02ba014c029015d0cd6138856c85470a8c057433384e246ba197c27118f50cb6138925483d709c40f5432b84e24caa14fc29f015d0ca613890f2864b09c42f4431584e24d52188d511015d0c2e13894a085ef09c4a6042db84e2456216bc27128610b461389438859309c49ee42a784e2445214ec2a7015d07c613881f0850b0a74057426584ca02ba134c269015d098e13180ae83db09c40f6426f8bee02ba0bac27104dd04ae2fc80ae802f005c05740d9aa96144c7f980e30dee0a3c90b408d83e20c940239266811705340468175011604ac06c8a0d0055065635c819483d307a40e9c1d3051a09d472e41e9850a0a3414081e8850b10ec13a8f1102c63b520f4d05d02c63e4a0e9ce5f05023a82082c035003e02bc082847b03a60a3414081270b76030caa3905c83a7074c17a82750d9239720e9c43b05a23c9a044c1e901120a341478f451e8e12d476f41c7850a071c9f2879104ee3e5425a906c8113022414c88ca838f071c0e988ca83f71cdc0fd41e9a7ca1e441488fb1215612d48584017802e07a20bbc01702ed0afe00b87c48577005c33d4169802e05a207bc01701ed044e00b81128567005c21f42b1802e4fba157c01723ad0aae00b92f6800f005c00342a9802e0afa151c01718a50a7e00b92968537005cacb4297802e45220aac01702a909ee00b913284bb005c8e441f5802e43820f7c01721c5065e00b85708057005c015418585b2084a09fc3c308a904de2b38559003e17ea076cbb300762b52070c58d18bd033e38280b28147005cb1b8c52804f4a2c06c401d802a009c0518137000a07240e780cf03de007401d82bb1095028e00e803b04ba033c0f788230d3e001409f81b910d6028c43d80e103ea0f8433383e3288a0bec43940e1839a073c0be83d8803b097406781c9039e23cc0028185052e0cd40678881114e05fc41a88f30ade0724011855d039e007432883eb0a664b1c47f83fb25061c848bf842b032e23ac076811501c21d1a0c2c0cf000a23cc0e48027002a073c09b8185052e06fa12ec0cf04ba09ec4538297819e23cc0138015027e06e409b8881000a06e441a88530232072400a8023039e201c06880c11da63b641988eda84f7033c12e8287103e033c12e827b052e23fc44088f3050e0fac41a87ef100d0a5e067888111e65864429425d8d9a0a1a09fcbdb000a07240138015039e04fc12e8332850f033c491803b112d09ee0e681cf000a0fec1e8410d821a0cb2012c1cd03921264012425d8ade157432b40cf800a007c05781cd0392005401180cf26d10846584803b190d082e32485450305028e33980a283eb00ec368889283df23cc01d887683c32d9c01d8ac683bf2fc401d8ae083bb2c345a0840d15a1074e13a8ed5096a3c5a0e3c28d05023e4c25a90628363) (ReplayFast.packedGroup 6 0x462c47287b100962684284870d023244c203cc6cd005a01944f889f517b614d434c89f300b6001490f821f048e1ff4025817f07d60e9c03c89c5056e26840eb82370c3e042a03cc40d02d501964bf86cd005a27cc02d89f513e20dec244804509d21aec30189c500f2050c032898d011a488ca3680db2a990236297894680f313a4253852f26ee069c3dc894480cb05240a289e30a4a257202dc02d0d6a1d22016c01f00ca016c0164065815a007c4a783ed000a0004b0285bb2be6258202dc37500b6001400f807b000258140328c4512fe09b403c897b0be60b4c8558f45051a422a03cc01f07da05fc40c83570c621aa49ab93b11e79016e00f800100b600149b18065ac0a25ac05c860d1321016e0028327003e07740009605000a0c9c00f84510f1e0f3c1fd803f073225fc233897480ab1794310402d800a0004b028019024e2604afa8a08804300846c18d87051e35f2010c02100f23832010c28d0532383a009c035154a00ec5164001800a0084000813f0272007c01782f700260194016805b00aa16ec08f803f006900b61468281005a0cfc7c9406584fe25ca02ac1bd00a9004e010801f027204fc017859103e2004c19682f7003a000405f80c713b20f9c02d8119024216ec01a845f09f204dc28c808d06ca07ba02dcf9504ee3e62010c001027e015409c801f000a00bc2c880210eae176c002802f003e4d7c1fd8019024e4bc40dd81bd0b76441419d803500b602fc06381e71321016e017910500b60cec2dd86770d0e01945a1897b016e0a340b640b7968616ec4bd807d016e05b641e8b4c816f09dc07d8ea329223d82032c0c305a5016e1f78277051a41b2016c28d05024172010c139027e001401785910042007a000c01f03060004010c5d90ead0006002845100aa019409c813f003e05b429e853f220a0654010800107da1b92010c3ef04ea3c5a000c01f03061d5c00f8139027e187c00d857702da441402a853d0a7e065401a84a7003206ec032802d0042086421c85ed0ba2016c0008f1d1e1e17742cd82f521ea05f43ef87e50f9e1ddc30286070d6e0fa41f686af077e0eec3438c3b09da26bc5a1405b803e04e409f861f003615dc0b6910500aa14f429f8195003206ec03283fb005a086402d82750b3635f42db85dd0fbe05f439f83ed0d0e0294a764065827204fc00f805507f600b410c816d030610e42f68f131e46360c79f81c50bae0af40dd81bd0032187c29e853f003644140ca859b1e7200d422c85770f9643d43ef87810f9e1d54302860706121adc03286330d661d5c40488130bba4a3c38d817d0d0e1ef4331401b9e32006c79d402d8272015409f816d003e02dc0c181ed06c20d94002802d001e50ac176402d803e008400782130386016c0168f0b04ea3c32016c01f004200b43c2822903a5016e0c68f2c805b00b400f82cd15c20fb47918edb1cc601240b1805b0e7a06ec375947f0dfe020a0e1cf1d1e263c3c72e8f0904520b0c1f68ae0831b09d479f418b8ad61d5a0c1c59102db04fc09c815d800a00ba0a0c7050ead04fe00f8055037a177c3ab858d0b1e519c2c8800508a2039c9e1827c80ab015409f80550bbe007c3ab85910272062a02ac055003d04e6b02801e820b04cc22f40f984823a1a073c183068201ea06cc6b1200102e61f6896a816f164402881ec816b0c941e64019803206ba057c0af293500660029339003100867888f2104ea3cca00cc005003e58140de84510cf202d429e861f016e00bc20780190a3a147c00083d905de0a9c0e14019800a11442079489037a19e421c801f2c0a02d429e861f016e00bc882833b0fa2196429f81bb0032011c04882c127822dfc0e3401b84ea3ca200cc01f2c0a0014017859108a2103c00c94890872441419d87d10036003c009805102ba071c9a8863104a208b4082401b800a00bc2c881ed04a2008400d8365042d0086002802f06760094015813900de01b410481c70886139a00cc019002200840c6879502ba07b405c82510a364d4205bd605000a02dc0b68795079a12a49e180d901ce36043418d8481cf0a342dd89051c150366b028d830efa16ea05ac00508a2007cb0281bd087209e43c780b50c4217941708329220a00440109489067604e418980890fa102d60029339037a10e400f9605000a1e3c882833b0fa209e405b8451004a14f405a94ab01124f049e18051005612bc1e640b58b16007c1948347016a170c14b408f806a331203dc04b035e08e406c804b003e039c00281bd037658140f4878f005e17b4481808f08f608cc12980f900f62b8a047c27d002200642ef801f011e05042e4875683d3012c00f823903760014125830b03d21044a3f41e9809608e400280e70496007c185801104fa011c2f681bd007e04ecb0281bb08f607a45448a39150e144c510427d8bbe0ca2125c1bd003e00fc09d8035065a581413c80890b2a0c5400883290a7a159cad0407b8096007c07380bf00f6168207cc0f91e0908e61d8804a82830b641948795049503e617e80f91dfa08e472f40f985263d5c07c8e9080f7012c00f80e705fa397c03d814083bb19ac00f88e509f64d5cb02869303d608ca06cc005269a012e0ee8cc30096036407380e503ba330458e80c1197e51b43d787b70f4a1c04a3c84610ac633145ed944b022a55246208a830372)) (q (ReplayFast.packedGroup 6 0x42520f6c0051f3107ae0028e7683d3001484941e7800a0f520f2c0051b2d07660029074834f0014842419b800a41320b9c005204d058e0028e62829f00147774113800a4152086c0051d3903ee0028fe8814f001474240a5800a3fe2044c0051e45020e0028ea680ef00147634065800a0f4202fc0051ea101660028f3280af00147b24021800a0082029c0051e620a4483a404b800a062421483d6809313f40b9402d923e00ec449401980320124086804b005a260a025c0190092007c1f68001021a001c00f85f3005a282a024c11300f2012a00cc01902261b4400c81a7131a27d44bb89f323ce46143c486c513c6101c0a7872500ee1fe201fc9a10a462b9a01ac6d115e100ce68989f31a2e2ecc68484a11541001e002803f006642bc0038035023e1844002803f034e03cc3628f6e807f00148438033215e00fc75b80fd01fe3dbc79e8041800a029c0688be1009a0b8c141403f800a00fc0219087006642bc30e90ad2c0a4eac2ce81791ede090c82d90a50892014a01fc005210e00cc8578f3d04f203ec0fe8f6e8067001401f8eb7210e010407f8f3d01fa3dbc0538033009a0342020c005000e421c02490a50e2a001401f8eb7210e012401985fd006a1884122878d20b500fe0028033210e012402c907104f20af402f80a700ca416c2cf803f049242b4852839d215615dc02b81fb013e1d343ef807b00820eb42db403f807e017e00280590066011c041805f20b5020e0028f6f210e41c4024859f2b3a1ce43a080a480b30014032805920b50196019804700bf090ca434059800a00cc02b82851e7a421c024859f00b23dbc07d879680b3001402b80590e6e1d3484382c3214a012402f910f2151017e00286f080b30014843859f214a012415282d521521bc47b7405780660b5c4504049800a429400280330092013484382190476088c75b948720b501260029087043200cc0e4827900923adc852823d044642b482d845305ae018c0cd94210b4e0614a088151013a005a024c005210e0014044403f8066017c0238092806700148218033007e012475b805f0f1e08641af4049800a08c4843403f800a00cc821908705061e3c024905b0b3e015c16f90a9007e3adc19a93ad215607043958737054a429201fc0050092416c01f878e80af0014024905b00661e3c02b803fac0a00fa02bc0052b863ada024c00500660694141403f800a1e3c84390430092450c0f24037800a0a0a019c0051ede421c02b8eb701fa410c118803300b2044414180ab006e057c04186e70e5a079401f90ab214a160c0ec834303cd00de0028f6f210e015c75b80fd2086044414180ab00ca00dc852800502c6079e1ad8fb0806f00148438231006e079600281e5038242b477690aa80af00148438111208607a402b806320b6086c37787390e5a07ac0e090ab20063bb4add83b3215a42c47d881e7278907ae002804305b60a0a0f4c0050222010c14180ab1ede421c0d685fd00561884002835f010e086482d90a506721124100412785a20a12044c23b214900d6002908708924292003c005003e043401a80192c0a3cf40939349188a09b404490ab0cea2e0400382f5210d0226002801f0112001c62a41d3800a07b485841bd800a07a20c0c5df032d05b600282728283001413c40e7a446023205bc23f03a5013e12e831b030100fe02782da805f00fc00280b72c0a00ba05bc0b7041600fe01f833303d61a3201fc03f09f6039a02ac05504f1039e2e680b30b2a475205bc5df028100d60d7801f006a00fc10b4089817e15f201ac1bd027602dc073816d003e07c4008832b065a00d4002808902da007c0f88011000a0c7419484508113007c228827d0111039e0b6801f016e0cac002800104f102de0de813b000a039c0de813b02da001462f80b682db05b400282170b2a007c196803f00f6006422b81bd006a5814093813b07d21e420b6c16d042f000400f820bac0a0446002878e80cf13d429a8005061e0da49cd832306420444033939d227e09e2104c2cf032d07b684482911e81006e00d8295083d07a60f481ed051a0a047e941ed8f263fa20f4c63f1dd1079e1a6834f20850776021824e83a73ac49f18e92838f2d6c01d8d20838b00ec1808aeb15d22bbc576852f02e1070e25c89a08377345c01d8b50817b030429886192412118c05e406fa5360bca036c06f00da58f4a5d41ad8392073414141a7823e069c4bf897700f227e441480650f5a1f04371918525da278a0d3c00713f6065629a825a831b14c40608c412a9604543d183de82f70fa403d408180d60d4403287f90076020436f40b7816e05ec03d41879a26038c5d941838cd61be2074c18701d206b20b6c58b0f0d05ae01d9408827f0fb459f413789fe0aea08fc00713f5044e00389fb0076260a086c005291102e63f98ce8816f04347d140ad8d3e02a203cd5770c3a57a2032c07900ca25748c7801912cd01e6003896880cb00ec4a7405b89fe19ac105815122a255ec18b837f10b6090c023836100c6044a025c9f900762602003c02d0d9a25dc366802d13e601944fa84890a6a20d402d84fb00f2257492380ad138a012c367916b025a04d42728006809714d49238429000a012c1e5811901ae0c3c1b4827906e60442056c02d0d9a01e44ae806513e227d434c89f300b6437c30189e325fa) (ReplayFast.packedGroup 6 0x1e404d81c7040a0b1c62d8c41119233aa04dc001003201e404280499a2e0b1c0244033800201e40194049a30a339a005c00100ea01e42ab803d001600ce5dc8bb30c4a2ed492d8bb68017000400c807500f200f40bf800b002734746898d1b0182118c459919924d9002e000801900ea110403c803d001634840428d16801700f423b8075003205fc2208557058e12840058c5b0696310404280710286045402480128017000400c8079007a00cc6738b610ce6002a042c0c12a96118c36d40758aae00f40008b3b15a201e459f8977058e4614595406b80022ce41358aa080c301fc017403d80c201e4000803d0da20e42030c061007a00ec5a540618d9a00f600087f90002021468883a300022cdc68480c1013634340308bb100ea0ad401e8cbf024201ac54f920302720ae45f0821680d7000404d8d0d166e00f465f812102be04ec0518ce511ca01ac04b813903d5028e000803d197e026c93f8d0c807b000404d8d0d00ea01845d880851a222cdc684803d153e13b427d82b52c6e028c6728575181647541aa86310325028e0008061186e2ec201ec2b5029a06e412a90c524061454094812f23c6036c01e826106a9026e000853500c22ec490f8a9f01360214688869900ea1b2c687864b231600f48ea8ce5027a00ba04dc001010a344403a8b37197e046409c8d09007a0304072860303664e1a042c00100c22ec40428829153d02160008b37010a343468480c100f20e440308bb10f5a20843e081390dc632fc30a92ed19c902160008061032a2ec203ac001192a000403a91e71a2101d60008075176202143658d0f0002000c27d8d09007a12244f88a9f166e243c2148189186e339404d8d0d0d9e45ac09a812d09ca0aaa04dc001028e000c06085330236035c051802f00d649d43558762810b000403a95fb176101d600087f900c3000459b8d0911be00f201fc5cd013e094a01ec001072d00be000802f007600f44d0803f0a6630340e186cb1826303c605850109e20184934818f03be11846088f1500050186000803b13420b1407287b70e02070caa44051823602f201fc001005e00ec4d0803f16ce000401d8c0d11be303a01fc001005e00ec6058c0d14a206e45ed92031822036c60784e908c651b424480e6807b0004017803b1816303460a80791826303c0e189a124b630442548535031a09445b34035828e3db2017c00115ce50240008ae700f200d200ecff5010a3dea008c3452165000e0018011005e187c1878036800700bc00e800305661be2001c003002201e403d8111006e188403a826305c2042c8599389046e014401f40038022173401780ef0022000c04d803d02e600bc27d85cd00f60074159868b0166068c151820300c2093a059c13b01c207b419b81d8813700bc27d85cd00220adc06780ee807b0004001802f09f6173410c801100f6007433c80b301360cdc01e80ef056604ac345811301c202d47ee4113856a07c42bc928d0e6a1cb43c0874f02ae43d48ab8113045a0b9c0f4409b8b9a000c0178011003a026c077812b016903be08880370c4205e416e81dc8137000404d81bf03f502ce001802f002202cc187815c8167000403c807b0166086c0778849019503be10d803b0d9a28c442495328167048c859400382f6173403a821900220ad403d801d0cf20acc97d830f02ba02cc37680030e861cfc397874d222203bc1988349038206ba001c15d02d60cc41a4818b035e44443a887e3038a45047dc8fb700063e5a0e2d09b213a15e487a41af9f36450483b418b8b06070439a872d0f021d3c888818b0b6e15242cd825920d1062e7ce914120f105ae077816b088e0c140c59049204615dc12c85490b6d062e9fd901f0aee43d20b5d01d27f6411a077c15d205a405481885d70b3609643a187e30b6e15dc376902a8167186c03ac011006e05ec18740038af243d43ef87e10e7e1cb40ea800325190046008802f003a01d42e684ab053619943c54075802200bc03a827504ee1a32040c07f03a100fe00081e102d600fa03ac02f061d01468b78080802300bc09584fb00a2004422980b280a313ec017801d056614d43c5847c802301d4017829d031652c4007801100a206bc23a801901de09e20d7c075031652c4028807b0103000400c808103d6020c0e280ca831700bc00e82b30f1501d600084fb005e01d4095801d0566062c2e692fb016a1a2c7ee9247189e0a320c5c07b0e76075c1f5800100f604e403c83e10ebe0064000807f07160ab429484631d5205c459d413980020f841c240b588520c3c1088280800b0acc00282ae80ab15740c540218d1a1a4c334825c803f122c281400182720004124801f028200841d880b50a7a06ba002c00500a9006e002801a835b00140d6405b800a016a147c00508b908ce002823283a300140e840d5800a0352146c00507490a0e0028380850300141a9427f800a0d62012c00500490176002805c802f001400b427d800a0da20bcc00502f108de002823684f3001423d4277800a0cf213ac00505d509ce00283ce84db0014989425b800a3dfa128c00521d5092e00293968493001499c41ef800a07ba123c0051e1909160028d82848700147a0423f800a3ce211cc005210508b60029096843700147c74217800a3b6a100c0051f6507f60028fae83f700147c041f1800a))) (q (q (ReplayFast.packedGroup 6 0x18401e8103242a51b2036c06d042501de00c803b00a6062c005803d058a1edc38086cb00122394083802e80a74614005c03b0016042403b80190076014c0dc853301da05e40ca86cb294600243d791a5028e048a076c077003200ec076818b0d320a2440d871f01f903b60848053037214cc03b8019007603b45ed812d021a1ebc0a3c0c10f4a1ed4080c463007903b634c94a30f660a22029c0770202014c050817501d9040603b80190076040499787250e3e04340c586030d320f4a086c4c90079040603b801902fe039401d8179032a14c424486030d320db49d14077807a01dc086814a80ef006401d81890182042415a80770372480c5f08bdb02d6056c98c407780761ad40c480c10272102434c82b501e6070c0ee807702fe55141e98ec929da1c9415e96050b0e0be437e8f63005e04041428418821300ec086819b02da055409c81890d32051c3308409007a13c40d2816b003203040e3810902ce1dcc08a807b0d9e4aa400441098e121c3c40b86fd0d82099c08441a580760624028801882db043401d81a502f2062c33084090d32180c360881b0e3e05b20d2c19b007a016600c80c100b1066e086803b023604640ec813f02eb1a6486f803c82db03f400c401b87da006a0b2c13d08160552037c0c100de1ed20a1c4f500fa12242d9868301f21ec43d392fd0a0a125a086c03b001503f6162803c809f07fc04f80a3053e081c02740a384ca028a07cc70d042a4b7c0b240c99f8639ec07e8f4a8043000c27f868d0042192405bc56704de0a6a039c20f025600da021c5670bbe0a6a016c15d060e032401b802d00f6010407c807300861bb41c6816f0605010630f8036805b00dc30f815d0b0e00dc3e380b7014601cc01680430082080c0494041832e07d402040f982ba536403940c9806e05743e380b70146000c27d82ba816f0d8c13f40b184ba0abc10440a3806e0574b02826e810700dc105826480e7094c01780b701f20b2c1bb8e9680a72b3c01d80a2805b09340164049962600ec0a1401bac0a006413c801b02820b240588111000e020c31091050b160cec0d2803d00c2043403f80730b9a170c139805303a652ac0ba82b50091014e33f8008809300940cb8623039e194c029832706f207dc894401b803209e400d815d065e08cc024401b80320324041861f003600f4882816d08fe03fc11f40838106058c17f80bf0186042a0b6c08303be069a086c10d033603fc1234125824a006200fc01f02d9077e23f823883bb04f401d8ad683b328a401d811e82972d6401d8154825f0764004402b88ea052c097802a83b31f4436581c181ce046402881c083af1b2c00440618032018401e4001800250520c3c001030d02e600080b883ab00041ca41c780020e7a0e2c001109903b600080ec836300040d840a1800202820e1c0010d89032e00080ca8383000446e41bf800226b20ddc00111fd06ce0008880835f00040df41a38002214a0cac00119dd062e0008d1883130004689417b80022eca0bcc00119cd05ce000891282e3000459d416b8002346a0abc001198505560008d1e8287000464c413f80022a8a09ec001176904e60008ce8825b00046914123800233aa08fc0011541046e0008a9082330004554411380022caa085c001167103be0008a2481cf00045a040e18002220a06bc00110fd033e0008c96818f000464d40b580023242059c00114e902b60008b0c8153000456840a380022e8a04dc001176d02260008b8880ef000421b40758002327a033c1cb03920126747824f005d010618f828280670004422401382aa0272004c041001200cc01d8b170092100403a803d0026260423b94f90292019a03ac03300761dd2033d18516650126019803b15b6155c3ba4033800227e40008049167e00cc5dc4049800201240dc8aa700022cfc00980c10012327401e804100b303941b784c880970624212831703cd0126020801300022cfc5ed81c70a5a002464e803d001605c47798d24808300045ab803b1a39004e00081ba801300040048013167e345c2988041177234744fc8049007a05c40e384f5018210a48b78aa709e201f4934846109860454260848901ae097c03340498002004c59f8d1700822ee468e8489085245bc55385170a6a0a04690811b01ad01060008013167e27e4019c0011a2e14c468e803d031a02146904009800200cc01d91e7023e0004019803b1a2e00248f38d250182012468e8041177210a4178830f2c0a3cb435f8f2480930004019803b1a2e01245dc80411a39012600080db006600ec68b842922de2a9c68e80490912488c953803c8093030437b810900790106aa58c68801300040049605006600ec68b80c7027e0222016c45b005d002600080330076345c68e860f061e17f401689f9018253d45dc8429009609f435081f5054600dc0a08041041e0022019c001167e004e01d91e70ee9002e00080750aae00f400584f50a6a14cc0098bb30c4a2ed4244869f23ce02a407986c500ee51b4356931a80270004005801900ea01e401e8013031a0122009d185000201d42ab800b1fba006468980c100f2347429a84f519d2004c099807b015a0fac1cd80588027000448b85350952512c8ed8849220a164c0ae84b30551002e000807500f2155c01e800b003206fc019817f0026000427e80190882) (ReplayFast.packedGroup 6 0x3c0c5817f004a05e44d78030804b006403e800102be06bc027802d012e029a000c0010031008e005803b0166031c02880ce800300040dc8023002a13f4045814d01d2480c8b780eb05be00ac9d58093008e0572011c00103722f6c0a6800b0076033c00b80c70182008c00490c500e2063c01e4023802e00ec00580cf24b600f2000c0270012008c2998001007e005401280950071009601d8001004a005404a86cb0329009600a853300761b2c04a8155004a043201fc00b007602cc06780b5002e009606084f30a6a00f4954807d08ee1c3c3cf81430909008e0048001001600ec0f98023016647bc05a402383e6002401d863500460fb405f838f2c0a047c12185f3015e001a011c30f00e600f400a80f700c10056011801501a2009201cc6cb0189009e00084fb0072006c01f802f0086192c324804100921704344861f0c3a06d4158808304ca06741ae8367287a009c13840498c92006c27d8067016e0aea021c043007a01fc30f81d08087006c27d868b00ce0acc040803c808300ec018800b0166033c063810100dd00e627d96370072199404b85cd23aa0264318864b036a065c02080b700860e84b02815d284a078c0484041801600ec05983550326031a01cc78b012d000661b8000805b0fb41884001800210bc00c80090072056401d84310a661b2c143811902aa03f427980c1009200f40e0807d03e649a427a846128ce1ae4106809d008219340c0802c8093145c025404181fa0304004803b023213cc0aa8287007a070403e81f324d212a427a864d0c8a118414d86b90b4a020c0cb4001801600ec2ab80008073002c01d81b9098e03d403b80748063005c0018019003a041c27d8189007a014403e816b0d9e14d4325813523aa130404b847103a2006c095401f803a041c0cf81af17b600f40b580510311007600b8003007204f40bf801700f2087c0aa816b0312030401e803108c6007400f926d00b2466405c83b50d561fba01cc255007a00c6099816b022a02f40c4401d802e01e412a801f003a062200fc07100fe006c017809f036e043c05182be803b007402d8102803b04f40b295c721e2463200bc00b0091004e2ee8382801f033c005810a801b00340078013044a08ec7e74013801a003c00b8fcc801b0864009801f001a187c01b8277028206742b4800f0061004e0078013003a00c67408e7d04463a0a00ec013043200340078493024e00747e68ee501fe006200ec225002f08a47f34013801e004c00b8fcf0026005c9198fc6802f003c00b8fcd045e3efa00bc223043a3f0a009c00f002e004c6de8dc10446371200bc21909fa025a009c219001a011c2c580130b9e168c160809280270034229858b00260b5c0e68269026d004e10c8096801f003402080310432003c22982d70b4e504403180472842072c0938fa7030a098c0098016801f08640068041006200e42d39411001e007201cc45305ae169ca08942103960c6c18c838702ed00c600e8031043200340208039024a11ac093848b0396162c2d381f5009a07bc290861d0161013610c804100720494245804d003a07e44de823b01b23ffa01cc00d0b4e072c10c956b095a54ac00f806503220c8c15182768063029c11d80a4803b010410c8087003a049424580fa803b0034020858b0b4e072c10c80692ad612b4a95911d00ca092c06a8323062e182c13d80310e7600e49d3825b003a023a043c041001a169c10c942128220b5c1888452808301040068fc31fce08d47408087046501060068041001a08cc10c800d2ad6034c064801881a7021c00640c9819208c41178e82801b003409c8fef1fce09040698e80801b04fc0068ffd044e3f3a09fcfef04563f9a069cfcb0432034a07dc0fb0d5a3fc209cc219027208f47e58199044e034c7e741399f963ff411d82231d123f44069c047290d003e032842305ce0b940e585a72842509c007812501a608ec1188fc72b66162c24581ef03ea1484058c5eb0162173a069c0a71d0608bc73d848b0619015601180150392073402a80d3035504be329820082471b44004411b89d20ea2037c53100dd010e0e68042816f15ac05b40858a62021200fc01f03790436368818a8213046c01d8a22820f04fc01d8a2a820704e401d8b2e81fb062c01d8b52818b0dac08c406d832a00ec59a405f834600ec4254017835a005a02cc18304ae4d5a019d22321de0684a36814902f1002e00c805900660ad401d81dd038614ec0bf80c502d603f40ab805f001604fc95291b50e421a940b081888017016401981dd02fe002c01d917b029651743658721001245fc02d938f0311017e005831700b200cc15a80f30076070c02f81e5035e0e2427e814b0d960024472812900da216a07ec17f2c2e0fac4f584cf2541031600c80330076002c25484f501fa04fc0a880c502ae0fac08181550ce6109c46994d08207016401981dd02fe00eca2e872122fe49240c440c5a2f64f3c06240fd89ea14d402c815f01db06bc2a040598066002c02c8c370c2a031600486cb029501de28a81d680c300ec09740598066016400c803b038e00f40ab813f03120304028816b07b60f2c1f5816280b349740054053836e00ba019c019007a0184004805300ee237c01980c10d9600ec02c925b038a0314096406180ee002c00c80e50182239401782f90032)) (q (ReplayFast.packedGroup 5 0x4c8f3800b0076005c0c6808880271a7c29a8019243e20fc92b803e802314d400c80c1007a000403d800b007600c4001818d0112487c059807d2b0e0ebc1cc802b005d003e000807b0a6a0fac00c80c1007a00ec3658155031a028490f80cd0231003600a803b23ce003a003c00100f60fac0068011000e000403d800b0076005432980310006004c0638019094e04840608221042e02241a2837d01e2480a006c011000e0054006824301820062006c00100f6002c01d81bf0c7a003200ac0010076003c07e800303ad0046003800100f600ec03c8009037e194c121801100320304007820506e213acb0b817a8023000403c865300f604ec1368010800f000403d803b000e04ec06580110026002431c812e802700640008003004600f2008c001001600ec0f9800d8006031a003c019001a004400383bd2405004601e800d000201ec090800b007609b432994a7000607f423180ce801b00040084007807606a421a816a8003003400c9605017e0fb400a85f3000e187c1b2824500aa000401d814f035e14f41478009003a004c0be83a6802b003400d8071003202fc000803b02f6061c2bf8130801b00f400f853509ea0004010801f23b61914a2584f50a6a076c006809f08e2005402e912f0546170c129400d803e14d427a84a90002002c01d802f001a06bc10f8105026600240ed8471002a067424d815d0d960c3c25982a900e9008609980ec803f0064000803b003e026c274813d02f60304231931d031e02f4318807f022a014a00fc01f0012008401785b5003201fc005803b004a18d4b098027019e0b1c1888178804b00ec1028c5b02d5008600f8009003200ec0108115004a0814620816a804b13bc00c817f0002002c01d86190c6a47d40138187019e46243dc802d0065008604f802902a6094c088803701564e2200fc0250072008400f809f0082013c0518109025205a2020c00b007600ae47280b4803f009401c80210032002c01d802f00fe007c06380b500b2003a010c03b0376017a00fc02b005e007c00c807f0041007e00c807f0076316c00f40218032009401d811f040a13a401080270b66484c41b8798805701e401580fc807301e400c803902fe00ec01382051362062a01cc149003200ec01584d1003d00ae03c8019004a00ec08c812d010a0072012c0190002057c0d78025007a01f4028802b00762f6c0b5402b8032000401d8c5b17b6026a012c03b03120064000815f035e00ec0bd814502fe00945bc87230e1a00ac5ed82048057000401d817b028a002400c9231005e003c0af94f300d5009e01d8188804b00f42788019000201e401d817302f6) (q (ReplayFast.packedGroup 4 0x4400580db0002038c06e80df000e480c009803d00fa13c401480030a5e00ac00a84630516011408d84b7023a045c2ff8600801700f400b801d0026008c00380110042006c244946d0f6e00bc39480150052087c001800b004e180cac64023802e008400d8489033e00945ed803d002a00bca36401d807a001600b802100361224011801908ee51b403e84f10f621edc017879d0e020054909848309ea14d42d9846128ce552407c80bb01861a0c0048647000a1a4a00bc1230d9a006403c814b005a031400b80db01c6480c0504017807a01e4366802d018a03f400c814b091251b4017801d17b6087c0dc807b00060f8400b80f305f6015a017d22308c613a4046402d807a00643668079029613ec03e802f003a14d4015807b00060eac00b80f901ca00b2015c64b0d9e519c8ea8135265200aa017c01900fa1b3403c814b08ee03f43f387a100b21b8c01a806c805b1beca8a402b88e211bc2c9853509ea2f6c0e884c502de025a014c0090d961de4008400180020752013c0010361009600087d6804700040d94021800205c200fc001022500760008b5c80370004085401780022c6200ac0010559004e00080ee80230004073400f80020382006c00101ad002e00080ac800f02a4000c00d0a66001c000807b07d600640088009001e) (ReplayFast.packedGroup 1 0x7a000c03c8009002e008400c800b000200140098023000e0b1c8c2801e8017479c001c017001e003400d80210032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31792 : (runProg 6 (evenMask 217) (s31792,get4 s31792 0) p31792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u112 (R u104 Z2083 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2089 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2092 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2095 104) 112) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R (R Z7360 u16 16) u92 92),(R u1 Z3 1)⟩,⟨Z968,(R (R Z4870 u72 72) u100 100),Z968,Z968⟩,⟨Z1580,(R Z5354 u100 100),Z1580,Z1580⟩,⟨Z2804,Z6430,Z2804,Z2804⟩⟩,⟨⟨Z161,(R Z4150 u78 78),(R (R Z7648 u88 88) u92 92),Z161⟩,⟨Z1103,Z4979,Z1103,Z1103⟩,⟨(R Z1858 u40 40),Z5498,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z3067,(R (R Z6767 u16 16) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4475,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1218,(R (R Z5095 u78 78) u103 103),Z1218,Z1218⟩,⟨(R u45 Z2298 45),(R Z5692 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3399,Z6937,Z3399,Z3399⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4765 u72 72) u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1371,Z5216,Z1371,Z1371⟩,⟨(R u49 Z2531 49),(R Z6062 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,(R Z7179 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u72 72),Z7419,(R u65 Z28 65)⟩,⟨Z993,(R Z4908 u78 78),Z993,Z993⟩,⟨Z1608,(R Z5396 u102 102),Z1608,Z1608⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6526,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z4196,(R Z7734 u92 92),(R u1 Z200 1)⟩,⟨Z1130,(R Z5013 u102 102),Z1130,Z1130⟩,⟨(R Z2021 u40 40),(R (R Z5552 u100 100) u103 103),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6806 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z478,Z4580,Z478,Z478⟩,⟨(R u93 Z1292 93),(R (R Z5119 u78 78) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2326 109),Z5776,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R (R Z6972 u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R Z746 u16 16),(R Z4789 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1420,Z5246,Z1420,Z1420⟩,⟨(R u113 Z2602 113),(R Z6170 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3660,(R Z7236 u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4040 u72 72),Z7456,(R u1 Z45 1)⟩,⟨Z1009,(R Z4930 u103 103),Z1009,Z1009⟩,⟨(R u64 Z1634 64),(R Z5434 u100 100),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2975,Z6634,Z2975,Z2975⟩⟩,⟨⟨Z262,Z4256,Z262,Z262⟩,⟨Z1154,Z5044,Z1154,Z1154⟩,⟨Z2202,(R Z5609 u102 102),Z2202,Z2202⟩,⟨Z3237,(R Z6889 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z511 u78 78),(R Z4650 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1320,(R Z5156 u78 78),Z1320,Z1320⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z5827 u102 102),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,⟨Z3519,Z7007,Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4813 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5279 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u120 Z2659 120),(R (R Z6246 u16 16) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3715,(R Z7294 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4096 u103 103),(R Z7570 u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z4954,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1731,Z5467,Z1731,Z1731⟩,⟨(R u43 Z3018 43),(R Z6721 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z308,Z4358,Z308,Z308⟩,⟨Z1189,(R Z5074 u78 78),Z1189,Z1189⟩,⟨(R u107 Z2233 107),Z5642,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3337,Z6915,Z3337,Z3337⟩⟩,⟨⟨Z573,(R (R Z4743 u72 72) u102 102),Z573,Z573⟩,⟨Z1350,Z5193,Z1350,Z1350⟩,⟨(R u113 Z2512 113),(R Z5982 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3561,Z7098,Z3561,Z3561⟩⟩,⟨⟨Z922,(R Z4837 u72 72),Z922,Z922⟩,⟨(R u62 Z1532 62),Z5317,(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u113 Z2718 113),(R Z6354 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3794,(R Z7329 u16 16),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R Z7380 u16 16),(R u1 Z12 1)⟩,⟨Z972,(R (R Z4880 u72 72) u102 102),Z972,Z972⟩,⟨Z1590,Z5362,Z1590,Z1590⟩,⟨(R u120 Z2815 120),(R Z6450 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z167,(R (R Z4158 u78 78) u102 102),(R Z7658 u88 88),Z167⟩,⟨Z1107,(R Z4984 u103 103),Z1107,Z1107⟩,⟨(R u45 Z1892 45),(R Z5513 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z3080,(R Z6774 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4490,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1226 u56 56),(R Z5102 u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u45 Z2306 45),(R (R Z5753 u100 100) u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,Z6946,Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4771 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1407 u92 92),Z5225,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2551 113),Z6094,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,(R Z7186 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3984 u72 72),(R Z7426 u88 88),(R u65 Z32 65)⟩,⟨Z997,(R (R Z4913 u78 78) u102 102),Z997,Z997⟩,⟨(R u93 Z1612 93),Z5407,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2924 113),(R Z6550 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4216,Z7772,(R u65 Z225 65)⟩,⟨Z1141,Z5020,Z1141,Z1141⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5566 u103 103),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6822 u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z485,(R (R Z4594 u100 100) u103 103),Z485,Z485⟩,⟨Z1308,(R Z5126 u78 78),Z1308,Z1308⟩,⟨(R u45 Z2334 45),(R (R Z5790 u100 100) u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,(R Z6977 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z750,(R Z4796 u72 72),Z750,Z750⟩,⟨Z1424,(R Z5251 u103 103),Z1424,Z1424⟩,⟨(R u113 Z2613 113),(R Z6186 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,(R Z7248 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4048 u72 72),Z7480,(R u65 Z65 65)⟩,⟨Z1031,Z4937,Z1031,Z1031⟩,⟨(R u64 Z1643 64),Z5440,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2987,Z6674,Z2987,Z2987⟩⟩,⟨⟨Z268,Z4314,Z268,Z268⟩,⟨Z1158,(R Z5058 u78 78),Z1158,Z1158⟩,⟨Z2206,Z5616,Z2206,Z2206⟩,⟨(R (R Z3262 u111 111) u128 128),Z6893,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4692,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1324,(R (R Z5162 u78 78) u100 100),Z1324,Z1324⟩,⟨(R u49 Z2495 49),(R Z5851 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3525,Z7044,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4818 u72 72) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1501 93),(R Z5286 u102 102),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u120 Z2667 120),Z6294,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3724,(R Z7298 u16 16),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R Z7575 u88 88),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z4959 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,(R (R Z5474 u100 100) u103 103),Z1755,Z1755⟩,⟨(R u107 Z3033 107),Z6727,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z340,Z4376,Z340,Z340⟩,⟨Z1193,(R (R Z5079 u78 78) u100 100),Z1193,Z1193⟩,⟨(R u43 Z2244 43),(R Z5665 u103 103),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3353,(R (R Z6920 u16 16) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z588 u16 16),(R Z4750 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1354 u92 92),(R Z5199 u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2516 113),Z5994,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R Z7129 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z927,(R (R Z4842 u72 72) u103 103),Z927,Z927⟩,⟨(R u62 Z1537 62),Z5321,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2726 113),Z6370,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3800,(R (R Z7334 u16 16) u88 88),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R Z7401 u92 92),(R u65 Z20 65)⟩,⟨Z984,(R (R Z4888 u72 72) u103 103),Z984,Z984⟩,⟨(R u93 Z1600 93),Z5376,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u120 Z2822 120),(R Z6482 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4168 u78 78),(R Z7695 u92 92),(R (R Z189 u72 72) u100 100)⟩,⟨Z1111,Z4992,Z1111,Z1111⟩,⟨(R Z1964 u40 40),Z5522,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z3102 u92 92),(R Z6781 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4556 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1276 u29 29),(R (R Z5107 u78 78) u102 102),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u45 Z2311 45),(R Z5760 u100 100),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3439,(R Z6961 u92 92),Z3439,Z3439⟩⟩,⟨⟨Z688,(R (R Z4776 u72 72) u102 102),Z688,Z688⟩,⟨(R Z1411 u92 92),Z5232,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2555 113),Z6118,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3635,Z7200,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3996 u72 72),(R Z7431 u88 88),(R u1 Z37 1)⟩,⟨Z1001,(R Z4920 u78 78),Z1001,Z1001⟩,⟨Z1616,(R Z5422 u100 100),Z1616,Z1616⟩,⟨Z2946,(R Z6562 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z232 65),(R Z4224 u102 102),Z7792,(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),(R Z5028 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2155,Z5585,Z2155,Z2155⟩,⟨(R u62 Z3176 62),(R Z6843 u92 92),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z500,(R Z4620 u100 100),Z500,Z500⟩,⟨Z1312,(R Z5132 u78 78),Z1312,Z1312⟩,⟨(R u45 Z2338 45),(R (R Z5801 u100 100) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3493,Z6983,Z3493,Z3493⟩⟩,⟨⟨(R Z774 u111 111),(R Z4801 u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1429,(R Z5268 u100 100),Z1429,Z1429⟩,⟨Z2626,Z6202,Z2626,Z2626⟩,⟨Z3683,Z7261,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R Z7508 u88 88),(R u65 Z69 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4942,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5446 u102 102),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R Z2994 u126 126),Z6694,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4334 u100 100),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1165,(R Z5063 u78 78),Z1165,Z1165⟩,⟨(R u43 Z2216 43),(R Z5624 u100 100),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6901 u16 16),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4734 u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1330,(R (R Z5169 u78 78) u102 102),Z1330,Z1330⟩,⟨(R u49 Z2502 49),Z5954,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3547,(R Z7059 u16 16),Z3547,Z3547⟩⟩,⟨⟨Z883,(R Z4825 u72 72),Z883,Z883⟩,⟨(R u93 Z1513 93),(R Z5295 u103 103),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2681,Z6314,Z2681,Z2681⟩,⟨Z3756,(R Z7315 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4132 u78 78),Z7601,Z141⟩,⟨Z1095,Z4966,Z1095,Z1095⟩,⟨(R (R Z1780 u100 100) u102 102),(R (R Z5481 u102 102) u103 103),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u107 Z3042 107),Z6739,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4398,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1198 u88 88),(R Z5085 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u43 Z2251 43),(R (R Z5672 u100 100) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3373,(R Z6925 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4754 u72 72) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1358,Z5207,Z1358,Z1358⟩,⟨(R u113 Z2521 113),Z6010,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,Z7145,Z3581,Z3581⟩⟩,⟨⟨Z934,(R (R Z4859 u72 72) u100 100),Z934,Z934⟩,⟨(R u93 Z1546 93),Z5330,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u62 Z2751 62),Z6390,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3816,(R (R Z7339 u16 16) u88 88),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z7414,(R u65 Z24 65)⟩,⟨Z989,(R Z4904 u78 78),Z989,Z989⟩,⟨Z1604,(R Z5387 u100 100),Z1604,Z1604⟩,⟨(R u120 Z2867 120),Z6506,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R Z4188 u78 78),Z7703,(R (R Z193 u72 72) u100 100)⟩,⟨Z1115,Z4996,Z1115,Z1115⟩,⟨(R Z1969 u40 40),(R Z5544 u103 103),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6794 u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z471,(R Z4564 u103 103),Z471,Z471⟩,⟨Z1283,(R Z5114 u78 78),Z1283,Z1283⟩,⟨(R u109 Z2317 109),(R Z5767 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,Z6966,Z3455,Z3455⟩⟩,⟨⟨(R Z695 u16 16),(R Z4783 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1416,(R Z5239 u102 102),Z1416,Z1416⟩,⟨Z2575,Z6138,Z2575,Z2575⟩,⟨Z3652,(R Z7229 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4014 u72 72) u100 100),(R Z7444 u92 92),(R u1 Z41 1)⟩,⟨Z1005,Z4924,Z1005,Z1005⟩,⟨Z1625,Z5428,Z1625,Z1625⟩,⟨Z2962,Z6586,Z2962,Z2962⟩⟩,⟨⟨Z244,Z4244,Z244,Z244⟩,⟨Z1150,(R Z5035 u102 102),Z1150,Z1150⟩,⟨Z2177,Z5592,Z2177,Z2177⟩,⟨(R u64 Z3215 64),Z6854,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4640 u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1316,(R (R Z5149 u78 78) u102 102),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5817 u102 102) u103 103),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,Z7002,Z3500,Z3500⟩⟩,⟨⟨(R u112 Z810 112),(R (R Z4806 u72 72) u103 103),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1434,Z5274,Z1434,Z1434⟩,⟨(R Z2651 u56 56),Z6222,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3707,Z7275,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4088 u100 100),(R Z7526 u92 92),(R u1 Z89 1)⟩,⟨(R Z1064 u29 29),Z4946,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5453,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2998 u126 126),(R Z6715 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4342 u103 103),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1185,(R Z5067 u78 78),Z1185,Z1185⟩,⟨(R u107 Z2226 107),(R Z5631 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3322,Z6906,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z557 107),(R Z4738 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1340,(R (R Z5177 u78 78) u103 103),Z1340,Z1340⟩,⟨(R u113 Z2508 113),(R Z5966 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3555,Z7073,Z3555,Z3555⟩⟩,⟨⟨Z907,(R (R Z4830 u72 72) u102 102),Z907,Z907⟩,⟨(R u93 Z1517 93),Z5311,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2708 113),Z6334,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3769,(R Z7323 u16 16),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z151,(R Z4140 u78 78),(R Z7638 u88 88),Z151⟩,⟨Z1099,(R Z4971 u102 102),Z1099,Z1099⟩,⟨(R (R Z1833 u100 100) u103 103),(R Z5488 u103 103),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨Z3052,Z6757,Z3052,Z3052⟩⟩,⟨⟨Z354,(R Z4442 u103 103),Z354,Z354⟩,⟨Z1207,(R Z5090 u78 78),Z1207,Z1207⟩,⟨(R u107 Z2272 107),(R Z5684 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3393,(R Z6930 u16 16),Z3393,Z3393⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4759 u72 72) u78 78) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1362,Z5212,Z1362,Z1362⟩,⟨(R u49 Z2526 49),Z6029,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3598,(R Z7175 u16 16),Z3598,Z3598⟩⟩,⟨⟨Z958,(R Z4865 u72 72),Z958,Z958⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5345 u103 103),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u120 Z2773 120),(R Z6410 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3830,(R (R Z7353 u16 16) u92 92),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R Z7366 u16 16),(R u1 Z4 1)⟩,⟨Z969,(R (R Z4873 u72 72) u100 100),Z969,Z969⟩,⟨Z1581,(R Z5355 u102 102),Z1581,Z1581⟩,⟨Z2807,Z6434,Z2807,Z2807⟩⟩,⟨⟨Z162,(R Z4151 u78 78),(R Z7653 u88 88),Z162⟩,⟨Z1104,Z4981,Z1104,Z1104⟩,⟨(R Z1859 u40 40),Z5507,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u64 Z3070 64),(R (R Z6769 u16 16) u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z376 u40 40),Z4476,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1222,(R Z5096 u78 78),Z1222,Z1222⟩,⟨(R u45 Z2299 45),Z5695,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3412,Z6938,Z3412,Z3412⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4767 u72 72) u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1383,Z5219,Z1383,Z1383⟩,⟨(R u49 Z2532 49),Z6066,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,(R Z7180 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u72 72) u78 78),Z7420,(R u65 Z29 65)⟩,⟨Z994,(R Z4909 u78 78),Z994,Z994⟩,⟨(R u93 Z1609 93),(R Z5397 u103 103),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨Z2893,(R Z6534 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z201 1),Z4200,(R Z7736 u92 92),(R u1 Z201 1)⟩,⟨Z1138,(R Z5014 u103 103),Z1138,Z1138⟩,⟨Z2022,(R Z5560 u102 102),Z2022,Z2022⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6809,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z480,Z4586,Z480,Z480⟩,⟨(R u93 Z1293 93),(R (R Z5120 u78 78) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2327 109),Z5778,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3463,(R Z6973 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4791 u72 72) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1421,Z5248,Z1421,Z1421⟩,⟨(R u113 Z2603 113),Z6174,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3671,(R Z7238 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4045 u72 72),Z7457,(R u65 Z62 65)⟩,⟨Z1018,Z4931,Z1018,Z1018⟩,⟨Z1636,(R Z5435 u102 102),Z1636,Z1636⟩,⟨Z2976,Z6638,Z2976,Z2976⟩⟩,⟨⟨Z263,(R Z4280 u100 100),Z263,Z263⟩,⟨Z1155,Z5046,Z1155,Z1155⟩,⟨Z2203,(R Z5610 u103 103),Z2203,Z2203⟩,⟨(R (R Z3258 u111 111) u128 128),Z6890,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z512,(R Z4652 u103 103),Z512,Z512⟩,⟨Z1321,(R (R (R Z5157 u78 78) u100 100) u102 102),Z1321,Z1321⟩,⟨(R u49 Z2490 49),(R Z5836 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3521,Z7012,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4814 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5282 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u120 Z2661 120),(R Z6250 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3716,(R (R Z7295 u16 16) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R Z7571 u88 88),(R u65 Z117 65)⟩,⟨Z1071,Z4956,Z1071,Z1071⟩,⟨Z1742,Z5470,Z1742,Z1742⟩,⟨(R u43 Z3019 43),Z6722,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z309,Z4359,Z309,Z309⟩,⟨Z1190,(R Z5075 u78 78),Z1190,Z1190⟩,⟨(R u107 Z2234 107),Z5651,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3339,(R Z6917 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z579,(R (R Z4744 u72 72) u103 103),Z579,Z579⟩,⟨Z1351,Z5195,Z1351,Z1351⟩,⟨(R u113 Z2513 113),Z5986,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7099,Z3564,Z3564⟩⟩,⟨⟨Z923,(R Z4839 u72 72),Z923,Z923⟩,⟨Z1533,(R Z5318 u100 100),Z1533,Z1533⟩,⟨(R u113 Z2719 113),Z6358,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3795,(R Z7330 u16 16),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R Z7381 u16 16),(R u1 Z16 1)⟩,⟨Z979,(R (R Z4882 u72 72) u102 102),Z979,Z979⟩,⟨Z1591,(R Z5373 u100 100),Z1591,Z1591⟩,⟨(R u120 Z2817 120),(R (R Z6454 u88 88) u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z175,(R (R Z4160 u78 78) u102 102),(R Z7669 u88 88),Z175⟩,⟨Z1108,Z4985,Z1108,Z1108⟩,⟨(R (R Z1939 u102 102) u103 103),(R Z5514 u103 103),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨(R Z3099 u128 128),(R Z6775 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4503,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1227 u56 56),(R Z5103 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 Z2308 45),(R (R Z5754 u100 100) u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3433,(R Z6947 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4772 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1408 u92 92),(R Z5226 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2552 113),Z6102,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,Z7191,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3988 u72 72),(R Z7427 u88 88),(R u65 Z34 65)⟩,⟨Z998,(R (R Z4914 u78 78) u103 103),Z998,Z998⟩,⟨(R u93 Z1613 93),Z5416,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2928 113),(R Z6554 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4218 u100 100),Z7778,(R u65 Z226 65)⟩,⟨(R Z1142 u88 88),(R (R Z5021 u100 100) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5569 u103 103),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z6824 u88 88),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z488,(R (R Z4596 u100 100) u103 103),Z488,Z488⟩,⟨Z1309,(R Z5128 u78 78),Z1309,Z1309⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5793 u100 100) u102 102),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3488,(R Z6978 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z758,(R Z4798 u72 72),Z758,Z758⟩,⟨Z1425,Z5252,Z1425,Z1425⟩,⟨(R u113 Z2614 113),Z6190,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3677,(R Z7249 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4050 u78 78),(R (R Z7502 u88 88) u92 92),(R u65 Z66 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4938,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1646 u16 16),Z5442,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2988,Z6678,Z2988,Z2988⟩⟩,⟨⟨Z270,Z4316,Z270,Z270⟩,⟨Z1160,(R Z5059 u78 78),Z1160,Z1160⟩,⟨(R u43 Z2212 43),(R (R Z5617 u100 100) u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6896,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4726,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1325,(R (R Z5164 u78 78) u100 100),Z1325,Z1325⟩,⟨(R u49 Z2496 49),Z5861,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3540,(R Z7053 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4819 u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1503 93),(R Z5289 u102 102),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2669,Z6298,Z2669,Z2669⟩,⟨Z3733,(R Z7302 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4122 u78 78),(R Z7576 u88 88),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z4960,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,(R Z5475 u100 100),Z1756,Z1756⟩,⟨(R u107 Z3035 107),Z6728,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z343,Z4382,Z343,Z343⟩,⟨Z1194,(R (R Z5080 u78 78) u102 102),Z1194,Z1194⟩,⟨(R u43 Z2245 43),Z5666,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3357,(R Z6921 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4751 u72 72) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1355 u92 92),(R Z5200 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2517 113),Z5997,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,(R Z7130 u92 92),Z3574,Z3574⟩⟩,⟨⟨Z931,(R Z4843 u72 72),Z931,Z931⟩,⟨(R u62 Z1538 62),Z5324,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨Z2731,Z6374,Z2731,Z2731⟩,⟨Z3810,(R (R Z7335 u16 16) u88 88),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7406,(R u65 Z21 65)⟩,⟨Z985,(R Z4891 u72 72),Z985,Z985⟩,⟨(R u93 Z1601 93),Z5379,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2828,(R Z6494 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4178 u78 78),Z7697,(R (R Z190 u72 72) u100 100)⟩,⟨Z1112,(R Z4993 u100 100),Z1112,Z1112⟩,⟨(R Z1965 u40 40),Z5529,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6783 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z455,(R Z4558 u102 102),Z455,Z455⟩,⟨Z1278,(R (R Z5108 u78 78) u103 103),Z1278,Z1278⟩,⟨(R u45 Z2312 45),(R (R Z5761 u102 102) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3451,Z6962,Z3451,Z3451⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4777 u72 72) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1412,Z5234,Z1412,Z1412⟩,⟨(R u113 Z2556 113),Z6126,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3637,(R Z7215 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4004 u72 72),(R Z7434 u92 92),(R u1 Z38 1)⟩,⟨Z1002,Z4921,Z1002,Z1002⟩,⟨Z1617,(R Z5423 u102 102),Z1617,Z1617⟩,⟨(R u62 Z2952 62),Z6570,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4228 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R (R Z5029 u102 102) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2172,Z5588,Z2172,Z2172⟩,⟨(R u62 Z3183 62),(R Z6844 u92 92),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z501,(R (R Z4624 u102 102) u103 103),Z501,Z501⟩,⟨Z1313,(R Z5135 u78 78),Z1313,Z1313⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5804 u100 100),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3495,(R Z6992 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R Z775 u111 111),(R Z4803 u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1430,(R Z5269 u102 102),Z1430,Z1430⟩,⟨Z2628,Z6206,Z2628,Z2628⟩,⟨Z3684,Z7263,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R Z7510 u88 88),(R u65 Z70 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4943 u100 100),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5447 u103 103),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R Z2995 u126 126),Z6702,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4336 u100 100),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1166,(R (R Z5064 u78 78) u100 100),Z1166,Z1166⟩,⟨(R u43 Z2223 43),(R (R Z5625 u102 102) u103 103),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3317,Z6902,Z3317,Z3317⟩⟩,⟨⟨(R u107 Z551 107),(R Z4735 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1333,(R (R Z5171 u78 78) u102 102),Z1333,Z1333⟩,⟨(R u49 Z2505 49),Z5957,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3548,(R Z7061 u16 16),Z3548,Z3548⟩⟩,⟨⟨Z904,(R Z4826 u72 72),Z904,Z904⟩,⟨(R u93 Z1514 93),(R Z5297 u103 103),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2682 49),Z6318,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R (R Z7320 u16 16) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z148,(R Z4134 u78 78),Z7603,Z148⟩,⟨Z1096,Z4967,Z1096,Z1096⟩,⟨(R Z1781 u100 100),(R Z5482 u102 102),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u107 Z3044 107),(R Z6748 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4430,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1199 u88 88),(R Z5087 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u43 Z2252 43),(R (R Z5673 u100 100) u103 103),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3375,(R Z6927 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z613,(R (R Z4755 u72 72) u78 78),Z613,Z613⟩,⟨(R Z1359 u92 92),Z5208,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2523 49),Z6014,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3582,Z7148,Z3582,Z3582⟩⟩,⟨⟨Z936,(R (R Z4860 u72 72) u102 102),Z936,Z936⟩,⟨(R u93 Z1547 93),(R Z5331 u100 100),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u62 Z2754 62),Z6394,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3817,(R (R Z7340 u16 16) u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,Z7415,(R u65 Z25 65)⟩,⟨Z990,(R Z4905 u78 78),Z990,Z990⟩,⟨Z1605,(R Z5389 u100 100),Z1605,Z1605⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6514,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z194,Z4190,Z7713,Z194⟩,⟨Z1126,Z4999,Z1126,Z1126⟩,⟨(R Z2017 u40 40),Z5545,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u109 Z3143 109),(R Z6796 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z472,Z4566,Z472,Z472⟩,⟨Z1284,(R Z5115 u78 78),Z1284,Z1284⟩,⟨(R u109 Z2322 109),(R Z5768 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z6967,Z3456,Z3456⟩⟩,⟨⟨Z696,(R Z4784 u72 72),Z696,Z696⟩,⟨Z1417,(R Z5240 u103 103),Z1417,Z1417⟩,⟨(R u49 Z2576 49),Z6154,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3653,(R Z7231 u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4016 u72 72) u100 100),(R Z7445 u92 92),(R u1 Z42 1)⟩,⟨Z1006,Z4927,Z1006,Z1006⟩,⟨Z1627,Z5430,Z1627,Z1627⟩,⟨(R u62 Z2963 62),Z6590,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z247,Z4250,Z247,Z247⟩,⟨Z1151,(R Z5036 u103 103),Z1151,Z1151⟩,⟨Z2178,Z5595,Z2178,Z2178⟩,⟨(R u64 Z3216 64),Z6879,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4645 u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1317,(R (R Z5150 u78 78) u103 103),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5820 u102 102) u103 103),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3501,Z7004,Z3501,Z3501⟩⟩,⟨⟨(R u112 Z813 112),(R Z4807 u72 72),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1435,Z5276,Z1435,Z1435⟩,⟨Z2652,Z6226,Z2652,Z2652⟩,⟨Z3708,Z7276,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4090 u102 102),Z7535,(R u1 Z91 1)⟩,⟨Z1065,Z4949,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2999,Z6716,Z2999,Z2999⟩⟩,⟨⟨Z300,(R Z4344 u103 103),Z300,Z300⟩,⟨Z1186,(R Z5070 u78 78),Z1186,Z1186⟩,⟨(R u107 Z2229 107),(R Z5632 u103 103),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3324,Z6908,Z3324,Z3324⟩⟩,⟨⟨(R u107 Z558 107),(R Z4739 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1341,(R Z5180 u78 78),Z1341,Z1341⟩,⟨(R u113 Z2509 113),Z5970,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3557,(R Z7083 u88 88),Z3557,Z3557⟩⟩,⟨⟨Z908,(R (R Z4831 u72 72) u103 103),Z908,Z908⟩,⟨(R u93 Z1518 93),Z5313,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2712 113),Z6338,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3773,(R Z7325 u16 16),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z158,(R Z4142 u78 78),(R (R Z7643 u88 88) u92 92),Z158⟩,⟨Z1100,Z4973,Z1100,Z1100⟩,⟨Z1841,(R Z5491 u103 103),Z1841,Z1841⟩,⟨Z3061,(R Z6764 u16 16),Z3061,Z3061⟩⟩,⟨⟨Z356,(R Z4444 u103 103),Z356,Z356⟩,⟨Z1209,(R Z5092 u78 78),Z1209,Z1209⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z5686 u102 102),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3394,Z6933,Z3394,Z3394⟩⟩,⟨⟨(R Z617 u92 92),(R (R (R Z4760 u72 72) u78 78) u102 102),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1363,(R Z5213 u100 100),Z1363,Z1363⟩,⟨(R u49 Z2528 49),Z6050,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3601,(R (R Z7176 u16 16) u88 88),Z3601,Z3601⟩⟩,⟨⟨Z959,(R Z4867 u72 72),Z959,Z959⟩,⟨Z1572,Z5346,Z1572,Z1572⟩,⟨(R (R Z2785 u102 102) u126 126),Z6414,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨Z3842,(R (R Z7354 u16 16) u92 92),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R Z7368 u16 16),(R u1 Z8 1)⟩,⟨Z970,(R (R Z4875 u72 72) u100 100),Z970,Z970⟩,⟨Z1582,Z5357,Z1582,Z1582⟩,⟨(R Z2809 u56 56),Z6438,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z164,(R Z4152 u78 78),(R Z7655 u88 88),Z164⟩,⟨Z1105,(R Z4982 u100 100),Z1105,Z1105⟩,⟨(R Z1862 u40 40),Z5509,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u64 Z3071 64),(R Z6770 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4480 u100 100),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1223 u56 56),(R Z5099 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u45 Z2300 45),Z5697,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3415,Z6941,Z3415,Z3415⟩⟩,⟨⟨(R u109 Z657 109),(R Z4768 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1385,Z5221,Z1385,Z1385⟩,⟨(R u113 Z2549 113),Z6082,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,(R Z7181 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3980 u72 72) u78 78),(R (R Z7424 u88 88) u92 92),(R u65 Z30 65)⟩,⟨Z995,(R Z4911 u78 78),Z995,Z995⟩,⟨(R u93 Z1610 93),(R Z5400 u103 103),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2902 49),(R Z6538 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4204,(R Z7737 u92 92),(R u1 Z206 1)⟩,⟨Z1139,Z5015,Z1139,Z1139⟩,⟨Z2102,(R Z5563 u102 102),Z2102,Z2102⟩,⟨(R u62 Z3165 62),(R (R Z6819 u88 88) u92 92),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨Z483,Z4588,Z483,Z483⟩,⟨Z1304,(R Z5121 u78 78),Z1304,Z1304⟩,⟨(R (R u109 Z2328 109) u111 111),Z5787,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3464,(R Z6974 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4792 u72 72) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1422,(R Z5249 u100 100),Z1422,Z1422⟩,⟨(R u113 Z2604 113),Z6178,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3672,Z7239,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u72 72),Z7459,(R u65 Z63 65)⟩,⟨Z1019,Z4934,Z1019,Z1019⟩,⟨(R u64 Z1638 64),(R Z5436 u103 103),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2982,Z6642,Z2982,Z2982⟩⟩,⟨⟨Z265,(R Z4288 u103 103),Z265,Z265⟩,⟨Z1156,Z5055,Z1156,Z1156⟩,⟨Z2204,Z5611,Z2204,Z2204⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z6891 u92 92),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4664 u103 103),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1322,(R (R (R Z5158 u78 78) u100 100) u103 103),Z1322,Z1322⟩,⟨(R u49 Z2491 49),(R Z5840 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3522,Z7018,Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4816 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5284 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2663,(R (R Z6254 u16 16) u92 92),Z2663,Z2663⟩,⟨Z3719,(R Z7296 u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R Z7573 u88 88),(R u65 Z118 65)⟩,⟨Z1072,(R Z4957 u100 100),Z1072,Z1072⟩,⟨Z1744,Z5472,Z1744,Z1744⟩,⟨(R u107 Z3028 107),Z6723,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z310,Z4360,Z310,Z310⟩,⟨Z1191,(R Z5076 u78 78),Z1191,Z1191⟩,⟨(R u107 Z2240 107),(R Z5663 u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3351,(R Z6918 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z586 u16 16),(R Z4745 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1352,Z5196,Z1352,Z1352⟩,⟨(R u113 Z2514 113),(R Z5989 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R Z7109 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z924,(R (R Z4840 u72 72) u100 100),Z924,Z924⟩,⟨(R u62 Z1535 62),(R Z5319 u102 102),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u113 Z2720 113),(R Z6362 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3797,(R (R Z7332 u16 16) u88 88),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7392 u16 16),(R u1 Z18 1)⟩,⟨Z980,(R (R Z4883 u72 72) u103 103),Z980,Z980⟩,⟨Z1592,(R Z5374 u102 102),Z1592,Z1592⟩,⟨(R u120 Z2818 120),(R Z6458 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z181,(R (R Z4164 u78 78) u103 103),(R Z7683 u88 88),Z181⟩,⟨Z1109,Z4988,Z1109,Z1109⟩,⟨Z1950,Z5518,Z1950,Z1950⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6777 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4512,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R Z5105 u78 78),Z1254,Z1254⟩,⟨(R u45 Z2309 45),(R Z5755 u100 100),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3434,Z6950,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4774 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1409 u92 92),(R Z5227 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2553 113),Z6110,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3632,(R Z7192 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,(R Z3990 u72 72),(R Z7429 u88 88),Z35⟩,⟨Z999,(R Z4915 u78 78),Z999,Z999⟩,⟨(R u93 Z1614 93),Z5418,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2937 113),(R Z6558 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4220 u100 100),Z7787,(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),(R (R Z5022 u100 100) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5574,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z6829 u92 92),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z495,(R Z4600 u100 100),Z495,Z495⟩,⟨Z1310,(R (R Z5130 u78 78) u102 102),Z1310,Z1310⟩,⟨(R u45 Z2336 45),(R (R Z5795 u100 100) u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,(R Z6979 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z772 u111 111),(R Z4799 u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1426,Z5255,Z1426,Z1426⟩,⟨(R u113 Z2616 113),(R Z6194 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3680,(R Z7255 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4052 u78 78),(R Z7503 u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4939,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1654,Z5444,Z1654,Z1654⟩,⟨Z2992,Z6682,Z2992,Z2992⟩⟩,⟨⟨Z273,Z4318,Z273,Z273⟩,⟨Z1161,(R Z5060 u78 78),Z1161,Z1161⟩,⟨(R u43 Z2213 43),(R Z5619 u100 100),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6897,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4728,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1326,(R (R (R Z5165 u78 78) u102 102) u103 103),Z1326,Z1326⟩,⟨(R u49 Z2499 49),Z5903,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3545,(R (R Z7056 u16 16) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1506 93),(R Z5291 u102 102),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u120 Z2672 120),Z6306,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3735,(R (R Z7308 u16 16) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4124 u78 78),Z7598,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4963,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1778 u100 100) u102 102),(R Z5478 u100 100),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨(R u107 Z3037 107),(R Z6732 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4392 u102 102),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1196 u88 88),(R (R Z5081 u78 78) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u43 Z2246 43),Z5669,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3359,(R (R Z6922 u16 16) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4752 u72 72) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1356 u92 92),Z5202,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2518 113),Z5998,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R Z7133 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z932,(R Z4846 u72 72),Z932,Z932⟩,⟨(R u62 Z1539 62),Z5326,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨Z2734,Z6382,Z2734,Z2734⟩,⟨Z3811,(R (R Z7336 u16 16) u88 88),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R Z7411 u88 88),(R u65 Z22 65)⟩,⟨Z986,(R Z4893 u72 72),Z986,Z986⟩,⟨(R u93 Z1602 93),Z5381,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2831,Z6498,Z2831,Z2831⟩⟩,⟨⟨(R Z191 u100 100),(R Z4180 u78 78),Z7700,(R Z191 u100 100)⟩,⟨Z1113,(R Z4994 u102 102),Z1113,Z1113⟩,⟨(R Z1966 u40 40),(R Z5542 u100 100),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6784,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z459,(R Z4560 u102 102),Z459,Z459⟩,⟨(R Z1279 u29 29),(R Z5109 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 Z2314 109),(R Z5762 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,Z6963,Z3452,Z3452⟩⟩,⟨⟨(R Z693 u16 16),(R Z4778 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1414,Z5237,Z1414,Z1414⟩,⟨(R u113 Z2557 113),(R Z6130 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,Z7218,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4010 u72 72),Z7435,(R u1 Z39 1)⟩,⟨Z1003,Z4922,Z1003,Z1003⟩,⟨Z1618,(R Z5424 u103 103),Z1618,Z1618⟩,⟨(R u62 Z2958 62),Z6574,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u65 Z237 65),Z4230,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1148,(R Z5030 u102 102),Z1148,Z1148⟩,⟨Z2175,(R Z5590 u102 102),Z2175,Z2175⟩,⟨Z3211,Z6851,Z3211,Z3211⟩⟩,⟨⟨Z505,(R Z4626 u102 102),Z505,Z505⟩,⟨Z1314,(R Z5137 u78 78),Z1314,Z1314⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z5806 u100 100),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3496,(R Z6997 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4804 u72 72) u100 100),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1432,(R Z5270 u103 103),Z1432,Z1432⟩,⟨Z2648,Z6214,Z2648,Z2648⟩,⟨Z3686,Z7270,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,Z7513,(R u65 Z71 65)⟩,⟨Z1042,(R Z4944 u102 102),Z1042,Z1042⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5448,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2996,Z6713,Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4338 u102 102),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1167,(R (R Z5065 u78 78) u102 102),Z1167,Z1167⟩,⟨(R u43 Z2224 43),(R Z5626 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3318,Z6904,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z554 107),(R Z4736 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1338,(R (R Z5172 u78 78) u103 103),Z1338,Z1338⟩,⟨(R u113 Z2506 113),Z5958,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3551,(R Z7065 u16 16),Z3551,Z3551⟩⟩,⟨⟨Z905,(R Z4828 u72 72),Z905,Z905⟩,⟨(R u93 Z1515 93),Z5300,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2688 49),Z6322,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3765,(R Z7321 u16 16),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z149,(R Z4136 u78 78),(R Z7634 u88 88),Z149⟩,⟨Z1097,Z4969,Z1097,Z1097⟩,⟨(R Z1782 u102 102),(R Z5485 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u107 Z3045 107),(R Z6754 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4436 u100 100),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1204,(R Z5088 u78 78),Z1204,Z1204⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z5679 u100 100),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3378,(R Z6928 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4756 u72 72) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨(R u49 Z2524 49),Z6018,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3583,Z7150,Z3583,Z3583⟩⟩,⟨⟨Z941,(R (R Z4861 u72 72) u103 103),Z941,Z941⟩,⟨(R u93 Z1550 93),Z5339,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2757 u56 56),(R Z6402 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3818,(R (R Z7341 u16 16) u88 88),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,Z7416,(R u65 Z26 65)⟩,⟨Z991,(R Z4906 u78 78),Z991,Z991⟩,⟨Z1606,(R Z5391 u102 102),Z1606,Z1606⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6518,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4192,Z7715,(R u1 Z195 1)⟩,⟨Z1127,Z5001,Z1127,Z1127⟩,⟨(R Z2018 u40 40),Z5548,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u109 Z3145 109),Z6797,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z474,Z4568,Z474,Z474⟩,⟨(R u93 Z1286 93),(R Z5117 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2323 109),(R Z5771 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,Z6968,Z3458,Z3458⟩⟩,⟨⟨(R Z697 u16 16),(R Z4785 u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1418,Z5241,Z1418,Z1418⟩,⟨(R u49 Z2579 49),Z6158,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3654,(R Z7233 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4020 u72 72) u102 102),(R Z7448 u92 92),(R u1 Z43 1)⟩,⟨Z1007,(R Z4928 u100 100),Z1007,Z1007⟩,⟨Z1630,Z5431,Z1630,Z1630⟩,⟨(R u62 Z2965 62),Z6594,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z258,Z4252,Z258,Z258⟩,⟨Z1152,(R Z5039 u103 103),Z1152,Z1152⟩,⟨Z2180,Z5597,Z2180,Z2180⟩,⟨(R u64 Z3218 64),(R Z6885 u16 16),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z509,(R Z4647 u102 102),Z509,Z509⟩,⟨Z1318,(R Z5151 u78 78),Z1318,Z1318⟩,⟨(R u112 (R u104 Z2476 104) 112),(R (R Z5822 u102 102) u103 103),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,⟨Z3505,Z7005,Z3505,Z3505⟩⟩,⟨⟨(R u112 Z822 112),(R Z4810 u72 72),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1437,(R (R Z5277 u100 100) u102 102),Z1437,Z1437⟩,⟨(R Z2653 u56 56),(R Z6238 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3710,Z7285,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4092 u102 102),(R (R Z7568 u88 88) u92 92),(R u1 Z100 1)⟩,⟨(R Z1067 u29 29),Z4951,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5465 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u43 Z3009 43),Z6718,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z304,Z4346,Z304,Z304⟩,⟨Z1187,(R Z5072 u78 78),Z1187,Z1187⟩,⟨(R u107 Z2230 107),(R Z5637 u103 103),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3325,Z6910,Z3325,Z3325⟩⟩,⟨⟨Z559,(R Z4741 u72 72),Z559,Z559⟩,⟨Z1342,(R Z5182 u78 78),Z1342,Z1342⟩,⟨(R u113 Z2510 113),Z5974,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3559,(R Z7085 u92 92),Z3559,Z3559⟩⟩,⟨⟨Z920,(R Z4832 u72 72),Z920,Z920⟩,⟨Z1519,Z5314,Z1519,Z1519⟩,⟨(R u113 Z2713 113),Z6342,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3774,(R Z7327 u16 16),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z159,(R Z4144 u78 78),(R (R Z7644 u88 88) u92 92),Z159⟩,⟨Z1101,Z4976,Z1101,Z1101⟩,⟨Z1852,(R Z5493 u103 103),Z1852,Z1852⟩,⟨(R u64 Z3063 64),(R Z6765 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z359,Z4468,Z359,Z359⟩,⟨Z1213,(R (R Z5093 u78 78) u100 100),Z1213,Z1213⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5687 u103 103),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3395,(R Z6934 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z618,(R (R (R Z4761 u72 72) u78 78) u103 103),Z618,Z618⟩,⟨Z1364,(R Z5214 u102 102),Z1364,Z1364⟩,⟨(R u49 Z2529 49),(R Z6054 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3602,(R Z7177 u16 16),Z3602,Z3602⟩⟩,⟨⟨Z960,(R (R (R Z4868 u72 72) u100 100) u102 102),Z960,Z960⟩,⟨Z1577,Z5349,Z1577,Z1577⟩,⟨Z2787,Z6418,Z2787,Z2787⟩,⟨Z3847,(R (R Z7357 u16 16) u92 92),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R Z7370 u16 16),(R u1 Z9 1)⟩,⟨Z971,(R (R Z4877 u72 72) u102 102),Z971,Z971⟩,⟨Z1589,Z5360,Z1589,Z1589⟩,⟨(R Z2810 u56 56),Z6442,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z166,(R (R Z4156 u78 78) u100 100),(R Z7656 u88 88),Z166⟩,⟨Z1106,(R Z4983 u102 102),Z1106,Z1106⟩,⟨(R Z1863 u40 40),Z5511,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z3076,(R Z6772 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4488 u103 103),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1224 u56 56),(R Z5101 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u45 Z2301 45),Z5706,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,Z6942,Z3417,Z3417⟩⟩,⟨⟨(R u109 Z659 109),(R Z4769 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1397,Z5222,Z1397,Z1397⟩,⟨(R u113 Z2550 113),Z6086,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3616,(R Z7184 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u72 72),(R Z7425 u88 88),(R u65 Z31 65)⟩,⟨Z996,(R (R Z4912 u78 78) u100 100),Z996,Z996⟩,⟨(R u93 Z1611 93),Z5405,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2921 113),(R Z6542 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4214,(R Z7739 u92 92),(R u65 Z221 65)⟩,⟨Z1140,Z5018,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5565 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u62 Z3167 62),(R Z6820 u88 88),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨Z484,(R (R Z4592 u100 100) u102 102),Z484,Z484⟩,⟨Z1307,(R Z5124 u78 78),Z1307,Z1307⟩,⟨Z2329,(R (R (R Z5789 u100 100) u102 102) u103 103),Z2329,Z2329⟩,⟨Z3465,(R Z6975 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z749 u16 16),(R Z4793 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1423,(R Z5250 u102 102),Z1423,Z1423⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3674,Z7246,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4047 u72 72),Z7471,(R u65 Z64 65)⟩,⟨Z1025,Z4936,Z1025,Z1025⟩,⟨(R u64 Z1640 64),Z5437,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2986,Z6646,Z2986,Z2986⟩⟩,⟨⟨Z267,Z4312,Z267,Z267⟩,⟨Z1157,(R Z5057 u78 78),Z1157,Z1157⟩,⟨Z2205,Z5614,Z2205,Z2205⟩,⟨(R (R Z3261 u111 111) u128 128),Z6892,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4672 u103 103),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1323,(R (R Z5159 u78 78) u100 100),Z1323,Z1323⟩,⟨(R u49 Z2492 49),(R Z5842 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3524,Z7032,Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4817 u72 72) u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z5285 u102 102) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u120 Z2665 120),(R Z6258 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3721,(R (R Z7297 u16 16) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4112,(R Z7574 u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R Z4958 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,(R (R Z5473 u100 100) u102 102),Z1754,Z1754⟩,⟨(R u107 Z3031 107),Z6724,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z320,Z4375,Z320,Z320⟩,⟨Z1192,(R Z5078 u78 78),Z1192,Z1192⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5664 u102 102),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3352,(R Z6919 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z587 u16 16),(R Z4748 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1353,Z5198,Z1353,Z1353⟩,⟨(R u113 Z2515 113),(R Z5990 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,Z7119,Z3569,Z3569⟩⟩,⟨⟨Z926,(R (R Z4841 u72 72) u102 102),Z926,Z926⟩,⟨Z1536,(R Z5320 u103 103),Z1536,Z1536⟩,⟨(R u113 Z2725 113),Z6366,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3799,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R Z7399 u88 88),(R u65 Z19 65)⟩,⟨Z983,(R (R Z4886 u72 72) u103 103),Z983,Z983⟩,⟨(R u93 Z1599 93),(R Z5375 u103 103),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u120 Z2820 120),(R Z6478 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4166 u78 78),(R Z7688 u92 92),(R Z188 u72 72)⟩,⟨Z1110,Z4990,Z1110,Z1110⟩,⟨Z1962,Z5520,Z1962,Z1962⟩,⟨(R (R Z3101 u92 92) u128 128),Z6779,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4554 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1275 u29 29),(R (R Z5106 u78 78) u100 100),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u45 Z2310 45),(R Z5758 u100 100),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3436,(R Z6959 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z676,(R (R Z4775 u72 72) u100 100),Z676,Z676⟩,⟨(R Z1410 u92 92),Z5229,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2554 113),Z6114,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3633,Z7193,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3992 u72 72),(R Z7430 u88 88),(R u1 Z36 1)⟩,⟨Z1000,(R Z4918 u78 78),Z1000,Z1000⟩,⟨Z1615,Z5419,Z1615,Z1615⟩,⟨Z2942,(R Z6561 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z231 65),(R Z4222 u102 102),Z7791,(R u65 Z231 65)⟩,⟨(R Z1144 u88 88),(R Z5023 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5576,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 (R u62 Z3174 62) 64),(R Z6839 u92 92),(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨Z499,(R Z4612 u100 100),Z499,Z499⟩,⟨Z1311,(R (R Z5131 u78 78) u103 103),Z1311,Z1311⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5796 u100 100) u103 103),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3491,(R Z6980 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z773 u111 111),(R Z4800 u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1427,Z5257,Z1427,Z1427⟩,⟨(R u113 Z2617 113),Z6198,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3682,Z7258,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R Z7507 u88 88),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),Z4940,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5445 u100 100),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R Z2993 u126 126),Z6690,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4320,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1164,(R Z5061 u78 78),Z1164,Z1164⟩,⟨(R u43 Z2214 43),(R Z5622 u100 100),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3271 64),Z6899,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4733 u72 72) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1327,(R (R Z5166 u78 78) u102 102),Z1327,Z1327⟩,⟨(R u49 Z2500 49),Z5953,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3546,(R (R Z7058 u16 16) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4823 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1507 93),(R Z5292 u103 103),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2678 u100 100),(R Z6310 u92 92),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3737,(R (R Z7310 u16 16) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4130 u78 78),Z7600,(R u65 Z130 65)⟩,⟨Z1091,Z4965,Z1091,Z1091⟩,⟨(R (R Z1779 u100 100) u102 102),(R Z5480 u100 100),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u107 Z3041 107),(R Z6738 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4396 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1197 u88 88),(R Z5082 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u43 Z2250 43),Z5671,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3372,(R Z6923 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z602,(R (R Z4753 u72 72) u78 78),Z602,Z602⟩,⟨(R Z1357 u92 92),Z5205,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2519 113),Z6002,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3578,Z7141,Z3578,Z3578⟩⟩,⟨⟨Z933,(R Z4848 u72 72),Z933,Z933⟩,⟨(R Z1540 u29 29),Z5328,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u62 Z2742 62),Z6386,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3813,(R (R Z7338 u16 16) u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R Z7413 u92 92),(R u65 Z23 65)⟩,⟨Z988,(R Z4902 u72 72),Z988,Z988⟩,⟨Z1603,(R Z5384 u100 100),Z1603,Z1603⟩,⟨(R Z2839 u103 103),Z6502,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z4186 u78 78),Z7702,(R (R Z192 u72 72) u100 100)⟩,⟨Z1114,(R Z4995 u103 103),Z1114,Z1114⟩,⟨(R Z1967 u40 40),(R Z5543 u102 102),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z3105,Z6788,Z3105,Z3105⟩⟩,⟨⟨Z463,(R Z4562 u103 103),Z463,Z463⟩,⟨(R u93 Z1281 93),(R Z5112 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2316 109),(R Z5765 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,Z6964,Z3454,Z3454⟩⟩,⟨⟨(R Z694 u16 16),(R Z4781 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1415,(R Z5238 u100 100),Z1415,Z1415⟩,⟨(R u113 Z2558 113),Z6134,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3641,Z7220,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u72 72),Z7442,(R u1 Z40 1)⟩,⟨Z1004,Z4923,Z1004,Z1004⟩,⟨Z1623,Z5425,Z1623,Z1623⟩,⟨(R u62 Z2959 62),Z6582,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u65 Z239 65),Z4232,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1149,(R Z5033 u102 102),Z1149,Z1149⟩,⟨Z2176,(R Z5591 u103 103),Z2176,Z2176⟩,⟨(R u64 Z3213 64),Z6852,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4628 u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1315,(R (R Z5148 u78 78) u100 100),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5815 u100 100),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,(R Z6999 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z809,(R (R Z4805 u72 72) u102 102),Z809,Z809⟩,⟨Z1433,Z5271,Z1433,Z1433⟩,⟨(R Z2650 u56 56),Z6218,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3688,Z7273,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z88,(R Z4086 u100 100),(R Z7523 u92 92),Z88⟩,⟨(R Z1063 u29 29),(R Z4945 u103 103),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5451,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R Z2997 u126 126),Z6714,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4340 u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1173,(R (R Z5066 u78 78) u103 103),Z1173,Z1173⟩,⟨(R u43 Z2225 43),(R Z5629 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3321,(R Z6905 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z556 107),(R Z4737 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1339,(R (R Z5175 u78 78) u103 103),Z1339,Z1339⟩,⟨(R u113 Z2507 113),Z5962,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3553,(R Z7070 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z906,(R (R Z4829 u72 72) u100 100),Z906,Z906⟩,⟨(R u93 Z1516 93),Z5302,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2694 49),Z6330,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3767,(R (R Z7322 u16 16) u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z150,(R Z4138 u78 78),(R Z7636 u88 88),Z150⟩,⟨Z1098,(R Z4970 u100 100),Z1098,Z1098⟩,⟨(R u43 Z1789 43),(R Z5487 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z3047,Z6755,Z3047,Z3047⟩⟩,⟨⟨(R Z352 u103 103),(R Z4440 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1206,(R Z5089 u78 78),Z1206,Z1206⟩,⟨(R u107 Z2271 107),(R Z5681 u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3392,(R Z6929 u16 16),Z3392,Z3392⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4758 u72 72) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1361,Z5210,Z1361,Z1361⟩,⟨(R u49 Z2525 49),Z6022,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R Z7173 u16 16),Z3585,Z3585⟩⟩,⟨⟨Z957,(R Z4862 u72 72),Z957,Z957⟩,⟨Z1556,(R Z5344 u102 102),Z1556,Z1556⟩,⟨(R u120 Z2764 120),Z6406,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3823,(R Z7344 u16 16),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,Z7418,(R u65 Z27 65)⟩,⟨Z992,(R Z4907 u78 78),Z992,Z992⟩,⟨Z1607,(R Z5394 u102 102),Z1607,Z1607⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6522,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u1 Z199 1),Z4194,(R Z7733 u92 92),(R u1 Z199 1)⟩,⟨Z1128,(R Z5012 u100 100),Z1128,Z1128⟩,⟨(R Z2020 u40 40),Z5550,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6801,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z475,Z4578,Z475,Z475⟩,⟨(R u93 Z1287 93),(R (R Z5118 u78 78) u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2324 109),(R Z5773 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z6969,Z3460,Z3460⟩⟩,⟨⟨Z724,(R Z4786 u72 72),Z724,Z724⟩,⟨Z1419,Z5244,Z1419,Z1419⟩,⟨(R u49 Z2588 49),Z6161,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3656,(R Z7234 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4024 u72 72) u103 103),(R Z7451 u92 92),(R u1 Z44 1)⟩,⟨Z1008,(R Z4929 u102 102),Z1008,Z1008⟩,⟨(R u64 Z1632 64),Z5433,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2970,Z6614,Z2970,Z2970⟩⟩,⟨⟨Z261,Z4254,Z261,Z261⟩,⟨Z1153,(R Z5041 u103 103),Z1153,Z1153⟩,⟨Z2201,(R Z5608 u100 100),Z2201,Z2201⟩,⟨(R u64 Z3220 64),Z6886,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4648 u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1319,(R Z5154 u78 78),Z1319,Z1319⟩,⟨(R u112 (R u104 Z2479 104) 112),(R Z5825 u102 102),(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,⟨Z3517,Z7006,Z3517,Z3517⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4812 u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1439,(R (R Z5278 u100 100) u103 103),Z1439,Z1439⟩,⟨(R Z2654 u56 56),(R Z6242 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3712,(R Z7293 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4094 u103 103),(R Z7569 u88 88),(R u65 Z115 65)⟩,⟨(R Z1068 u29 29),Z4952,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5466 u103 103),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u43 Z3015 43),(R Z6719 u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z307,Z4348,Z307,Z307⟩,⟨Z1188,(R Z5073 u78 78),Z1188,Z1188⟩,⟨(R u107 Z2232 107),Z5640,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3328,Z6913,Z3328,Z3328⟩⟩,⟨⟨Z565,(R (R Z4742 u72 72) u100 100),Z565,Z565⟩,⟨Z1343,(R Z5191 u78 78),Z1343,Z1343⟩,⟨(R u113 Z2511 113),Z5978,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3560,(R Z7097 u92 92),Z3560,Z3560⟩⟩,⟨⟨Z921,(R Z4835 u72 72),Z921,Z921⟩,⟨Z1531,Z5315,Z1531,Z1531⟩,⟨(R u113 Z2714 113),Z6350,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3793,(R Z7328 u16 16),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z160,(R Z4149 u78 78),(R (R Z7647 u88 88) u92 92),Z160⟩,⟨Z1102,Z4978,Z1102,Z1102⟩,⟨Z1853,Z5496,Z1853,Z1853⟩,⟨(R u64 Z3065 64),(R Z6766 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z365,Z4474,Z365,Z365⟩,⟨Z1215,(R (R Z5094 u78 78) u102 102),Z1215,Z1215⟩,⟨(R u107 Z2278 107),(R Z5690 u103 103),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3397,(R Z6936 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4762 u72 72) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1365,(R Z5215 u103 103),Z1365,Z1365⟩,⟨(R u49 Z2530 49),(R Z6061 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3603,(R (R Z7178 u16 16) u92 92),Z3603,Z3603⟩⟩,⟨⟨Z967,(R (R (R Z4869 u72 72) u100 100) u103 103),Z967,Z967⟩,⟨Z1578,Z5351,Z1578,Z1578⟩,⟨Z2801,Z6422,Z2801,Z2801⟩,⟨Z3854,(R (R Z7358 u16 16) u92 92),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31792 ok31792)
