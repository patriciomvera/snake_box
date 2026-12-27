import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s17025 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112158642372636) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 127554355527716) (lf 11342766245) (lf 11342766245)) (lf 1007691) (lf 3473789)) (node (node (lf 6198790635083801870468) (lf 927828392173748254) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99517816152213) (lf 108203214782563847118569510) (lf 14227767363)) (node (node (lf 9731940489) (lf 12080611380) (lf 9731940489) (lf 9731940489)) (lf 40136939708425) (lf 68727329300565) (lf 774698309201002512)) (node (node (lf 12550660251) (lf 100064014860342) (lf 12550660251) (lf 12550660251)) (lf 44535523155985) (lf 3309861) (lf 116558433779736))) (node (node (node (lf 1409359877) (lf 756691607138664478) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 129756331606096) (lf 129205167038635) (lf 129205167038635)) (lf 6241820701) (lf 107212048416784)) (node (node (lf 11476885643) (lf 113260972589096) (lf 11476885643) (lf 11476885643)) (lf 1107986125593821334) (lf 15638241481) (lf 102265521160250)) (node (node (lf 46732801155093) (lf 12483166266) (lf 46732801155093) (lf 46732801155093)) (lf 8560262142083443753096) (lf 2023667) (lf 7527109330774125920272)) (node (node (lf 87421510402190) (lf 927851481917931592) (lf 87421510402190) (lf 87421510402190)) (lf 62128917192721) (lf 3260741) (lf 837753101091291160))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 129756331606096) (lf 11611185293) (lf 11611185293)) (lf 1990885) (lf 10940039198)) (node (node (lf 918828891648401546) (lf 98967589650476) (lf 918828891648401546) (lf 918828891648401546)) (lf 137451504222362) (lf 68727060930661) (lf 13087260768)) (node (node (lf 1237015) (lf 14227865684) (lf 1237015) (lf 1237015)) (lf 130305886871693) (lf 16846315707) (lf 79173159485456)) (node (node (lf 125906229469349) (lf 8322416736) (lf 125906229469349) (lf 125906229469349)) (lf 1098997070629994644) (lf 3391835) (lf 756691601501437980))) (node (node (node (lf 40133852274697) (lf 819742002056183838) (lf 40133852274697) (lf 40133852274697)) (lf 102816619585683) (lf 7852564549) (lf 13087637548)) (node (node (lf 927820697673220230) (lf 837764096207568940) (lf 927820697673220230) (lf 927820697673220230)) (lf 125908377215173) (lf 16040935630) (lf 79171279880208)) (node (node (lf 12282159239) (lf 918833287546896436) (lf 12282159239) (lf 12282159239)) (lf 61028331806795) (lf 3375377) (lf 711652311524687896)) (node (node (lf 819747502366670982) (lf 97865930522636) (lf 819747502366670982) (lf 819747502366670982)) (lf 1777753) (lf 3285391) (lf 13825064988)))) (node (node (node (node (lf 1138821) (lf 7516979228) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 127554489745446) (lf 15637749927) (lf 15637749927)) (lf 1810635) (lf 3383707)) (node (node (lf 7379454317793767399558) (lf 954849990877544478) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 99517749035156) (lf 16040911047) (lf 1015843)) (node (node (lf 10134659219) (lf 112162400469046) (lf 10134659219) (lf 10134659219)) (lf 99135754527527676485877828) (lf 13724936101521842143284) (lf 109960827043856)) (node (node (lf 10478164980977407000588) (lf 927843786276061242) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 62128917192783) (lf 3309863) (lf 10201579544))) (node (node (node (lf 4630618117) (lf 6715389548831227346974) (lf 4630618117) (lf 4630618117)) (node (lf 1053936882281627786) (lf 93469494558756) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14832804045) (lf 107212585287704)) (node (node (lf 15944059559947) (lf 11275305000) (lf 15944059559947) (lf 15944059559947)) (lf 3691323417) (lf 7315742763) (lf 109964249923656)) (node (node (lf 99516071190675) (lf 116561655005256) (lf 99516071190675) (lf 99516071190675)) (lf 13893214411) (lf 16577781943) (lf 837748703850086416)) (node (node (lf 417827) (lf 109959619510344) (lf 417827) (lf 417827)) (lf 114912724066449) (lf 3162443) (lf 900803494800850968))) (node (node (node (lf 2617319431) (lf 10604232734) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 130857722298476) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1990887) (lf 837759151492251678)) (node (node (lf 17043571204107) (lf 112161729380396) (lf 17043571204107) (lf 17043571204107)) (lf 8523276319) (lf 68726792233005) (lf 684626310076760080)) (node (node (lf 3691192343) (lf 917600) (lf 3691192343) (lf 3691192343)) (lf 130306960662733) (lf 1711436586065756268) (lf 79173293932560)) (node (node (lf 8412526040113757855906) (lf 7674512142180183867400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 729111) (lf 3440993) (lf 11274616860))) (node (node (node (lf 79791760605869319544422404) (lf 837756399626174494) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 8929061900174174208146) (lf 16443580645) (lf 12080930868)) (node (node (lf 1187857) (lf 918828890439909420) (lf 1187857) (lf 1187857)) (lf 8412634141899923931268) (lf 62129856913489) (lf 6715326490739862650896)) (node (node (lf 10330573011789929414664) (lf 98964503232564) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12322920481182758551566) (lf 3375389) (lf 6715371531134182948888)) (node (node (lf 1035927981061849222) (lf 8707800028486463782924) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510288969) (lf 3506545) (lf 1015836)))) (node (node (node (node (lf 1204359) (lf 8456634396) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 114361155321906) (lf 128104447385737) (lf 128104447385737)) (lf 1663131) (lf 13087408144)) (node (node (lf 5033271307) (lf 86869875228702) (lf 5033271307) (lf 5033271307)) (lf 1499191) (lf 1908841) (lf 107214464335924)) (node (node (lf 801725406134829203) (lf 12214730806) (lf 801725406134829203) (lf 801725406134829203)) (lf 128106595147973) (lf 16443547861) (lf 9664593936)) (node (node (lf 1279072873654419468) (lf 102262903799866) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 62127843418185) (lf 3244331) (lf 6863008534118911098904))) (node (node (node (lf 10000343173) (lf 774706004842872862) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 129753378816036) (lf 59926403964941) (lf 59926403964941)) (lf 193520556802136) (lf 100066497314844)) (node (node (lf 42334217707533) (lf 7527091329569755938856) (lf 42334217707533) (lf 42334217707533)) (lf 1531963) (lf 16846266603) (lf 112163273293900)) (node (node (lf 117108257235077) (lf 116561923440716) (lf 117108257235077) (lf 117108257235077)) (lf 1679437) (lf 2007257) (lf 900799097828081680)) (node (node (lf 1466531) (lf 112158508318796) (lf 1466531) (lf 1466531)) (lf 1744981) (lf 3490125) (lf 918817894384107544))) (node (node (node (lf 11208302727) (lf 7527082316872943042590) (lf 11208302727) (lf 11208302727)) (lf 11544101008) (lf 1925283) (lf 107212987695134)) (node (node (lf 113809185431691) (lf 11543642156) (lf 113809185431691) (lf 113809185431691)) (lf 1630403) (lf 130307430383788) (lf 7379382255796850196496)) (node (node (lf 10268893331) (lf 1032304) (lf 10268893331) (lf 10268893331)) (lf 130305886822541) (lf 1720444884832141422) (lf 918817891967795224)) (node (node (lf 1368103) (lf 90169080578056) (lf 1368103) (lf 1368103)) (lf 1540295949652901910) (lf 3539297) (lf 92367298560028))) (node (node (node (lf 110511187370119) (lf 900806794409476126) (lf 110511187370119) (lf 110511187370119)) (lf 3557187605) (lf 15906676933) (lf 12483584058)) (node (node (lf 10035389073414974177288) (lf 100067638165556) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 5302198343) (lf 1657386792527921232) (lf 7600770206279531741200)) (node (node (lf 972861642219094152) (lf 837769594571014198) (lf 972861642219094152) (lf 972861642219094152)) (lf 936862535504150670) (lf 3490077) (lf 7600833261072361553944)) (node (node (lf 57727112241189) (lf 129752305074196) (lf 57727112241189) (lf 57727112241189)) (lf 1777877) (lf 3252619) (lf 98964368424988)))) (node (node (node (node (lf 1335443) (lf 7527028273677414498334) (lf 1335443) (lf 1335443)) (node (lf 10994520700901422022666) (lf 1933420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 6510321741) (lf 878304191582781456)) (node (node (lf 11476770955) (lf 100066832859176) (lf 11476770955) (lf 11476770955)) (lf 3691405351) (lf 108807456308923179341512744) (lf 954870335600754742)) (node (node (lf 46731190509587) (lf 112162668904506) (lf 46731190509587) (lf 46731190509587)) (lf 128106595131529) (lf 1103514964915290292) (lf 810727106220032016)) (node (node (lf 87421510402190) (lf 918844281589432392) (lf 87421510402190) (lf 87421510402190)) (lf 62127843418129) (lf 3359035) (lf 819738703387082776))) (node (node (node (lf 11074117765) (lf 102265185058846) (lf 11074117765) (lf 11074117765)) (node (lf 15906218155) (lf 97867943788586) (lf 15906218155) (lf 15906218155)) (lf 942183) (lf 10939662364)) (node (node (lf 112709673787525) (lf 837761896110571560) (lf 112709673787525) (lf 112709673787525)) (lf 138001260109995) (lf 16846250155) (lf 116559172321364)) (node (node (lf 954846693886673028) (lf 116562057658446) (lf 954846693886673028) (lf 954846693886673028)) (lf 100344237589254090412032012) (lf 8389615731) (lf 918813496337596432)) (node (node (lf 88255274414891845003001860) (lf 116556554829908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 134704470204565) (lf 3424597) (lf 83571340214296))) (node (node (node (lf 11208417415) (lf 6863008537417445982238) (lf 11208417415) (lf 11208417415)) (lf 100617462112403) (lf 7047258181) (lf 89620801896478)) (node (node (lf 113810124955787) (lf 810742499382820908) (lf 113810124955787) (lf 113810124955787)) (lf 97926681079912863791333380) (lf 69826572574799) (lf 684626316653428752)) (node (node (lf 10671546515) (lf 819754096684089396) (lf 10671546515) (lf 10671546515)) (lf 8707854109071898132620) (lf 3293443) (lf 6641539518842936737816)) (node (node (lf 88859811120682653817520134) (lf 1146892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 2023623) (lf 3178857) (lf 12080021532))) (node (node (node (lf 92919001391241) (lf 918821192918990878) (lf 92919001391241) (lf 92919001391241)) (lf 64324987412501) (lf 15369543845) (lf 13691805772)) (node (node (lf 9731956877) (lf 113261777895476) (lf 9731956877) (lf 9731956877)) (lf 15503843527) (lf 16846315699) (lf 711647914417700880)) (node (node (lf 2080612379) (lf 918834387863830582) (lf 2080612379) (lf 2080612379)) (lf 1712209) (lf 3522847) (lf 102264782405656)) (node (node (lf 2751766537) (lf 91270471270436) (lf 2751766537) (lf 2751766537)) (lf 1777817) (lf 3375485) (lf 102262098051100))))) (node (node (node (node (node (lf 90119) (lf 954876376337989660) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 129753378816036) (lf 92919941079177) (lf 92919941079177)) (lf 614427) (lf 3506557)) (node (node (lf 7379382255801213173892) (lf 927828393113272350) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 134702322573477) (lf 16577798375) (lf 14228676692)) (node (node (lf 14026940557) (lf 12080627764) (lf 14026940557) (lf 14026940557)) (lf 57729796874309) (lf 68727329169461) (lf 98965710602256)) (node (node (lf 12550627475) (lf 900822188511789114) (lf 12550627475) (lf 12550627475)) (lf 53331750412361) (lf 3326245) (lf 10201333784))) (node (node (node (lf 4630585349) (lf 756691607272882206) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022219) (lf 130855843250256) (lf 129205167022219) (lf 129205167022219)) (lf 8389369933) (lf 878288798956634136)) (node (node (lf 13624500363) (lf 116559507521576) (lf 13624500363) (lf 13624500363)) (lf 135252212498582) (lf 15638241449) (lf 102263037648954)) (node (node (lf 29139004465157) (lf 12483264570) (lf 29139004465157) (lf 29139004465157)) (lf 1663051) (lf 2023655) (lf 7600896307069098344464)) (node (node (lf 303139) (lf 954873080621727816) (lf 303139) (lf 303139)) (lf 114912858317001) (lf 3293509) (lf 837753101896597528))) (node (node (node (lf 7231862348606289805445) (lf 10603986974) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218149) (lf 130855843250256) (lf 15906218149) (lf 15906218149)) (lf 1876163) (lf 13087522846)) (node (node (lf 918828891447050372) (lf 100067101294636) (lf 918828891447050372) (lf 918828891447050372)) (lf 3959873567) (lf 68727060930637) (lf 13087260784)) (node (node (lf 1677910035) (lf 14227996756) (lf 1677910035) (lf 1677910035)) (lf 121510062301381) (lf 16846250171) (lf 79173293703184)) (node (node (lf 99517413499013) (lf 8456634464) (lf 99517413499013) (lf 99517413499013)) (lf 1098999269653250196) (lf 3318163) (lf 10603446300))) (node (node (node (lf 40134926016521) (lf 7379535385880762466334) (lf 40134926016521) (lf 40134926016521)) (lf 133603213631667) (lf 7852564517) (lf 107213927219244)) (node (node (lf 927828394321764490) (lf 837764097147093036) (lf 927828394321764490) (lf 927828394321764490)) (lf 117111478853765) (lf 16040902862) (lf 79172353622032)) (node (node (lf 6715326495144419672198) (lf 918833288486420532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 61028331806735) (lf 3522833) (lf 711652312329994264)) (node (node (lf 1035927981128999074) (lf 114358605185036) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 6510288981) (lf 3375473) (lf 14227767324)))) (node (node (node (node (lf 1204357) (lf 8322285596) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 129753513033766) (lf 128104447402121) (lf 128104447402121)) (lf 2056413) (lf 3473791)) (node (node (lf 7379454317793767399556) (lf 86868935573534) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 134152566751396) (lf 16040911015) (lf 1335420)) (node (node (lf 10403094675) (lf 113261912113206) (lf 10403094675) (lf 10403094675)) (lf 99135164195684672269221896) (lf 16443662549) (lf 112159850332176)) (node (node (lf 1279072873654468628) (lf 102262098362426) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 53331750412305) (lf 3326247) (lf 7379508360984463310872))) (node (node (node (lf 4630683653) (lf 6862963501421172195358) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 97867541135396) (lf 1417261) (lf 1417261)) (lf 14832795852) (lf 107212987154460)) (node (node (lf 15944059559941) (lf 11275321384) (lf 15944059559941) (lf 15944059559941)) (lf 3557105689) (lf 7449960523) (lf 109964250038344)) (node (node (lf 117108257235091) (lf 13422690376) (lf 117108257235091) (lf 117108257235091)) (lf 15772262603) (lf 2023669) (lf 837748703984304144)) (node (node (lf 1351843) (lf 927853679867445324) (lf 1351843) (lf 1351843)) (lf 114912791199888) (lf 3342667) (lf 900803495874592792))) (node (node (node (lf 2617368583) (lf 6715425577628246376478) (lf 2617368583) (lf 2617368583)) (node (lf 1417385) (lf 8707908152260916215888) (lf 1417385) (lf 1417385)) (lf 1892547) (lf 878304192522305566)) (node (node (lf 17043571204103) (lf 113261241024556) (lf 17043571204103) (lf 17043571204103)) (lf 565315) (lf 130307833233580) (lf 5829855753602429288464)) (node (node (lf 2080563219) (lf 1015904) (lf 2080563219) (lf 2080563219)) (lf 121510062301325) (lf 1711436586065756252) (lf 756688302966538264)) (node (node (lf 8412490009117514285188) (lf 1114120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 974919) (lf 3473761) (lf 819747494782369820))) (node (node (node (lf 84122371432583) (lf 837756400431480862) (lf 84122371432583) (lf 84122371432583)) (lf 8929061901273685835922) (lf 15638241477) (lf 12080144436)) (node (node (lf 9346855575561) (lf 954857686519414828) (lf 9346855575561) (lf 9346855575561)) (lf 8412670170696942895236) (lf 62129722695761) (lf 6862900443329807499280)) (node (node (lf 84122774184073) (lf 7379535399074901999670) (lf 84122774184073) (lf 84122774184073)) (lf 12322920481182758518798) (lf 3391773) (lf 94568200896536)) (node (node (lf 1384489) (lf 91268994875406) (lf 1384489) (lf 1384489)) (lf 6510288921) (lf 3178869) (lf 1032220)))) (node (node (node (node (lf 1597575) (lf 8456732700) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 1605700) (lf 15637749897) (lf 15637749897)) (lf 2056347) (lf 819744752043212816)) (node (node (lf 2885804043) (lf 86869875327006) (lf 2885804043) (lf 2885804043)) (lf 450611) (lf 62129454243913) (lf 900827140072210486)) (node (node (lf 1220629) (lf 12214829110) (lf 1220629) (lf 1220629)) (lf 128106595147913) (lf 16443547829) (lf 9664692240)) (node (node (lf 1302559) (lf 102263038017594) (lf 1302559) (lf 1302559)) (lf 44535388905489) (lf 3162419) (lf 7379517368183718068248))) (node (node (node (lf 11074084997) (lf 774706005782396958) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 134151425392676) (lf 59926403915789) (lf 59926403915789)) (lf 193520556802128) (lf 107214597963804)) (node (node (lf 42334217805837) (lf 7600878305864728363048) (lf 42334217805837) (lf 42334217805837)) (lf 3959840811) (lf 15906726091) (lf 116561319690324)) (node (node (lf 117110136316053) (lf 13690994764) (lf 117110136316053) (lf 117110136316053)) (lf 42336231399437) (lf 135256306680024) (lf 900799098767605776)) (node (node (lf 29140078370853) (lf 112158642667596) (lf 29140078370853) (lf 29140078370853)) (lf 64327135043605) (lf 3359055) (lf 918817895189413912))) (node (node (node (lf 13355786375) (lf 810734801861902366) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 1990851) (lf 89620801781790)) (node (node (lf 87420906365063) (lf 11543740460) (lf 87420906365063) (lf 87420906365063)) (lf 1663171) (lf 1957999) (lf 7526956208386795044880)) (node (node (lf 10671562903) (lf 1032316) (lf 10671562903) (lf 10671562903)) (lf 130306960629901) (lf 3227907) (lf 83571205439512)) (node (node (lf 10846928731713944436742) (lf 91268592222216) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1777863) (lf 3228003) (lf 92367432777756))) (node (node (node (lf 84122371432581) (lf 900806795214782494) (lf 84122371432581) (lf 84122371432581)) (lf 7852171315) (lf 15906676901) (lf 13087752250)) (node (node (lf 1225023080250851340) (lf 102266661453876) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 13893181639) (lf 7852679219) (lf 711647912404434960)) (node (node (lf 118757524684936) (lf 837769594705231926) (lf 118757524684936) (lf 118757524684936)) (lf 1071971074416656526) (lf 3522845) (lf 774702707247513624)) (node (node (lf 2751782921) (lf 130851816718356) (lf 2751782921) (lf 2751782921)) (lf 14564368537) (lf 3449251) (lf 98964502642716)))) (node (node (node (node (lf 1597587) (lf 7822176178857304195102) (lf 1597587) (lf 1597587)) (node (lf 10994736881380184383522) (lf 1949806) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 8389402717) (lf 89619862126608)) (node (node (lf 13624254603) (lf 102265856147496) (lf 13624254603) (lf 13624254603)) (lf 100617260679318) (lf 13282160193960348811304) (lf 107214598307894)) (node (node (lf 15944596496389) (lf 113262180548666) (lf 15944596496389) (lf 15944596496389)) (lf 7969930299079227113608) (lf 8523800691) (lf 6863008529720864587792)) (node (node (lf 10671571094) (lf 918844282663174216) (lf 10671571094) (lf 10671571094)) (lf 62128917192777) (lf 3350935) (lf 819738703521300504))) (node (node (node (lf 13221601413) (lf 109961766567966) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 129753781469226) (lf 95119232770189) (lf 95119232770189)) (lf 106994141370981130044981282) (lf 13087146012)) (node (node (lf 112711552868493) (lf 837761898123837480) (lf 112711552868493) (lf 112711552868493)) (lf 102816283967642) (lf 15772246187) (lf 116561319805012)) (node (node (lf 954862087250813074) (lf 13825212494) (lf 954862087250813074) (lf 954862087250813074)) (lf 100344827885064449117683724) (lf 8389615723) (lf 918813497277120528)) (node (node (lf 99517413531813) (lf 116556689047636) (lf 99517413531813) (lf 99517413531813)) (lf 1098999269854716100) (lf 3359063) (lf 83571206127640))) (node (node (node (lf 13356032135) (lf 7822239229252087496734) (lf 13356032135) (lf 13356032135)) (lf 133602945179827) (lf 7047258149) (lf 107212987940894)) (node (node (lf 113810124955783) (lf 7379517379178834346028) (lf 113810124955783) (lf 113810124955783)) (lf 97926681115941660810297348) (lf 131407344877774) (lf 9663905808)) (node (node (lf 12282159251) (lf 7527109350565335220276) (lf 12282159251) (lf 12282159251)) (lf 8707854107422429315212) (lf 3326211) (lf 6862900447727854010392)) (node (node (lf 100616656707719) (lf 129751768203276) (lf 100616656707719) (lf 100616656707719)) (lf 1630359) (lf 3211625) (lf 12214255644))) (node (node (node (lf 110511187435657) (lf 918821193724297246) (lf 110511187435657) (lf 110511187435657)) (lf 3557072917) (lf 7449944167) (lf 13826023502)) (node (node (lf 9731956873) (lf 116560312827956) (lf 9731956873) (lf 9731956873)) (lf 13893165191) (lf 1126035163149394098) (lf 92368640737296)) (node (node (lf 3959660571) (lf 918834387998048310) (lf 3959660571) (lf 3959660571)) (lf 44535523156041) (lf 3178789) (lf 109961363914776)) (node (node (lf 7046766629) (lf 1343524) (lf 7046766629) (lf 7046766629)) (lf 761931) (lf 3391869) (lf 102263037575196))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113256140750876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 130852890460196) (lf 128104447402149) (lf 128104447402149)) (lf 1007643) (lf 3539325)) (node (node (lf 7379454313395251101828) (lf 954849989938020382) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 134702322573461) (lf 15638257863) (lf 1597536)) (node (node (lf 14026940553) (lf 102266795671606) (lf 14026940553) (lf 14026940553)) (lf 57729259970569) (lf 13724936101522781798452) (lf 100065222246416)) (node (node (lf 12550627467) (lf 918836586081779770) (lf 12550627467) (lf 12550627467)) (lf 62127843434569) (lf 3162407) (lf 10201464856))) (node (node (node (lf 1409392645) (lf 94568603549726) (lf 1409392645) (lf 1409392645)) (node (lf 837764100167843978) (lf 129757942218856) (lf 837764100167843978) (lf 837764100167843978)) (lf 6241755165) (lf 13087473688)) (node (node (lf 7453250302387237781643) (lf 11275075624) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3691421737) (lf 15638012073) (lf 107214866989114)) (node (node (lf 46731190509573) (lf 12483280954) (lf 46731190509573) (lf 46731190509573)) (lf 5302231115) (lf 2023607) (lf 837748701971038224)) (node (node (lf 319523) (lf 109958679756872) (lf 319523) (lf 319523)) (lf 114912858316945) (lf 3342661) (lf 837753102030815256))) (node (node (node (lf 1105927) (lf 10604118046) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 129757942218856) (lf 15906218125) (lf 15906218125)) (lf 1876131) (lf 819744752982736926)) (node (node (lf 918828891648401540) (lf 102266124582956) (lf 918828891648401540) (lf 918828891648401540)) (lf 8523309111) (lf 68727060930605) (lf 10939777148)) (node (node (lf 2080579607) (lf 14228095060) (lf 2080579607) (lf 2080579607)) (lf 130306155323589) (lf 138004951548090) (lf 79173159616528)) (node (node (lf 125906229502117) (lf 8456732768) (lf 125906229502117) (lf 125906229502117)) (lf 729159) (lf 3375457) (lf 810734797835190300))) (node (node (node (lf 40134926082057) (lf 7600896314765679738910) (lf 40134926082057) (lf 40134926082057)) (lf 6863008549520194945170) (lf 6778560549) (lf 107213927465004)) (node (node (lf 927828394321764486) (lf 900814491930394668) (lf 927828394321764486) (lf 927828394321764486)) (lf 125908377247941) (lf 62129856946281) (lf 86871082516496)) (node (node (lf 1253401) (lf 98964368785460) (lf 1253401) (lf 1253401)) (lf 12322920481182758551622) (lf 3408153) (lf 711652312464211992)) (node (node (lf 1035920284480454790) (lf 127552744914956) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5973385289) (lf 3457393) (lf 786460)))) (node (node (node (node (lf 1597573) (lf 8456503324) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 1392682) (lf 11342749833) (lf 11342749833)) (lf 1810587) (lf 3506559)) (node (node (lf 1006739467) (lf 86869740879902) (lf 1006739467) (lf 1006739467)) (lf 134152566751380) (lf 16577781927) (lf 1597564)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (lf 99135754527527676485877768) (lf 16443662517) (lf 116557896908816)) (node (node (lf 1279072873654468620) (lf 102262903668794) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 62127843434513) (lf 3162411) (lf 7527082313574408159256))) (node (node (node (lf 4630814725) (lf 7379472335485979164702) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 114360215797796) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401323098192) (lf 1335324)) (node (node (lf 24740957921293) (lf 810740299420041256) (lf 24740957921293) (lf 24740957921293)) (lf 171527438237736) (lf 7449960491) (lf 112163273179212)) (node (node (lf 117110136283283) (lf 13422788680) (lf 117110136283283) (lf 117110136283283)) (lf 13758980235) (lf 2023657) (lf 7527172381168909221904)) (node (node (lf 1368227) (lf 927853680941187148) (lf 1368227) (lf 1368227)) (lf 114912791167120) (lf 3391821) (lf 900803496814116888))) (node (node (node (lf 9597689991) (lf 6862999530218191224862) (lf 9597689991) (lf 9597689991)) (lf 1417361) (lf 1990891) (lf 900827138461597726)) (node (node (lf 43432789811215) (lf 116559775957036) (lf 43432789811215) (lf 43432789811215)) (lf 614467) (lf 1067481769849749676) (lf 83572547584016)) (node (node (lf 2080563207) (lf 1032288) (lf 2080563207) (lf 2080563207)) (lf 130306155323533) (lf 1711436586065690716) (lf 10200776728)) (node (node (lf 8412526037914533249156) (lf 127552476479496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 581655) (lf 3490145) (lf 918826688060915740))) (node (node (node (lf 110510650499207) (lf 837756400565698590) (lf 110510650499207) (lf 110510650499207)) (lf 1482805) (lf 15638241445) (lf 13087719478)) (node (node (lf 44531361898509) (lf 94565516967980) (lf 44531361898509) (lf 44531361898509)) (lf 8412670172895966150788) (lf 1657386792662171728) (lf 7379409277394614468624)) (node (node (lf 84122707067016) (lf 7527109351664846848054) (lf 84122707067016) (lf 84122707067016)) (lf 131405666967695) (lf 3440925) (lf 6715389545532692463640)) (node (node (lf 2751782949) (lf 1163278) (lf 2751782949) (lf 2751782949)) (lf 5973286937) (lf 3195253) (lf 819754091852234780)))) (node (node (node (node (lf 1204363) (lf 92369580261406) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 1704016) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 137453719077018) (lf 878301992559493136)) (node (node (lf 9597722763) (lf 94569274638376) (lf 9597722763) (lf 9597722763)) (lf 3691405351) (lf 62129453998121) (lf 918841538581725238)) (node (node (lf 15944596496403) (lf 12214845494) (lf 15944596496403) (lf 15944596496403)) (lf 128107132035269) (lf 16443416757) (lf 9664708624)) (node (node (lf 2080563215) (lf 102263038115898) (lf 2080563215) (lf 2080563215)) (lf 62128917192781) (lf 3211577) (lf 7527091320773662916632))) (node (node (node (lf 13221568645) (lf 98966650126366) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 127554489745446) (lf 11611234469) (lf 11611234469)) (lf 193520556769360) (lf 109964249595932)) (node (node (lf 81000834017446539126980612) (lf 819747497601056808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11585104749883086422042) (lf 15906726059) (lf 116559172304980)) (node (node (lf 117110136283269) (lf 13691125836) (lf 117110136283269) (lf 117110136283269)) (lf 59928551661581) (lf 2056315) (lf 7600977371862391160848)) (node (node (lf 88253503491431971867082756) (lf 113257214640206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12544200349672429617172) (lf 3457359) (lf 918817895323631640))) (node (node (node (lf 10134610055) (lf 810734802667208734) (lf 10134610055) (lf 10134610055)) (lf 92487031319406406334308386) (lf 8929278100447367282850) (lf 107212987826206)) (node (node (lf 113809185431687) (lf 11543756844) (lf 113809185431687) (lf 113809185431687)) (lf 1613893) (lf 69826572574827) (lf 7600743184681767469072)) (node (node (lf 10268893319) (lf 6863008549512073887796) (lf 10268893319) (lf 10268893319)) (lf 8117504253868195217548) (lf 3252619) (lf 6346391613663047041048)) (node (node (lf 10847144912192706764834) (lf 114358336749576) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 2023641) (lf 3309923) (lf 11543085084))) (node (node (node (lf 92919001325701) (lf 900806795349000222) (lf 92919001325701) (lf 92919001325701)) (lf 29140480991253) (lf 16443547845) (lf 13423370312)) (node (node (lf 1225023080250851336) (lf 109963242962996) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 15503794375) (lf 16443662515) (lf 711647913478176784)) (node (node (lf 118757524668552) (lf 900819989488533558) (lf 118757524668552) (lf 118757524668552)) (lf 1071971074416623758) (lf 3359007) (lf 98966247473176)) (node (node (lf 7046766631) (lf 90169885884436) (lf 7046766631) (lf 7046766631)) (lf 1777865) (lf 3187075) (lf 918834384642424860)))) (node (node (node (node (lf 7158066364012550996100) (lf 756691605259616286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 1998964) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 6510321693) (lf 107212048171024)) (node (node (lf 10403045515) (lf 109962437656616) (lf 10403045515) (lf 10403045515)) (lf 135252212596902) (lf 13282160193960214593576) (lf 107214598553654)) (node (node (lf 29139004497941) (lf 116560715481146) (lf 29139004497941) (lf 29139004497941)) (lf 8560226109437932765320) (lf 8523800679) (lf 7527091316375616405520)) (node (node (lf 10671571086) (lf 918844283602698312) (lf 10671571086) (lf 10671571086)) (lf 53331750363153) (lf 3547567) (lf 7379535382582227583000))) (node (node (node (lf 11074183301) (lf 112160789856286) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 129754318340146) (lf 130303739125925) (lf 130303739125925)) (lf 1892581) (lf 13087244316)) (node (node (lf 774698310208405636) (lf 92367299018792) (lf 774698310208405636) (lf 774698310208405636)) (lf 137451504287914) (lf 1941613) (lf 10939760736)) (node (node (lf 954862087049461892) (lf 13825441870) (lf 954862087049461892) (lf 954862087049461892)) (lf 100344827939109294114947084) (lf 8389615675) (lf 927820695592353808)) (node (node (lf 95119098552453) (lf 116556689178708) (lf 95119098552453) (lf 95119098552453)) (lf 990910679573102740) (lf 3424599) (lf 83571340345368))) (node (node (node (lf 1122313) (lf 819742000042917918) (lf 1122313) (lf 1122313)) (lf 102816485367955) (lf 7315693637) (lf 107213659029544)) (node (node (lf 711647915559436422) (lf 819749698637578284) (lf 711647915559436422) (lf 711647915559436422)) (lf 97926681115943859833552900) (lf 16040935654) (lf 810727101253779472)) (node (node (lf 10671546503) (lf 837768494254080052) (lf 10671546503) (lf 10671546503)) (lf 8707854109071898083468) (lf 3293449) (lf 7379409281792660979736)) (node (node (lf 127005875314855) (lf 90169349013516) (lf 127005875314855) (lf 127005875314855)) (lf 2023575) (lf 3309929) (lf 12482723868))) (node (node (node (lf 110512261177481) (lf 918821193858514974) (lf 110512261177481) (lf 110512261177481)) (lf 7852171301) (lf 7047274535) (lf 14227767331)) (node (node (lf 114908697059465) (lf 12080382004) (lf 114908697059465) (lf 114908697059465)) (lf 8486430125394151096454) (lf 2007157) (lf 6715371526736136437776)) (node (node (lf 10671579283) (lf 954863185017077814) (lf 10671579283) (lf 10671579283)) (lf 53331750412365) (lf 3195173) (lf 112160387203096)) (node (node (lf 57727112224777) (lf 107763145932836) (lf 57727112224777) (lf 57727112224777)) (lf 1007709) (lf 3416479) (lf 954873077803057180))))) (node (node (node (node (node (lf 1106053) (lf 116556688949276) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 1359910) (lf 11342766217) (lf 11342766217)) (lf 1558312547454107674) (lf 3359103)) (node (node (lf 7379454317793297612932) (lf 954849990743326750) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 134702322458773) (lf 15638257831) (lf 1597552)) (node (node (lf 936828446616682632) (lf 109963377180726) (lf 936828446616682632) (lf 936828446616682632)) (lf 57729796874249) (lf 13724904574675183108148) (lf 102264245534736)) (node (node (lf 1279038238836817932) (lf 918836587021303866) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 44535523123217) (lf 3211559) (lf 10201563160))) (node (node (node (lf 2483134469) (lf 6641602572536254922782) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578930204834) (lf 91270471270436) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8389369885) (lf 107212585173016)) (node (node (lf 1155085) (lf 11275206696) (lf 1155085) (lf 1155085)) (lf 3691421721) (lf 1049465172316979368) (lf 109962102440008)) (node (node (lf 46732801187861) (lf 112163608428616) (lf 46732801187861) (lf 46732801187861)) (lf 99740291179273090748661770) (lf 16577880247) (lf 837748703044780048)) (node (node (lf 352291) (lf 109959619412040) (lf 352291) (lf 352291)) (lf 114912858284177) (lf 3424585) (lf 7600959361861928157208))) (node (node (node (lf 1006706695) (lf 10604216350) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 130857453863016) (lf 130303739076749) (lf 130303739076749)) (lf 1925351) (lf 878301993499017246)) (node (node (lf 1171471) (lf 109962706092076) (lf 1171471) (lf 1171471)) (lf 8523309087) (lf 62129722466349) (lf 13087260796)) (node (node (lf 1677910023) (lf 14228111444) (lf 1677910023) (lf 1677910023)) (lf 114912724033677) (lf 14020088513050675347548) (lf 79173293834256)) (node (node (lf 6641602578041397330052) (lf 8456732784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 974937) (lf 3408225) (lf 86868935032860))) (node (node (node (lf 79791760605864921497911300) (lf 837756398552432670) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8929043885775664726162) (lf 15906709733) (lf 12080021539)) (node (node (lf 927828394254614662) (lf 918828888426643500) (lf 927828394254614662) (lf 927828394254614662)) (lf 117111747289221) (lf 62129856946257) (lf 6641539514444890226704)) (node (node (lf 1677893641) (lf 98964503134260) (lf 1677893641) (lf 1677893641)) (lf 12322785372643846045710) (lf 3424537) (lf 92369177608216)) (node (node (lf 8486322021408760414342) (lf 129751768203276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5973385241) (lf 3482023) (lf 917532)))) (node (node (node (node (lf 1138823) (lf 8322416668) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 1458226) (lf 15637749925) (lf 15637749925)) (lf 2056395) (lf 3539327)) (node (node (lf 2885787659) (lf 86869741010974) (lf 2885787659) (lf 2885787659)) (lf 134152566636692) (lf 15503777959) (lf 1597566)) (node (node (lf 12013756563) (lf 12214599734) (lf 12013756563) (lf 12013756563)) (lf 99135754527527676485861384) (lf 134706483601589) (lf 9664462864)) (node (node (lf 10478164980977407000588) (lf 102263037886522) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 53331750395977) (lf 3195179) (lf 810731504266543128))) (node (node (node (lf 9463472261) (lf 7527046288075924013086) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 127554355527716) (lf 59926403964965) (lf 59926403964965)) (lf 1585320401323098192) (lf 1597468)) (node (node (lf 42333143965709) (lf 7379517376979811090472) (lf 42333143965709) (lf 42333143965709)) (lf 171527438139416) (lf 16040960235) (lf 112161125810252)) (node (node (lf 99516071190661) (lf 13422805064) (lf 99516071190661) (lf 99516071190661)) (lf 13893197963) (lf 2007273) (lf 7600959357463881646096)) (node (node (lf 1400995) (lf 112157703012428) (lf 1400995) (lf 1400995)) (lf 114912656949392) (lf 3457357) (lf 7600977376260437671960))) (node (node (node (lf 10134560903) (lf 7379508364282998194206) (lf 10134560903) (lf 10134560903)) (lf 1384593) (lf 1925315) (lf 954870333990141982)) (node (node (lf 87420906365067) (lf 11543511084) (lf 87420906365067) (lf 87420906365067)) (lf 1614019) (lf 130307833036972) (lf 6715299469142098378768)) (node (node (lf 3691241495) (lf 1015920) (lf 3691241495) (lf 3691241495)) (lf 130306960629957) (lf 1711436585663037532) (lf 900803493189877784)) (node (node (lf 8412526040113556504708) (lf 129751499767816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 974871) (lf 3514795) (lf 92365419511836))) (node (node (node (lf 92919001325703) (lf 7822320294045380313118) (lf 92919001325703) (lf 92919001325703)) (lf 3557187621) (lf 16443613413) (lf 12482723875)) (node (node (lf 44531361882121) (lf 94566456623148) (lf 44531361882121) (lf 44531361882121)) (lf 1630279) (lf 1657386792662138960) (lf 7526983229984559317008)) (node (node (lf 118757524684948) (lf 7600896327959819272246) (lf 118757524684948) (lf 118757524684948)) (lf 1071971074416656582) (lf 3473693) (lf 6862963498122637312024)) (node (node (lf 22542605918217) (lf 1212436) (lf 22542605918217) (lf 22542605918217)) (lf 14564368585) (lf 3277173) (lf 98962489376796)))) (node (node (node (node (lf 1597579) (lf 7379454321087469649950) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1900648) (lf 1400875) (lf 1400875)) (lf 6510321749) (lf 837759150552727568)) (node (node (lf 10403029131) (lf 98967321215016) (lf 10403029131) (lf 10403029131)) (lf 450599) (lf 13282160193960349040712) (lf 954863187500105782)) (node (node (lf 29139004465171) (lf 109963645616186) (lf 29139004465171) (lf 29139004465171)) (lf 128107668906181) (lf 134705544077493) (lf 6862999522521609830416)) (node (node (lf 1288046537603203086) (lf 7600977402648716738632) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 53331750395921) (lf 3277113) (lf 7600878297068635340824))) (node (node (node (lf 10000375941) (lf 100066161770526) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 8707800042780114944038) (lf 11611234445) (lf 11611234445)) (lf 843877) (lf 13087014940)) (node (node (lf 112709673787531) (lf 819747499480105000) (lf 112709673787531) (lf 112709673787531)) (lf 102816351084699) (lf 16040943787) (lf 116561319788628)) (node (node (lf 810731505810817156) (lf 13691240524) (lf 810731505810817156) (lf 810731505810817156)) (lf 100344827939109294114947140) (lf 8523849851) (lf 918813495263854608)) (node (node (lf 88255274378863047984037892) (lf 113258154295374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12544308438262711230484) (lf 3391829) (lf 927825093638864920))) (node (node (node (lf 11208351879) (lf 810734802801426462) (lf 11208351879) (lf 11208351879)) (lf 102816619602099) (lf 7315726437) (lf 107212987924510)) (node (node (lf 113810124972175) (lf 6862999537914772619308) (lf 113810124972175) (lf 113810124972175)) (lf 46734412161093) (lf 69826572574823) (lf 684626315713904656)) (node (node (lf 12282175639) (lf 7600878312461798129716) (lf 12282175639) (lf 12282175639)) (lf 8707800064226900869260) (lf 3285391) (lf 86871619387416)) (node (node (lf 10847144904496058220550) (lf 127552476479496) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1777815) (lf 3359079) (lf 94566456066076))) (node (node (node (lf 110511187370117) (lf 918821191845249054) (lf 110511187370117) (lf 110511187370117)) (lf 64324987412517) (lf 16443547813) (lf 13691543628)) (node (node (lf 1225023080250834952) (lf 112162266251316) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 13490512007) (lf 16577880243) (lf 711647914283483152)) (node (node (lf 1269787) (lf 7600977392753112088630) (lf 1269787) (lf 1269787)) (lf 1071970524325265550) (lf 3473695) (lf 100065759117336)) (node (node (lf 57727112241161) (lf 134150351650836) (lf 57727112241161) (lf 57727112241161)) (lf 14564270233) (lf 3219847) (lf 100064014286876)))) (node (node (node (node (lf 872488965) (lf 756691606333358110) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 130855037943876) (lf 102815948431499) (lf 102815948431499)) (lf 8389369941) (lf 89619862372368)) (node (node (lf 11476787339) (lf 112161460944936) (lf 11476787339) (lf 11476787339)) (lf 135252212596886) (lf 15638257865) (lf 102263037575203)) (node (node (lf 46731190542357) (lf 12483035194) (lf 46731190542357) (lf 46731190542357)) (lf 8560262138234951729288) (lf 8523800631) (lf 819734303461523472)) (node (node (lf 10671538318) (lf 927851480844189768) (lf 10671538318) (lf 10671538318)) (lf 62127843385361) (lf 3195205) (lf 7527109335172172431384))) (node (node (node (lf 13221666949) (lf 113260301500446) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 127557308317776) (lf 130303739125901) (lf 130303739125901)) (lf 1925349) (lf 13087260700)) (node (node (lf 7527046280383705464964) (lf 92367433465896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 137451504287898) (lf 68727060930667) (lf 13087244384)) (node (node (lf 954862087250813060) (lf 13825458254) (lf 954862087250813060) (lf 954862087250813060)) (lf 100344827939109294114897932) (lf 8523833403) (lf 79172354179088)) (node (node (lf 99517145063557) (lf 116556689277012) (lf 99517145063557) (lf 99517145063557)) (lf 1098999269854716052) (lf 3359067) (lf 83571340443672))) (node (node (node (lf 22541666230281) (lf 819742001921966110) (lf 22541666230281) (lf 22541666230281)) (lf 133603213615283) (lf 7315693605) (lf 11544059948)) (node (node (lf 7600770206283894702214) (lf 7379535393577343860780) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 117111747322053) (lf 131407344877774) (lf 927820693310242832)) (node (node (lf 12282224791) (lf 837768495193604148) (lf 12282224791) (lf 12282224791)) (lf 1695823) (lf 3178765) (lf 7526983234382605828120)) (node (node (lf 127005875298439) (lf 93467883945996) (lf 127005875298439) (lf 127005875298439)) (lf 135254427353238) (lf 3342697) (lf 13422362652))) (node (node (node (lf 110512261243017) (lf 7822347315643144585246) (lf 110512261243017) (lf 110512261243017)) (lf 7852171285) (lf 7449927719) (lf 14228414548)) (node (node (lf 14026940559) (lf 12080513076) (lf 14026940559) (lf 14026940559)) (lf 1646665) (lf 68727329415221) (lf 94567664025616)) (node (node (lf 10671579275) (lf 100063880413238) (lf 10671579275) (lf 10671579275)) (lf 62127843434573) (lf 3260709) (lf 113259898847256)) (node (node (lf 7046766601) (lf 114360215797796) (lf 7046766601) (lf 7046766601)) (lf 761883) (lf 3441021) (lf 112157702848540))))))
set_option maxRecDepth 524288 in
private def p17025 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf022f8c03d0781179e0ad801c8bc30fc429783190775177e1f98b228baf108458845d582be2b722e7c421158116de20b85b68b87109c57141b788ca06da2e0c427154516fe0d78a928b7b117454245af83ee29b212ac1af0e61074e0d281d2835306a412a41d7834a075a0eac1a503a908760d3821c8433069c10c421b834e086a16cc2cb05b10b7616582dc8373068c0dc41b5834606d22b8c5cf0ae1154e2f885528b3f17dc2cf457d8bee15f22d6c5e70b5d0f462f983d08b5317f42d4459b8bfa16b2240c6090901101e30484068b3318242cc455b8b36156a2d5c59b0bbd16962cd85a48abb170c2ae45978bc2165a193c5f5064d12062eb84808877175421d44078b7e101a2d4c5c1080d0f462de83d0864f16a4193455b8b560c9a002c55b0009154e2a9800483b306940ec4b3387d610ba564c3ef08522b22598c15303352b160d88ac4950f06bc5434a71835a29c22aac1b10aa91cd6141873494d306bc53441cf8356073a0e6c1ab03990bae16782ea839306ac0e441cb8356072a0e3c1ab038d079e0d681e683d306b40f44225835e08920f2c1ad03c9078e0d681e283c306b40f042e9859e0ba217ec2d105f9089e0d78226845306bc1144269836209a2135c1b104d5099e0d8826684cb06c41324a4f8362293a597c15702e92a460d68a908aeb08d42ba4b2d832e100c1b34b2b87520c6a594c2f307bd2c9e27e8532964b01742998491061d2c8e0b7817302562bba590c15f053d034e28180d2963f109c17b45b98a062c7a2d8c6030b9e16c2069c4270a96049c2dc40cf819e034c00e4b1f884e2c4258ec13315ed2c6e1c18b129633044c1df45a78be6169a2cec5d105ee15ce2ce85728adb10841f2856c962f02e400e4b15815e0632589c2f106192c46093856c961f049c0c54559800a170c2ac4393835e0e4a586c11303152c2e08983b68ac716742b145b38c1216ca584c02f01791cbe0d7872e960f10141fe818a8bcb179c2f24b058a4a0a8a581c153033205cc0b780cf02522bba580c11f03152bfe09a812d00392bf60af81a18302068257dc17b15c50a76194841485370a6c1ee829c95f315c42e7860295ef055c57ac3f302dd2bce205840d057d2bc603d8a6095df01cc035801c95db05cc0b7803115b916ee30485bb07a116d62f385b495d7130c057833c95d304cc1df442d87d20e6c2164ae7890e129a572c09b00392b8e08e818a95c30f340b44adf80c205a256ecadd009a067a56ecab9153e05f400e4adb87d20e742174ad987ba295a56bc41d155d15e62ce857895ab287413e89fa95a717242b3c5f30acd2b46291852108a92b3e01b8137002a030a566c467094d2b2e21483be95930b7c1dd4ac788ce132a2e6c5cf0b992b16086826485ef05ec0c5408b85ee0f7a044c089000e022a561c50d0a261152560c11f0ad92afe12b82ba957b14f42a54abb87f205ba55cc15f03352a9e1fc8aa6956f05fc06781988c0f18243034ab58a4a057c559c257053d2ac60af8a56955f0fac21845ff89c6152a2fdc5fd0bf516e62ff85b9076d2ab62e38a549557138c52a4aa987f22aa22dcc5f30b7116de1f1849d876e127452a45658b6e17f42b2456d876e16e42f9856d03152aa60a9816e89c7138c2fd4aa782ae05ba552ca5b031515ae2fe856a954714dc2a54aa182a6295a54fc17f033506de01681b6953b10a416f83bc953712dc26e448f8a46123a54cc44d08a2043c1344a89806e030a062c29708fe2a22050c0a108290306060800901892a5e1fa83de952b0fe40b84a93896a089a547c1b1151d2a46243820914e12a3e08682850aa92a362928a8b87ea12942994a89834607b40ea4a87813e08a2542c2cb066a0b722d1c5c30b452a0e2c2857a8683030c1a0835308292a0617b801c85b70b2c1d982da94ff0fbc1ef4a7d807e0ee409e448f891e0f7a176c03f05d929ee25784ca94f306140c1801c94ef043409b4a7588e6132a2f6c5ed0bee176a2c9c5f50b2529ce02d83de8bdf16842abc5e10bdd141e2d085570bde141a538c05703c916162fa858494df06ac0208479039912ce25884b308291cf625784dc83bf115400e81df08aa0074294816105451cd60d5847709ea073c00582668b1f161c2fb858e8aeb08040d58731039610f421f85748e63001c00481e5088e08a2397c4b504511cb62c6855e8ba70b3c020847905d116362fa858c8aeb0794007822886bb0f5c151435786ba10241ab455589ea09a2268c1ab008211e40e544cf8aaa174c21d4393896e08a21c3c4cf087e1342072c6090ae9038e071800f01c90e061c083870e5a0e441bd873c87030e04396873106fe1cba1c0c39313360e044d0439387320e344cb4387873e0e4c1c389ac8e5b1cd439c83850e5929b6024847d03ad29ae04c823701790c5e18b831107bd29a625c822894cf150c2a0845494cb29640d0832182fe007218ec32107a60c72176c2cf077211d41764a6387ee05c2530c3f702e512762e3849b8bfa16da21bc49d086e126a52fc41d031229762178a5b8ad6138e2fe85c689c30bcc19483a306e10af6271844709c105d61fc817282db05d41eb816c85770af420982ba94b305640be81a094af06040cd44e789d2139c5224a5587c6105c2184a5388320e5c19c4a5187420fac21a409b812e026c20a4a4f821a099a526c1a3036d) (q (ReplayFast.packedGroup 6 0x9aa322c6450c8e00720ebc1ad03ad2c562118bc09467109458a4999932e26621bfc38906fd0ee613f8a32864f0b34193416b88ea0ee2027c04f02d516f60198bea883f027c11241b787ce107a0d1c1a3036d00a601485bc97730a1c5dc4b89824e2e221bac37506e60bec5e94c45885a0e6c2e585e509e11a3612b81c1037e1a321b2c38305e20d9261bc397067e30dc2d540d38b7210140694c4382a605cc55b8aee9713105c1f18b88988314fc5b14c3f80f2129a5d7cbaf0c0530d61d48c34987b13741bb4c3b841a072a61cc68709b21a3a61bc5ad0b9530d616782d100f60fdc18d4c33841e30822a7c17b0a9d30c61f883bc985f0fe4168852502ae0f7a616ca8514b62bea346c29b03b6077453c8a67057d173e068832f06e10ee61dc82ea8a9f0f9c2e745498a920ff42a740e7800e0024073468b8d161a3422a4c2b85020afa614c2090a6516be11282270012309211fc099047d06960d285ae810301440404c27888e08a25fec03917f9309621f81ca984702641124c2188da12b601c81ca843712b410d4c1f890e078a541c00f0451074e54181d2842311b41088c1d8066072a254c3250a6e2d8a10ec4a904391f8626c87e09837015c0f04c198f86305e3f582c70fb930560188084982701440f24c1180a2228624381e485271364450404b9506012a0ebc1e5002611520d4c2b3052606a2025c04b03ad11fe44d88ab058e20520ebc47f03ad2e560bc841d031116ae1f18b948b1712642d5858a9777122c53841b5804e06d2519c27b146505ae0b58bba981f12d411c8a86981b009c5264c0b89ea099a4cccc0b13360e0c4d64997872a265a1bfc37f070a26624cbc3890736265a605c37d071e2682604c2ef09a60dda18cc31908d600d41754b1187ea2c42603c3e9070610ba04ec10b013a0072602c3e90869300e0af819e96c70e2426c8c030aa20f1c1e5842f16c60d92601c60b0c1a16d42e68365078a10ba251c4a30a652fd601a846b06320ba2266c4b508e608f42664a318bca172a4e6c9cd141207bc50049e7851e043413549df93ce28c44ef822f13b928c61188bf493cf279c518822d14753006004801502712ffe003801102712ff623981ca97f7158c2e84bf9815e03da5fbc47703911c7605980ad0e392fd61198a2897e7296c0c64bf1954a10c25f7c4b7044d2fb65ce8afa97d708340e34be981362f4405e4be7877604f20c8c4250166063a0c3c18707fe06425f2c36917c70fec2174be182262a725efc419085d2f7601e83c297b700f402083bc89bf112c22784de97af0eec5eb83be97b30efc1dd810d17af00fc09b4bd5881610341604bd3865e007254ec3ef15392f4601b803b0779033e5e480ce8acb0b042b282ba819f033c190cbc9033e06740ae8320979f02540704bcd830206725e5c3d707b60c7a06ac2fb01aa0dc213aca0f13de09d44fd4bc982fa05640cd4bc78a0616da24ec4170939160e2c182d8978b056452b4005815600125e1c4f904cd2cde0ae8b369783130c29e854c977f017418d4bbd899215325ddc10902c52ee601e8bb788ee073a5dacbb5106e0b1c4824bb5858a0b2441c4485890a120c1ef47a987c60f9c1f287a884ef09dc50e4bb386f20dba5d8c2c912192ebe2e6842e975b13d45274bab857e29a415d4ba9801208a2049c093043109de507827713f508fe11f872e974f088422a4ba582f6109c0c64ba3874210ca5bcc41d16f12ab603f815714c104fe2b58aac827704fc005813a97430e5c0578a5e8b4b13f42fd854a800b02bc05482d90b4a0012199c039017902461658607084205ec29f8189080e154401480910666136426a855a973f14dc0694a75896a29d25ceca5b15ad2e6e04c82289733050414f4b978ba2158c07a4b95882e10ba25dc4bb014608a25c9c3d707aa2aca5c8c039039d2d760668b5d06d12e3e06681968b0716942c14b8d82fe03640cc42fd85fa0f7a5c5c04d01c10f361e6819697132de45c3ca5b08612e1604a80bc9707055c0b94b8185e60dba5bfcab70bbd2df62e38b358ad617ec59a4b7b88020cf25bcc17903152dde30185cd08652dd6192840696e70f740b74b7188220d625b7c0d500392db6175847106b12dae03c816c96d301e40b944fb84c613ea2adc55b00092d9e194837696cb0f740b94b638b6a172a5b0c15302e50f361e6836696bf13641b58369079a2d76201819687570bcc1d54339815e0ce25adc4d30aa1159627c8a4e876f15941db4ae1861e0c341d98ae0883f107c0908503076d2d66207835a96af0cf45aac5ad0add2d4e25284a305d1022e02a808a961713f45854b518a6e154219cc4250ad6166c0c4840306712d3e01b80bc969b149c12d84fa969710042a84b498302095c57e82bf0576150c5434b47802a04da5a2c09f07252d0e260854686170f341854b1989fa2c625a0c32d06a911be23784ca967f0cac20a45e782c2179a59ec14502f2065a59dc41d086205e42e280e5032d2ce60858198966f056400e4b35960e152a591c3f5094a2c46398831e8ab30174185443b8ab210ea571c46b05d12b762138abc8acb15940b44ac1808211e40e74a938ad6170a542c41d166529b612b829a8e630f6429943098a660b5424883088c13149429945fd82262b2a2fbc4fd0a8d17d601880350779014e02983de85cb0b941dd45f38226) (ReplayFast.packedGroup 6 0x1b8a116ca0d045a27ea364c6d3016202cc36446d38da602b43a84231943208c45064cef8456030203cc07902e92fce27e8bd88c1f13441e04579883a05ec2bbc0ad17e610ca1b4c5790c1e15dc2da80cd09b20da25eec04117b9142628485aa977b109c5de4b4b96960d920a3c11f0769011e023814702d116c62d8854c98db31dc2028c6c973b2e745bc4ced83021052675c51517d50ce616a833899d3108408f81888827104c0cc4ce795f21702672c3f902f931d663a8aa299c714545744ce185760b040c18c0a952b017454a4cdf81e610ca1b6c36d0579126623b849905762f5414184f514de2dd266ec47709310c4e1ef831302e5320e0d881ad0535298603f8a60825305440948aba95cb095c53682bb0aea0a2a54bc4d1077505be075816880a3055c151817302de014460a405382aa014a523c43d1905120e0a88ae4862f120c242831707e20baa51fc4a70a4a2a5a273ca4709ce28fc2728a40948f290c52384eb1491310e06b8c029673054c0b98c4301f62ce266dc1f903e6289a628c01d14f23142587c421161d303622f823318193366292829e99af055c14f4be3884e2f8a66acaa7165e00c409e4cd3887a121c28c853297bf138c5ef4c6398c6067a59fcb3f08a92ace2928ab28bdf016c0f2450999961712038c15500e2298213fc9ef04fe2872283c46107660b6c2f7850883730ecc28382da8097012c0dc4cd1817a025c0cc4b41801e002404243ab88b606e2021c07b07ee10a416f8a9d0752010c18d812b150202dc5a0431f99a20eac1d742f585ea0c7a142c285149d33461fa83ae8023004400a80e08baf140c2eb4ccf884a109c4d84bfb8ad6171c219458f80f605b210ccb5d01e72fec07941d58432163c0ea4ccd94b62c7a631c3f914bb05cc0b7804d006202722cfc423015e29745d24499850e318a22bc45708fa0c1c27584988b0f11640d282d90b3e161a574c3f315d1143e346825705760a6c144828b03ba076c57f85170a1e088c22a49a187162682665c5b30c0e0da2664ca5509c62b72663c4b509620b0217dc36f06e60bec06e4b759862146217ec48f05f92dbe25c8226879b16cc07283cc96bb10641cb8432879710645ba410b821604da1b5c39d16b90da61b5836907962d2a581c23d16dd175e0bd85d682fb2c0c0be8c42840f05cc028820703c901de0ab8a6100ee1752662c41d08612e5621688c695c70a6c224852715c518ce0ab85250c650f162bb8b950b6a0f141b54cc3883610ca660c5c70bf632fe20d8be485cb14441f882e489f7149c27d4ae187da2b82346c1ab0d190ede1f383b693430e841ce89a09917322c1aa4c478836311c1cf4cbd850613d428c4cbb892a03d418680c716b70bbc1e58b5b06ed301620d8ca08633065c066893e806b0c6401a82eb08ea14ca596c39d18090d9e1c580cd07d22b6c17885c506ce16cc5964cb9871626da65bc3890865311624a8c44996b140c36a40ed81da10ca659c5c5086532c601e81ce95a72b4c0b44caf896a132a656c2d3059e0d6a655c5370a99124e27e8aa28877124c21d4ca980ba2c8a5f5c3f115950e9e1d38bea817f00e405f4ca786b60d5c19483ac994b106c5514b7b83622dea531c07114c5328e19483729943138c2a64be58a7a2f8e262854c85cf0b9c1de4b5f819a2d7a2edc49905b2167c2ed4b8186520e8c5c04b5d80c203d21b3c57701ca16d42e28be306cd0f3606683cc9667065c5ae83ff0b6617145994b958aee03942da85c517c92e1e20e8b8717292b960aa8ae4993f0be41ef4b65807e0c6a1eac3d516c9327608f8b78993708bc506416b807e05aa64cc39b08690446094811080870fdc0988042961b2c341df44ef946213ba64bc125087532560d881af0575324e0898b1e9923171c647c56b16f132360898b78991711c42654b55991231dc5aa83fc9913109c2648c77190f2be42a64c8589fa0f02641c4470995320622884ca98ff29bc1ad4c7d87520b7c1aa4c7b8c0631e62e6842c969b143c5a64111830604425b6cb6d06a931de21280b30319309601c8099047630941144bd1874a173a1acc329074a0d6251ec0ad03191b5626285488beb015c06e404385c617d45e88bdb00851b462618427015e0e640c6856f8ade15cc2d6860514790e7e20d8430870b0e141c6839f0f4d0e1636883850da90cde211854d08020cda63acaf903192d5e0578b57146531ce3ec8c71823e1dd205fc23b017d31be03f8a6298db108c5de4c6b82260a3a540c2d1150115862b080f498d307a417c848b06ed079e24781e698cf112c0f24c3d88960b4422782d318793196151829b0a4e09a2631c03d0399279e4f3828a98c3025406e4c5f821a09a262ec1e103c601642474ae383ca016414f433f8592243a19dc33b07f60cfa18ac31515c5316e08682be98b30f541eb829e895b11dc12084ac93e327c40b389ce98af14f429b899298ab14f429b898e98a709141c34b6f88e6073a05fc099017d03460688b6e98a3087c1604c4f88ee0732626c94d18970b1c48f4c4985e629fa623c4e315790d761ea835c87570c7c1d5831c97d70bcc2e74bd386e60ddc17983ae96f706ac1444a3d8a9a0ff61fe8b7a947728ec1598a3c97830b441ef411184ba05440884b7387aa2dca319c1b1035a0a82318c6330c6200725b4c15716d1191e147828909ea))) (q (q (ReplayFast.packedGroup 6 0x1ed2215c3c1085505fe0ce817f0449110e0af8c648313035c5e6412587f22d82055c421015604940c443c5883a1dea08ac1150aa50a1e1dd828707790f0e140828307850e2e08f849c86d30e341b4400d801a1a1207ecccb1965003600686790d0e1a3c2298443089e112c33d80cd0d1503c62e8856301e1033620c84a8801b183430880cd0019037e28f8626819b19ec07e80cd0026183400b80df089630bc0f489eb052e19b2066c0cd0c8503f607e860d002e004c0a980e10341003631284db0c1a004c07e83c5002e1a6c1f5867b07160664217800d00361a4409c860d0026020c26f83ad0c561a0c318863500c22752318c1490b92159c2e3856b0b8a181c08f8497160e18a4355462b801a006c00b80130d2618c434c8061023e272226fc91107d60e2c0cc842f0b92159c31d84df023e1aca26fc149092e1aa226dc3c507ea2bd41f5867b0716003400d801700260664348842f0272171430384db0c5618ec31e863109be18fa315c11f0cc61acc34c865109bf136428f8b5089b719ec26f8c3913e50f1633d800d00361a4409c83c50c56136c32743c587d60e2c0cc842f0b8a03941e28145171e05e431d84d90c7d18a626c851f0aa1189e26c8b4a8c1b183407ec0fd0ce518363068c2f0cf60664314862f0c4e171c2b5869102f21a0c34a86248c5318a4306800d003618ac61786230d22193c09c84db823e196c33d844f0896136c5db86548c1b183434782c90cd918360cc86290cf6003400d8017002618ac32d86450a3e195c32a84d916a218342e68ad7085a188c61a864c8d230b3c006801b07e210a41dd8b910cbb10a461846298cf62ac4336862f089e114c22584430c521a443454629954218a4154824f0cb91a4628f85371542189456b85c50c0e30e42a8462795ae189a328c11d0ca21a4234eca930b8d0f160a280cd07160f14599469b81c22bf234ac41d1601142608984fd0a1119962b88b1e8cc7044c08f8a9d0d6d15860a98af08a13109c58f85730c0a2af217bc41d05ed03f607e867b0a12066431486c10c7e15845428c2d0b8e1a442b58651163e1b1a328c2cf0226047c5a086ba8ac30e243614509858a1a14163867b0c8619b40af8c030d0e2df4063838909b2142434140fd81fa19442b082c3058a196a2b0c67b01fa1584617869b0c2a0e2c006844f0036005c22580131222198c32281530d3a136c53084d9075a288a328c0170026054c070819e8ac303f41fc867b001a006c00b80130ca2244430a838d0cc619140a98b61033e1a7402e80c709b2332c2b04663858e1a72328c44f08a6112c22181570a4a075c1514637894e14ca1e5c3f916d2244207ec0fd0d0d06661e58637084e1afa07ec199079603f20ccc1990d8103f607e85c5196e19ea0ccc0fd0bf2171433d83f903320f2c2168c41058a0c94328815715ea2bc4163864c8ca31a4c61a8694833318dc35f842717ca093433140fd87f203f436082c50d360b1c57a865081fb066407e83cb88362f020ccc3f9058a0b1c3368af50c8503f633d83f9059e066461a86ab180e171c2fd86c717b62f942a68665097a02ec1ab8cad081a30bc07e869d0586196a0ccc67b0d622f6c31f817b079503f600b801302a62d840cc80fd01c1009629e8427174a2c7c2a68025011e02d4396821c97b714fc29e86c68c4f10cc1c486269783107431e4bb789b227ca5c8c515026d2df61f8852517812d061f8851507812c6e28a850787e6141a39cc73913f52bd6292815f17812b7e1f48b1a94e729c41514a0981e610ba4fcc41d185922762598ac68ef72b5c08e8b7c8ea311dc65e4661846a1b8a32fc03d039515e61d085788bdb17b43b38061113917b602f80630ef517ae0998af48bbb04cc55445d993de16860b389ca82fb05f444a82a90ed510de5d58229089a099a0bec895086e0fe432f866102f910de5508437054a23622c9c15300f111f61c484d90a11075623e81d48b1700240e74313862614ca22bc45716b9155e0578b5d14b6061a283c1330781141666a826119b113ce12b8a6d053e14a410344ad826633aa24bc3ed15bd11e65ed8bb688bb108458042fd94e60bf222bca5b1465082e1058c10850b13d41424439941207ec4fc4437858a23121a3c4490a5209a414f42ff8026006c0b18bc0852b336c4e941d983c6306c0f0844b000e0c82034cbf717ba071a015c2fb01c5008664d89fb005612f41158231142611e426886e3172207ac10782011396285c503847d00920bfc50a830708ae17642ee85850aba076414a8a0f050227bc0b3802100d10bfe081834701810b6e09e813703730fcc1dd41a9805e04045c2402b993627ec01581eb041a083c10089cb142e281c23e8305004611742c381a5098e162a015c4bd193627ec1188039141a08ac0e38c21095a285c0d489ef143a09b411582ff0056117416d85070372168c26284390bba125a0d4c4ad143a08ac01c81cb087a308450b81c704da0a0450781a905ff0bfc1828751139506a6279845d0aae272c2c98437098a14140d485ea886f10dc0fa8c13140d164e27985d90353164c0d4455788ba008c0ff855705b2132426385050bda10da2abc5a10b46155c2ee8505098a10da16dc02b05b51d46080875095cf003c05e4751968202f2104c20915cd08c611889d88e73326c50c46e3806630ea369c7390166) (ReplayFast.packedGroup 6 0x250c3148be3127223345c089290552228c12781bb0e1a125c0898493051d0cd63c0831f921a0a9c47d4305860a2ec442d430585922102176c0ad030d0b7e5228a2f0466279216ec1310d090b6e558844284cf099c13284f919d905f60be88c285a7001c00780c2814b102420680a485a30b44169836f00190b665d481ca85af313442142b1918a23043ea876b0c4a233a157c8d911ae0b1c41342ad9906310c00680ce85270e4416b833a852331cc47d4285805e12a4668427f858a0b244264273844e089421f858a84e311e41dd410f8016043c1a04183802a002c05e40f38066071a062c48718262cba028c43903ea07b45004029939607fc50b4001849600041dc8687179a306c1828a068003092c000805102ca060c0628abf08fe057c0cf80c701e6229c1388029143509c65dd8b048053229410d88a709a622ac2f68293170200a444f421b87422e5c52841b596b60c32079c8a7114a0e840798a50818b08dc11a81af03060004136824b045627ec4ec81b50af6161413983b90d0e086c5e68a07052e0314488827114360db450a427384560004136823713b208d44fd81b50afe165c14882ac843707641dc4077972609ca028c001049a092c10d8c830ece01441fb827308fe037403b427382ae13ca028cc8300a211fc103c0dd0cf101460ab8b9314da0144246820684e30e8445a421b8ece0ee4550868683ab14f40cc41a3826605b20c1c24d02d7092c37d4093804e024c56a8a8f04f5024e2208027941e09bc1398271143a27ec66e89ee8003092c000889680070aec5e182c080031a2c125800117922ac400182350576302c0c140038d160004558824b03022a845e4824d15aa09ec605856515e60afc11c82370ece103c4ec8a7d0f920d6c15386fd015e22c2000c24b0d1605ac0c1802704fe09ec17684fd0456000411c823700062762014c0af0f91000e13d8113000627f40498a028007284c50c81a3066a16043e688190006168c0bc856d0051024e19a889e800305ac125868b0306009c13f827b050a0a4417682b1045628344fd8a1308ca068c2bd858d0436286c2978a170002281c5dd809313d9000600081d484f727ec13d89ee84ff092c13a818384fe2b54086823514de00f45ea82da804f1a2c125802715aa0904121823514de0abc5ea8b590581009e0b5824b09ea009c206844f05b2060c3e442d9804e092c053817709fa22a43e48427031a15cc3028aa311550abe208840d048231fa013c68b0496009c13ac2350931009e3458275058208dc11c833102d6092c1dc87c904c222a44fd89d9143209ec606802708be27bc2c08a7d0b46284c16c82dd07ca034a13ac4fd049614d43e488a913f609ec0c184270a96029c3018571030d060e12588a913f60ee414884fd045614bc452841d0ef6276450b82af004e116c2ca857d149905ae345824b15e60aec11c8235046e09d413b831f07722b8c0c182bf081e0d6c23a816b05be14620c1c411030629f41ad431f8d16092c12682bb046a087c1c082bf082209dc13a8c9507720a6c2fa85ad05360bb418f438184ee09d41768c95081e0ee414d85f50b5a0c7e66c852f0a6205842f381e50062122c17a831f17a60e044ff826f14211106220827f0aaa002c3224441807a317c0e6c44103991a2e125847f0d0e110e5e4815f033e110c1a38a708d0f226444d82c511550ee61dc88988d0b01cc0b6468382aa298a33dc42907e20eea33cc15318c62cc2339c673102919d620d8b15072a2dda339c8990586226a336c3990986157a03ec07d1645198e1f8860881e303c42d546578b8e2d72328c3b30a8d167620e859d14a90dae09d836b0515193e04d8a888c9b109c59a46458506313a321c09f01c118fe07c8bce8c7b10a414e463b87e20f7a2d8c5b1126a0e6c49345b1871e0e5c384431b87ea0c6a2afc403080a16c419e40b58abe02d226ec3a109b918d61ca8bdf16291376213843309ba171a318c3e9188d113e66e844e8c5f0b0c488462b997e2c5401241fd83fa274a2dcc3e30b71189e0048b4688d311ac23483ba8c4b10745f6461182ae2bc22c3c41d15b507f60fe8a3489f7144425144dd884e14d4205856b0bf6062c58c854a889f29bc23b8b748897322c1c341fd83fa289a17ec2fd05450ee645582c910290c1614b889883df11dc299404b83de012a011c305004509f621e843f09b903be1dc89f504fa27da033c01f01de019a1b5c10d02710666602843481bb0374225844f001a0b4c16884dd0b5a03fc1b740dd802e1a1c0cc85ad018e1a14308867509f617442b183a101ea0dac02e81250c49005e00b801301ba16b20ccc6850c221a1c1d0800d059e0b441fa85ad018e18bc0cc858719be174405785630cf203d41d18bbe8b0f10cc34240238046161a2cfc3970b3d000e016800287170f8c1c5414787ce051a16ec46505b9183611e8a748c03107466745ad987a0032172c2411865091e1238bfc859710a417241df9906077a002c2cb0009154e1c68b5e8833106461b44fb87d2326226fc42918f90b7601682dc84330e5c10c4401884a137c2018401190e28ca26fc425015e0cf45ab85ad080a18042a644db82f228f2254c02f1709074e2a084fa800711942c181a28003000c00081d314990b9e21482e6893b06bc0048017013e0c820bfc41f02fd114e3ca879f058a)) (q (ReplayFast.packedGroup 6 0x82e4a581790a6e082c64489ae8bbf082c4a4447987e62b0423c81b8882717bc5c284128b6b16d43dd84c90f6116d626284c70f65150e67384da82ab02dc2ef815102aa0e021f3c15315d9076e52e819e821323f44a583e703b625340b28179084e14dc06985c3007e15cc30285c10a9a13f41f8833f1292130c08489328a532f645eb815b19b1076e46783e7189a0f9c305894d0f06093447e815719b2098c29282a3192a05e44a4870f12961b441b489331276076c2da803e83b7055c1fc852516fa160429481db0a85182e1f3833f1299124e24987428b6b140c6738b0e86d30da426c8b8f0aa60f3c2da860b16a1158627e856087cf0f9c47e437594ce0dd22fec113023e2fac01f43e78bfa0f9c467462b88522f621f3c2ab00010c2e185849681a70f9c06945278a4e098c59045ff8a0617022fec5f30f0617d6421830599060c122f9c5f3121e2534162891e8be71e0c2f8caa11085152e49286251205035e2a5897e801b003406b85ac89eb02b427a45ef818210a45f445139596174a251c53717c5077626c81dc86eb2e9c16042d185a20dd2210c5130945051e21081468b030fcc2c043178892334a0ecc43d062d06b60d681d889b7109c26d45418a822d322eac01d01b229922d1c13505cd14a62948c9e8b2f05040b4454394f2150a2cac57b10f1163627e85fc8adf0fe428a8133095a2c6c0b68b730add162e30185cd0b0b2b5c3ab458182620b9a2bfc8530c4a1d822bec3e90eb915ee1f8810988522fac5eb8bd902123362008c01114b1152e162898c880b2d742ab84570af6171c089840505aa17ec642854a8af702bc5ae84570b8e100c2cd8a528aef1efc31289688adf2fd42994543859610a45338b3e853b0a742a18a6715a2327a171c2e3078115b6057866d0da115862b58555881a05dc58642fd8a4a0fc454682fc88c72b042f842e185aa17ca025c2e10781007e50d89cb143a281c4fd89ed13b2007c231804a8a132a742848ac88a8f044c29ac4fd17d5076e0ed845a8a632b2425344b38966132a22fc45f0515075e12b8abf05363164110848f03ad1416164877689eb02cc39b44f384662762254c32306e51266593838a89271c7c1628724891b0b24482448b8a4a335a0b8c52502ae05c223ac45b054101ae0aa806b02e5117e585828888b70f7c24785ee889f181c5a844438e3e0b24379443981f62f321d9c9ef14260ecc50e439787620e5a212c5ff073d102612983f6880304141ab43f782f618ac29e82b48733049c5e3438387061eaa1cbc127052106665c680db003900fe3f18199007e2a8442083971762251a1cbc03f07ca066219ec4c711a50c7e06e80ce825f04bc3424305985e19e20ccc943123a0c1419e8199007e24c43868399015e2aa4092811300620c7c35b86b5137217541fb431f82f61094261856f031d0c1618f803f067a0e5c182431f807e0cf40cc8931084a158418f89be872f310c641800d0cf10cf6204891c863f26ec4d18c7b16290c16162890c807f00fc3f14219815e086201fc781060a00fc18f433b89860e6420043058f0225140cc893112822b5c2e38441007e2334126870d121a0aa44518397015e2b5c2e385fb0b360fac21281bb128e14dc4a184c3067a151c20184fd18d62e8201fc43915621e0401f8305128d00fe4a0833b128200fc21c44418bf615ac63644398fc624743c089410332251449883eb02f6167c29e870d0c6a322412688ea881f0b24488420b884e2f8c57c8a3c83330cc44a080250fc505c61fc853302e2082c151411b883a2e8a01ac39b03310096498811b004a0fe401a870d07ee18cc2048aa9024a2bd401885d48813102442043f7883a110c1fb8aa90226103c4de89bf07422fec58f440f858a1a5c34c867887ef2224162885a806b0fe401a8aa9024a00c41fb863308810fde01a812500d62aa40188153156e064c1fc83f6806b103c1fc841d089e14943088b69165e2a9c01a805d022610e416389bd137e268c58f8a5b0859113e4208443858e0b0c4be444195ea033a21cc17b083a221c442886f10360fa421684950736171c2e4856b0bf6169c0c7854d1626029c25e887f074a0d5a1fbc3f7006204f400c801b16710fde0948439058a0fda21cc6bb0d720072204c2c7128d085e03d8c3e822b070c2f3404582f628f2012c40902361e044a189470a7e0b1c420815f15ae171c2fd856b0b8a166431288fb0d0219f406e867f02f6107466c894504a62c7c5d2854d17ca0ad405384bd119a085c012808f043a092c12485911146070c08a805f008a086c0638a64881f14fc29e89be8813046c48682c5128d046e08d891c87ef1a6434b8ce510b507be23681ee866b017419a42f5874215da08dc11b05ea0f960ab8ab30a090cd624a8ade85eb251c55083048237046c3f141dd8712332a08dc91d066a2ac419a8781023600fe641825705360aec5c98ab3128e050412b8ad70b92159c2e385fb07d6250c4a280dd0a6e2f8c4668221043e179c0e1828b05122b0c089803f00620774243816905ea228c032892882370cec3c041158236045219dc8fb10822b5c2e3856b02f2170c4a2433592620cec19a4381816e2c5a19dc90d06761f8a1b6c37707b6068219dc7810676251a1a0ca3d080a2f8a19dcad70b92159c2e385fb0b8a181c20e81490a3e251429b855109a6) (ReplayFast.packedGroup 6 0x19b41f585250cc6180401f81130b02177c102828e82fb2b5c2e385fb07d623143008b150bfa2322030c15f0a4a0a8c55a876b1906107406e86cd0ef2046c2e3856b0bf62c7c55e811309fa0a3c12581c301021d9c1908a91005101160068045049a093c0be4045855a300c621815f049a1494127800701fe0af415181e51142291c273400d801a011431f8061129e1e1456b866d0b8e15ac2208711015a061c2fe893480c311743c383eb15ae17442b18713015a0e8434280f7018e01840d083dd0cda2a2c496466d89fa14541c5803e88bb13141a0866d15ae171c2b585fb0882128c5f1854908ba1cea336c3410d99011620e868b0f0a2b5c2e3856b008a19b44c8404595ae171c2b583eb083a315c220842509fa1c440568045030e17f44c2468b8d161a3c389857912451a3e56b85c70bf613d41a084a30e551a2e366857906821e8a342c41d015a0e84504463f801a11f6115825084630aa4454400d849e08c40068397835a0a5e14b8a0682bb0b143c4400d801a08ac4888681120a295c5e2818915b206041eb815d057a32545e680cf018e03fc23e863f070e1a140598395072d1a164bb897b09b20e24521447d992a24441c085a3007e11f456b838b0b8e13f424d8533028e0b541ab8cc7158d11f63cd847d0f2d1a06488877709ea244a118c22b15620ab46018c4302be05fc003863f0a4a0a8c5388a47046116ee0898aba8603047c0a385bb060205a206ac329074a0d6406a838083b7054c0ed8b30850b054c1428b4f02d919fe2fe89088cfb1d5c331c3e30cc519b602287448ccb0b1c4234663823e1802322c663007e0f8c2f88c4709fa1912331c17b0a2a191465f84f51912180c3af857119262faa322c75507d618d430085fd105d163e322858e8caf1f5c2ff87728b1f106c3fd899310da238c0bc84c50682164c3958987004a1e9409f8b6b0b1e22ec62289828c8b106c35086a50ff6264c47184c506821cac67287a515ae171c2b585fb088215342a4898708bb186c583402582f22abc2e3856b08ba2de40898ceb0049153e27e85150a9e00fa313c5fd0cc918760bd853d07d6322462386011366186e27e85fc8c17044c300cccd073d17fe0bd841b07d613d456b8635188e171c47484fd0ad617f40c545f5858e20a2279c7f711ba13cc43044e395ae138c2514417882e13146508a548be71fe464e88688be32aac65f4425883610922f7c0650736125457045df87e2116a2c9c4c501660e545aa45818a2a198a279ccc50b8e17ec1618cbf12210c261f883090cf50b8618782e102d10b3616684f289f3106c65f8389175d0fbe2208656827f044c0998b79027e00fa1a0c42706810b8e1f782e280970fbc02543418236171c2b585fb068113d66608ad689e714f40bd8406852702bc26182928973239416488da896f13142648878895f05e45cc819680ab01540b1433785aa166c2fd8336890f0b0c4bd433d89860cf2236c4c30bf60cf21cbc4c713d103061a680c086f7058c53f423d896a08f423982d8852326644d289af06f626d2090c291072e04843a6433f932e0cfa116c22d13b1104e102846d0826307a14ac2951395104e24388a100b6104a249c43d087e2a0c0f24463800e2b9a199c22b045108ee04c823b066509061208332852b276407589ec817b08ac05e41c989760af454d8b450529071e0e481c7087e2ea2221c40b16b1108e2068b708827016451f429589120dc20ffc29519b607b44e841fd83fa28bc0ff89d083fb07e40fd89d683e307c40fe41f783c2078c0078c2683e327340f881f713a108ce5208a2d0466278a043c00f0012021a113c22b044d0fb615c84f904d5020601980808543179c1504053810a02241fc8052847312bc11c827d0995091625b8237846e2e6a060c103048a03021c8c43d03c9090e23982430dc502c605887fe86ff1f843f5433f86fe267c1c889aa832306444a6433d884632aa185c30b13820cf44d8430b888623b426188e6841712e42a2416580c20fb42d38567061504de2138c74821704dc0858c5a8043008450c4109943213cc4fd40d791fa035c1058463067e042406b81650456124c1c38acf143227642218412892708ac1658cb113f606cc12788a488c7035c08e89ee8887131426489ae882702cc4d8433f81ae04740b2833f027627ba19fc0d7023a04240b2822b13de189c5a789d9015a13d439f8741059613146588a19195e08b2105c03f01a6252a0c8c4d91275035e47e820b0f06035c18282d681af035c3c1820b129a0cfc2c98190867f0cfc152890e81e703cc0e3803d02d90f9e5fb8463038d0cfe45c82c51169082e06b894d0f062a841fc81910a4a055c5b4845b05450646127833f10ba0a9440e40d78f06253408483e701ae06441058740832305e429b820b0e6e110c5de8aa70c06044c2b8819081af1e0c4a68413111a0fe406b441387ce180408484f50f06253429b85f3060a2a9c379887702262ef43018571032219b444543e78826252a06bc6bd0d7e2a841f380d68827104c38744438326110a209c41302f2253429b85df0211104e3c183f90826186c30e86f315420f9c24944138f06253408485f511fa02b42138413007e049c2ff86030ae2063c0bb8b311085104e056822b0b0210a423c85f10826219c162885c88270fe40a9841315522774562826f13c1)))) (q (q (q (ReplayFast.packedGroup 6 0xfc1f18a550b6e08642e385d109fa126c2b189e7076a03d40d5824304820b541bc83a10cf20d5c356408f99ba29bc01e8be68103001400c8aa1011e036455080d30cf1014e290808100a5036630f8617058a184a069c6210c2a0b1430c408f800a054c0cf800501f60492040c3f90a1a14841894019860a0012008c05f043500160088953011e0044002801901a6240456b85c70ad6047417688d3054e1714489894f15fa031c0ee893d01b6036400c8ad70b92159c153891302be037464a85a70b8e126c07e800519b214940ac8261054600fc09d801d0716051c27e82d501de02040de88a111522c442f7892c81a7004407e87128023023c00c8ad70b8e15ac07e800502ba05a40be811d054e0f1406982ed0aae13f401f80110d6225ec357815911d105f60b48005120505a60ae808f00322b5c2e3856b01fa00140b4811d054e0f1406982ed0aae13f401f801101ba19dc4648159121105a60b48019000a23fc06e8669068223040ac88f10552092c44b415987e206040af85250546149c2ef848f02b105a600c8005007e2b5c2e3849b028e0b541c584fd023e17242b385c507d62ac447881490552147c1808169112e32a447a415d811e006456b85c70bf615ac07e8005083a057438c811d078a034c583854d09fa00fc008873b09861d1a0aec08f00320574069803f000a03f41e284fd00222b5c2e385fb0e220cf4385415d81fa0014381415989f60dd2047c019000a05640ae811d0c4a0a9c0be899112220f14069815f0aae13f401f808f130905f600c815d054e18940ac800502fa25cc4ca815f078a034c19d84fd007e023c4c3417d82ba0064312892302ba0064069803f078a13f456b85c70bf60cf41538625000a0fc4482891902be18ac66c415d82b20064002817d003200140ae8ad70b8e17ec1f5895f12d2167c3008add0c36258a0aec0050032061c01f8901000a00640ae815f0a4a0a8c2ef80fd0d1e092c15841879202198c479415980322b5c2e385fb01fa00143818625054e1c9c39587290e360f14069833d02be13f401f8721011f33641f8862a80331e1c0c381bb073200fc047878480230fc4214801100322f5a047c11b0b8e17ec19d8789011e03f400285c109fa32543be801187e2060421482cb0d222f5c0ac829d002105ae2ef82a2811f1de40d083f102f606ec22b808f08a610a40d3850902d60fa46238b190c01069e3df82c50f31023e0c3817b0376115c0d083f1000a057c2928cd90546069c129817b08ae0fc4002841d0af2046c04785c70f7e1ed42fd842917e62af20d3c7bb0f6210a42848bd90f5613f4318408f8a7e074431d82ef02f60fc420e811b0b8a171c2cc856b0bf60ad40c6808f0f0e069c20e82cd1956170426084bf043a13f427f85910a66133c248851d09ae12020ddc0fd0d9906860c3803f07c606843d28b9f0f4506860c38127824e16720cec5990ad617ec1fb418983120e241c141898f6e0e6c3d3400d83120e5400641898f620e243d74187800a1dd20bec9210c4a23fa0aec8f1058a23ca087cad70b8e15ac31285c3132103f600280fd15ae17140878181156206240ce80c702ba0a9c47f80c71206077447c415d95ae1714488815d055624540ee824f116505764ac81dd12ad043e07e800502ba001408782a702fa259c162895c82fb2b5c1f582a70b8e17ec47982c512d2198c3008b1515ba00fc089853512c5043e56b85c70ad6001420e88f115f6241207ec24d083a043c0c08189033a031c3c287890efe13641c480fc821f043c01f83f1000a05740be824f18ba281c5e482650532283a087c005076204ec08789ee800710dc001417d8eda1a043c8416b8f5a1e4c162879c82bb093c16d414387d2182a090c4d10785043e1d8812081ef0cfc148408184060202062c015021d024e1ff855e8123031460f40618a460c5a023c26d012500361be87b6800b0014006894e808b044c08f828f0a2a00fa006c005001a1e14022891111a20aa412588a6808b057c55a85250546061c4904005801a001446980450f0e244c1258230808b057c55a824d0f0e1494151892312a61c4c125868915ae17242b385c7093615ac2e283eb1152177c02f803f0436051c08f8169008e0f3c0a18090800b01140068061000a03dc0ae88d5122a0aa412588aa82bb2b5c2e485670b8a181c2e3866d07d614dc0ae83a102d6052428f862916a2134c1cb817d02d2125c02e824b118e06845918339119106864658b81118d05f6336841d022617f414781bb0ada23220b5c8c302d6017c125889882d70e8456b85d10ac617242b383eb04362fe40638909034217f42cb415d8dfe1c14154816a81ef19b456b85c70bf60fac0be815d01ee24943008b150bfa24da07bc14915ae17242b380f7058a0aa444d81bb051e0a2c4f3811309ee125c545891682bb2b5c2e385fb07d624143008b150cfd03de38382c50e0901860068045000a018420e876b0d9a1ddc3c483a10236147c29b85c50b8e1744303859b0ac618a42a8877f09a605741b680c7049603da0aec32306522bac3be40f7843203d43be8b810bd901863bc815d0eed00160af8ab50a4a0a8c030866d02fa061c29282a30e0e092c1d0866f15ae17442b185c90ace169c2e3849b07d6177c44d803f00be051c08f838b043603dc23081690bde011c0a18004830f) (ReplayFast.packedGroup 6 0x68400041a7800a1074191832915d620f20d0c06319750666163898082ef0b1c4d4411f82ee248c0bb811f02fb0b1c4a94177823e02940bb817d030f1234492417d858e0b0c48a4177807e006c0bb817d049602460ab852507f2122c1518aa7151e0244304417d87c6107421885c70ad6136c4624177807e0f8c3008113154d047e0028847014a047c0a4c005176a212208fc005007e0f8c55381130c0220e2052c03f07c6006c0528a55023e05243ba841d007e0f8c00d8a550b8e126c03e811f02e714143c4416f879e2cea0a4c03f07c6006c0528a55023e1e241638778823f17242b385c70ad617140728179023e051459e816f19d102960528005106a107401f83e30862171c24d807d029200143ab8001000a0aa441b4149800a211c01f83e3083a006c21885c70ad600140a4811f05da20920a4c0050ec20d043aa40a5807e001441c867d108d006e01f80a502f2006c0a485b90e25052600d80610e05006e052803f1712006c0528061028f240c16488f0803700fc0528061003629542e38c71191d0456447842d10e5029601f8061027e00141cc883480fb095c5368abf0aea117a030c03f00c201f438a80a5083a0f8c52a8115025f0b24382407d80fa018401f812f12a610741f18a55022a0b24489412f807e01f452a806107c610740978115028e00fc1f18a550b8e17ec20e811502920fe40358173049e078414b4173883a00fc1f18a55022a24520a4c2c909460934461412f807e01f452a806107c6107408a812e828f24441648950825f00fc52a85c70ad604bc64e8788825f29542e3856b059232743bb41158b8e126c0a485c501ca095c5c98a6d0a4a0aec257845f1566031c0f781610b5a1a340f28447022a0b6203ec061000a05cc03e884707f204a4002817710920014422806b025e051a0a4c1b10356117a0a3c0050c82037400e8537000a1074127824d102a209425184c50bf23114303883b0c520e9c41f407d807e0f8c20e806102e610c42e485670b8e126c2e280050eae19b40be82a900fa093c411407d8292051c16a83e3000a147c1dc830100fa20ea0bec06102e605de002883682e700fc1f18005083a095c64182bb156601dc21885c7093617ec22f817702e61d8a0bbc52514da2e4c209849882e71d843b2862309461d5408ac21f022904e609c828882d3001441a415d800a1d8c3128854827f001442341278c2221d2068c611125d029600286e480c300fc052806101a2049c0bc813f12be16e44ca413f807e0f8c164803f027e006c38b8b9f0e5104fe4b88b9f12a9049e03080a5007e0f8c002884d10da2e7c43540d180c2029401f80d114aa171c2b58c9d0ef103460028a550b8e126c3ad884d036e21aa030c0a5007e034403082c7024e1c64161801b12b1018606880a5007e001403081270dcd018601f83e3000a018442b85d71125018601f83e3000a006c0308b9f04fe212a030c2c510bd006e1fc806b16d218cc66a8525154e0054005801b021a0a8403081e481a3029401f80d1058e049c2a5878e81b300142bf40d1807e00140938834814b00fc06c80a50e0e04a4097892507c6046452a82c90b8a17242d389210c0e0fe44828b690c661844597813f122e248c44d80dd00ba2bbc068832f0736125429b81b4827f0fe45b48611165e245c44d8335123504660028838814b036401f8005023202943a486f90e8e332452a813f09fa17142e3828d0b3215ac2fd8408814b0fe401f83e3025e01ac09480a514aa171c2b582c302ba2a9c0898b1f12a505760028981049a13ca052c03f07c6001432c88931122196c00e863510fa0cb41c0815d110603441d383a5014a328a0aec3e309f20934419411981b2001416386e5007e0f8c08c853f058e05ec01f8005083a05742e285c70b92181c20385fb0b4e0c8c422812f025214fc16383e3000a05a41fc8b69165e18cc6178159102a01740688495073606d20aec3f900d604bc09482c7007e0f8c002841d085e0de40ae86530caa034400e82d1074e0cbc438838f10f20e04052cb6d049a2fbc052415d883a0f8c21782c7000a0e6c0ae4169858e001412682c510be32fc2fa415d858a20dc0acc611107504661638005083a04642e385fb108a14fc1638005083a20fc26c824f176a211c23f824d0c222f8c00c882c82330b14217811911022444603861110e104661c4883e81b300fc0ac8923007e056408c824d01b1056608c800502ba29542e3856b02b20014332415d8cc614f40ae87bd082e093432b415d8a7a198c00282c70ec209343224159912632743df41198e0e001408c86f7058e1d2208cc0050cc61b2c16386d881fb14045a140d98b1e00fc52a85c70bf615ac4628005094617cc3d040d3883a1012047c15316fd021608c8c96810304cc5bd40758266145458d84ad0ba60a3a029ca9f1716067a026c1b103560a2a00cc42d073612542774005800a2cc40bb815300322984040804d00ea16ec0028b3102ee054c0cf8bc9083a062c069856b0b8e10cc2c389a10d521a9c0cc404d800a054c20e817302da0f840898bf0803300140928aa90062044c1fc808101d20064550815316622f240cf840d02ee01340f3808500a604f404780d3008e178402888ac81a71074552811a80a700140a9819f018e2a7c092805d155200c408980e900322a8420e85eb00a6)) (q (ReplayFast.packedGroup 6 0x96012817d0069009601a801907e20b1c284802507d224ba01ac00510720014423801b006a00641f980050a1200941f4809b0b8e046c438409b8ad617ec58f854715b900d600c8509000a0fc401a857d0049020e00c84ad0106248c041801b0032001420e851519d62b2433d811305aa026c0bb82c715b60e7405587be81371d8c43980d90229020e00c84ad000a006c00c851519d62b2433d811305aa02a405d81870036006428a8ac919d6044c33d82d5015201341f885a30d220b2c2c0852504120a6c151828104b605842f380830416151422384b1094e1ce412580ae81070cb400c8ac901d2020c02684290136105404e8294815f1dbc46f80af11c103661ce80aa81771d6c4348863015f29441d080ab82ca1722054c01907e20014012803507d21d7416387ac804b311c2c6860080370094492841d000a006400d8025015602bc2148ce3059602a43a486c5008602ec1618198815300642148ce30596142406c80bb01521cca06cc50901be044c5f584fd0586036462340df8c020b0c06cc3e912e902ee0318018815f10a4448886d11261be432c80bb008621d41f4842d073607542e385c9097a17ec2d38359157a220c27e82f10cf60c2416a855907a902ae012801b0156093439540ab92a6006428480350f5a02a61f486010a8e311a012c01b004a0b1c126870680c70fc4292815716d2122c57b810d151e0d1c31b404787e214a2012c01b00320fc42148005083a0094375886b10d2192405d853700c6010c43183e9085a0e6c2e285c70b92181c2fd85a7194a32ac27e84bd0cf60d6416a8865008e18a442c406381760014434801908521d6c1f58ad70b92169c5da80a9109a145456488630736018a054c0050eb62b5c2e385fb0a6e10740428cab080612f45b1835910c9018e1f885150b46192c324852506120bbc178863b10ca2f442f34025803600140128063049a1bda031c00500c62ed430886e480c70014031824d0de9018e00c842902f60fc4002841d058a093437686e907d210b41cd8af70b8e17240ea81130ad617ec2d384bd031e2af405384fd194e0b54023c525164a2e0a012c005108e0064002841d004a036428480350eb21d741f4842d0c02311c2e285c704f2067201ac3eb0c02186c62340258032001428a8ceb1592044c30083e907d61d7200dc019059610a400d803502f200944ca89930d421a9439588e3098a163c4af80850f4a11e40aa8a19195e08b2012c019003600d41f8800500c61c0446988ef004a195c15782c3008e2da446e40638032006c01a802500c602ac28480a881571d244b4824f008d02a6054874712ce0b0c1e580468153107465f86030b9a10b449740638032009403185090aed018e03189c702ee1efc4b4839b13f1018e031861d0f79018e20e8cbf0bfe180c63c87ac804b0cc420e84ad0a2a33ac0128ac902261efc3d683e90c0100d6002841d112221b444986f90cb220cc65f84f50c061d942e68043085a21d200dc01b006a0b1c4628063003102963d0810f12b9021634e8ad680c70b1c00280630ef224840428917153a2b24547848b17690216163841d085a171c2fd84a31245018e1638ad711e6047464840358032001420e80350dd621ac43486491056128c30185cd15ae10b43ad804310c500d60028825000a211c00d8835058a00d400c841d00c604ac04284fd157a180c2e686e5108a20dc2168158810b10a423c82cb07e22b2413b826504d2149459784490a66084c2534063800a2bdc5da4035800a03640ae84f50ead006e00c84ad0a2a33ac56481130662107400d82c7004a1de200dc005003615cc17b886b10d220ac3ad88630a6e13141f58034803700142e88584803300fc00c8b89007e00641cc813e8033006448080df003202bc0a388ff014a006400d803f02f2018c0ab835f07c6107421885c90b8e17ec2b585c50c0e19ac333890311ee14dc19480a9018e032c064819516b60f4428e851b16f203f4089808502e212fc2fb40a987c6107421885c502f214dc20380630742171c2b580ab0c0e2cec1e7814d02962d4425580f10152156a078c3e314be03c40898a9481bf006c00c80af02f223e447f8369120502be0b48019803202bc002884712260b244a940af814a01dc08f401981be029408f816f0031018e1d083e3083a10c42e3859b00c500664a8841d007e0f8c00d84310b8e01dc2cd85c501ca05e41d08019122a053c59d8b8f018e24fc270893700c702bc26183fd034d006600d8179007e0f8c20e84310b8a03940d085c70ad6136c46a85c90b4e166c48a814f167624bc0638293126e0ca41d0824b1156018c24a801918120c320d0c915029e0c620b7c0a5023e037c01f801b02f214dc20e83e30862171c03b82c91222069c2d483230b8a03942d985530c0e15ac26d88c31216068448389091702138426980c702de15420d3c3e3083a10c42e385fb015e130c20c86511741068600d83a10a6e107401f83e3086217442b185c90b4e171430380050342092c1dc40df814a047c002803f003601dc06f883b07c6107421885c70b3617143038005106e212442285370a3e0e843148551107e134c0d382f317020ddc41e80c70431037e00d839d083a001401f83e30862171c03b85d10ac617242d385fb0b36171430385b3106e212442284a30a6e037c412883f034e) (ReplayFast.packedGroup 6 0x5c213805700be011415588fd003e20d2022c05d00262acc5728063007e050427e8045076d015e3ab80750f05014e389870f003e1b92008c06d00a6013c60c815f033e031c36d805710160044407405782be1494151819f1572104454f87e500be0fac20d84310ba2158c02b8bbb018e29c407080f505f22eca036c053009e1fa43f283eb08360e7c2e3849b00da004c03e803e80db0aac3ec405380161d32027c0010016013c48787db000a20dc00f8912809f013c00582a90f05013e005804f055200143ab801f0f0d013e154874c801700040058091004f01b41f2400b8016243c027800b01ae009c42181251552054c1fc819f00a6036c60a8b290a560134103402785922532005c04f003215bc00d80c9001623c4013827b175a2b52064c00501920b24152883481930a94481404f809e03743168678809f1fac05287c2801709d4027800a8177006c06b40af8fb61f7416287ea81570dc41b982f9153502a640088110986204a052c2c90fb502763e987c101170b243e540838f0e0aac480400b87e6002c041408787120e8436f400b94de337462783bd0016302c579408387e629bc0dc83c115e604c40e68a4e80eb006400f806d82ae019202ec26315c5007e125817900da093400c801b003e000403a808709fa017404182ab004a1b32043c01b0002006400f804708162f54085823500622b544e5877500be1c0a03ac07509fa09d413d805d0107009438140758a4a0fc464a81d3077e0f045658533081a0b3c5378bf508d60dd44e5849f0b620ebc0fc89fe80db01b4042817280db007c0a340658a4a05aa02ec1790f120214481404f822204cc1f98ae90a0e0a3c146840b059e070c027868300c9015609983f30a2a01d40258c6f07ba2a2a025c28f01060a3200fc0190ade007a020ca9d0f59007e00f8041009605cc20e825100da0174106804500a901b64e581671739012e0208173003e010400d806d00ba006428a83f1083a092c02a8089022601141df804b0cc22f52036c0011396017c097871480cb3254628405587d605145698aae809f0a0428983c0803f093c00c851507e2006c126809d0082006c12680190a2a0fc4041828f00ca04d412e825f18ba0134136800500a214b402784bb07da0adc20a842900da2a6c02a843f094208a411b8a87010e007a02ac00507e20bfc62e8455094e088c02a808b15fd01b622384850452003c0b14055800a0fc417f851504da127c54d845504462bfc544806d003d013e1f88c5d00ca0144296800517aa0eec234804f014a129c02a81d8814b0c44045837a80cb00141dc404f87e20eec1678113000a124429680a51592129c52381d90e7203540a0804f112a12e41f4839f170e172405385a7020e0de4032830905e21dc2052c2cf05d22fd418a849f020e299c3274065883a10cc2e485670b4e0fac1548065120d02765798a970515020e140860e8027095c14d80830026319a041cabf0442087c12b854100c60a241458135025a145c0ef4063957e087c64a81c3038a179c0eb40418036006401ac257053614542c084130515006e01a8923006a00641f8801b0082006400288390106261c4c983950986330c2e3856b0bf62de42a484fd00c5020e164896d01362442031c113066e0f02020c0830082006c01a811900c6261c4c983951986171c2b58c8d154d018e292801907e2006c48c809d00c616c466185c70bf60cf4069872680c714940ab82a307e2018c0358b69072102760ab817900321844594809d06fa03341928cc30e4e0f342e2409d81a61c8a041c041006a04640bc80830f4a02144af4083803600d408c81790082020c052809b872a330c23685c68107256c042879e808300d400d801912322c743bc858112422b5c2e585e509220e5426184f0806b0104163803512a5019603282e0808304fc01ac01b006a01040bd8457058e24da020c01b006a010416384870cea18ba020c2c70082026c04180a90cea1d1c308809d134d02a639d8611133a02760a18aa681370fac31289670c6a258a020c2c700320fc428a8b1d0b02020c1f58ad70c0217142e38113008a16642b585fb07820a34020825316a60fdc268824d0e8d020e3de86750f6900d600d803502f6115c002883c806b006c0a48005108a020c04d8625006a149400c83f1000a02741f4863510790276002809d024e1be204ec157000a20ec3088b290dde0334378409b800a2144373885310ae18d416283e907d6212c42786110eb1020e0a480190a2a0fc458e8581006a0fac300811307822fd42d04035800a1d7c33a8760804b05e420e8537194a04dc21285f90c060f2407285cd01da065a00dc0251246026c012803500360064041809d153a2b2408984fd16f219342b985c70c0a046c6528992813b0fc40bc841d013a1a8c34f8993130625cc1d0811b09ba0fa40a785c70b922cec1b3856b0bf6169c06580c913122de40c6863d0226048c08b80eb0aaa197427e82d5084a152418785390a76130421d409d82f2107429b82c9122225ac08d84dd06d20fa42e3809d12dd020e00c808301522a745648a8f091502a600c83f1004a00d400d892502f2107429b892106d2245c08d84dd12360fa42e3809d8c7a15842124083806a05e404d801b010a009404180190852107405287a5023614dc02385a50b8d026e012808311e5))) (q (q (ReplayFast.packedGroup 6 0x1ee005807b000200d43dc89c5138620344c780d718aa2f8c2a786270c0501ee62580738016093c3c188a5055201cc48740758002057c6018ab901fe03e42118525148e29ca039c00119061494421831f02be300c55c80b9054629c407f8a47084501ae06e8ad080c7037459b405781ba143a025c0dd0d19010e06e8a78803b0374561400d81ba299a005c24f01ba003402583f300ae076c00e87d10fa61f3c3e0800b01150076025801d0ade035a00ec0dd001a012c02b82dd07e601ac0ed8073003a002c021401d80020e1c00e4043801a015c0008035008622ac03a8063081e207a031c42700c501d640b82c9115d01ce45e88bf1042009c16488b680af0204023401d803a093c025c00d009600343e4404b8032229200ec0dd00ae093c0068001006a068c2ee8b1d07e604cc2f5807b020a0404339804b07b6054453c8517003a30742e78289046601041f680f7085201d202bc0dd049e01cc080816d010a0fcc047812b1706015c00e8a7901321592042c10102da04f40a8817480e7000401a824f01e6042202bc00d0ce6009c06b87ce801b00040f5800d07f22cbc03583d502da078402b81fe80c31114640405783de197a006c057001a090c0f580010109003602b80010019015e00080350202042406e80fb00e601ec08281eb000200d407481ab09a21b8c2de8211019e020c21e84770a0e304c1fc81290c1209f416880f700c2022402b80a50151022652581f5146d0186000806106162882042ca4718260142041c1010801004e00987f280fb0f6c1eb8b2a80f309b406b407581ba105424180a3008101b61fc853280c731ec251405f902220243e38027081d0176232802d03f60c0c2c183aa80af12dc02b405b9222131c2628978803f0ee400f88a480af223c263887a80a71b4c05680b0806300c45b24047800200d40d781b108a206ac2228057008e014c515822f099628ea02bc1af03620aec33840538566011e33481af035606c451c826f1451011606e86390cf1010612489df006b233c3ea8005104a009c46182c911a9009e00f801b0089007e020824f0016009c3f48019006a000400f83f107cd00d600580270002234c00f88a9120206cc4fd401f8a4a000412b8b93157e29b401a849304aa007c0e58138804f01040ab8079004d0106020804580161fa2020c0010016234c09f894f02f2107417a8712801b291c2338216801701140068019007e002c3f385f10fb9002e0208305001a00fc00c80011692002a020c00d0032000402087d4808b003400c805a8083106c006803f07c6010452a85c7093601f400c8c188083003401f801914aa171c2fd87d90a0632d4022402989a20a1a012cac104e10036006815f00ca0094292815f05460fc46144025801a057c1f885250546123c66c8c8315ea00a4288850b08aa2ac454c8ab8801b00a40008053004a011c020800d00ad01060bc88c1010a1daa006c02900a6011c0bc80250836131402e8593010a003436a8cab09fa15ec3da400d82f2106c2fc860301ca17342b88cc5085a330c5bc83c9078e0de40898197001a031c02f80410f69011e012802900a60004036800100c6011c27e858b0da9009601480530002023401288d10a4a01d427e817102262de42b580890b8e2b2466283e9125501d629280750106171c048864c80eb14dc2a184250e220fa4308892a804b106c0008093004a13f40b881130136324403a409b8836026c5bc88c90ad62b242e38b94804b024c00088d50a6e230401285c1084a13542fc83c7089d024e20d8341098a024c36a8cab09fa05c40898b790ad6171c21680d10e29024e301857116f202460898af6811b014c4228001104a106c1a084c5011a10b42e385fb19562122046c1590dc902260bc8157083615a42b5857301ca181c2e38605198a330c0418cab07920f1c1f484c9032e2d444cd8363189226b2041c157198a330c1f489a70c22312465c874680eb000408d842d0e021844472402582f2106c29b81370136009465284250bf2180c1e483c701ca181c2e68571032e101c5a88cc316f202341b08327024602d2036c76110a620c456b83c50b8e13f4220859480c7209c4198755078a026c27e857b105d011e26280470852018c43e859301660e5404940638946180c2e68ad701361d7a02bc1790052106c02b8ad7010a171c4b3856b0bf611040c585c10c36258202bc1790052106c3de853719121ec4214804709fa150c2e08137084a1b5c2fc80a707d2101c02b87aa80bf181c29b8b51080e134c254400d801a2a740c4405d82f2164c262841b00ba10a402384fd0a92180c2e6857115ae10b40c58be10f1501764b184e30f19015e19184de80a71f9c02b805b098a0fc429287eb02ae106c65586030b9a10b43ef86111652014a02dc0010fa9015e3f380010faa13143f5841b1956180c2e68aaf0e99014e0438cc2809f0b2c2984045994a2042014c3f10a4a14542c0804d0052057c57a8cd905460f7c12c805b00ca104c17e828f026a1752014c03500363062000c24d0001007e0ad825908e9005e3f8801912c9004e3f682c90f89004660b87c6801729542e3849b0fb206dc3a6400184960004027800b0022057c0cf85250546116c54883f5011200a2008c0110026006c16b40138016004402780171296020c0098018802f002c027801100a6) (ReplayFast.packedGroup 6 0x3601b80270032006c165867b001a14546704009807200a4000847d000603dc004807100fe2ab40f484a50429002601480390056000c000822d096a037c00e80b5001211c4564803f06d60eca01cc001000608b401484b5000200e406780f7005610a41a78349181e02ec19884bd0006004454d80ab007a064450a8035142e281450f807900b900f60088019006a043402a84ec807300a46078001096a02ec01580cf016a032c1d6823916ce0f4c398402b805201bc00040298002000c08440258176034424e808f19d9001e05d81af014a027c015801514ae001c1ed836f0c85008e27584e91491000e011800100060082011c02500520804106820f049e07ac0008039142e27644e58a070662008c0248a13034a0d142c48a150aba0c1c033403988e600e404b40378322286a01ac0bd010e0e344024029800211f400580930006009401a8029007a1e143a9874b098a106c622874f075200dc041835705ca0c7201ec003006a00a401387db05521f2201bc47d0752024c12380d3048611cc0458b8100fa041c046840d0336039a01ac00108fa002c0018021048601ac019c5d90f05009600180248053000400c801b17aa00d415d4025800201bc0104003800202ec0018029049e024c05480f1010a009401b8091057200cc52b8ced07ae10aa019c0010052093c05480f1010a002c00184cd0aea0ee402d8032806f00a41278025000202a407880850aea0a3423b80eb01110096000800b015200f4021808d15e610fc1998c0107e20092014c00108fa083400180bf099a15d4014829b06ba2e0c01b804313e21b244ed4043807a0a0453b4037800200a401380031292131c4994029800602fc2668575143227640008053098e0a5c38e87f48007000405d85750006093c0498c25047a02a4078835b088602142068c2b0106093c0444003800208ec0018429008600a401b4043817601a407e4029800211f410781ab0382015c01480a7008500a6111851507e200a2021c0010aea037c50c8a17052e02c450d401594ae12740314003800211f40d5804b008600545e48a57093a06045588063037e000a021c20d041e010a025c00108fa083410780d1002a010e0b683d5014601b200ac001047611f4106820f0aea010c03b804d014a300400a829b0159005603b8015044e11342ba826b0506030a021c03f000208ec05d804300d204ec063835b15e61d441d94043800211f40d581bf00960a046008bff008602ca025c00108fa012c0e081bf007e028411d820d017615d430680d701b61d4415c841506860eca06dc001020a02b206bc001017610341ad82eb0746038c056c297052a176436740a1800211f410780f30c1a139c0084033941600cc05081ed015a280a061c35d0c1102f604386e081631394488405b8b6a0aa402d40a1941607cc4e74033941607d4512402d805a07ec019409799de02f41a9809701c101ae239803d011900de05d80c3014201da017c02f006e05b2034c0df00122c0a028c051112d013606d80b10211011e06b87ee806713a40194029808e01aa012c029004900d601a8068808f0134023410d86fe0042085c0bb014e0bea082c09f0166029207ec0c706b5034e23980fc81170d5c1aa84730656007202ac5e90b9a178c2d985ab100e200c3fe84d9085a0fec1b2404589e228c421a403388b20c0c23d85da80231f9c4a4841d0032009c4888001002223fc045817900660b243de8aaf0b8e15ac5bc8c77022633ac4d940338116004447f89490066006a008c949000a009c4888011008a0a9c3b040118022252400c80271222000415382c9138e1ef400583f30e8e136c069856b1366171c54e8b2d134d00464a480271222044c153800500aa00443b040559292009c4888001054e0154164800b0f7903f61158a7a80c308ac0304069845601a2014c22b005100961158024806b08ac0904001800200d2001c22b000503ee115828481ef08ac52340f584562c22079c22b039103c611581c681db08ac23140eb84563072074c22b03ed03961158b4e81c308ac25940df84561cba06ec22b05a5036e115827281b308ac0d440d58456060a062c22b01890346115817e819f08ac56340cd8456308a065c22b08950326115889c818f08ac56040c384562dba05dc22b097502d6115846e816708ac5d540b1845616fa056c22b042102a611585ae814f08ac1c940a58456107a051c22b1771026e1158a88812708ac268409184561cd2047c22b14d1023611581ca80ef08ac112406f84560e1a02fc22b0185007611584ca802301140c98001006a002c0088033003a23fc0898077004e244402f8055829e05e45bc82c90ad215ac4e3874701ca171c1f78b8f032e161c4d989b7018e13844d340118002064c008805500de244401389c3058e262a008c0bb00210076022803311fe01dc013891100de0234023801c811b23fc000840b08f209ea03bc079101100ce000807700aa01bc488401d811a000401a8b7302da00cc084827b045a23fc52384b5003a0a3a037c08f00320b2440840338002084401983f903de01b40e781cb050601bc02182be811f0b244e1408d8002002c0b68b09030a02641604045808a022e42280051291011602287c680d701ac299408982da272c4f78a07052e059c0f98768810b2afc2ba8a6c8103000455881810005)) (q (ReplayFast.packedGroup 4 0x37c25a800f019e007405a81e505963004077828f00a1004e00180010212001c127800b000600040808099019a08dc21f8447004a129c297801f0052008405c836b01de0a3c02380270032004a014c04f00be026c1714025800203340058001003e07c407481e500b2009c0328ab317fe09ec023402181ba07940ff4017942e28544fd8a1b005a284a006c329005100260ff8686800f00340048003000233bc07683290042026412280cd14d6023c07a80e5170200bc0038c6102162d9c13d837906960f4c1ed83d908fa105417382b7007e0044144829f0f5231a410a8491008e005c2628044800f03340128bcd0696001a010c001001203b406a80030056025463080e500220084060803504f628540198027000a0e8432386dc80670004004802b012a03940768c6101f60364019403580120004677802106a611f4076802b18c2003419480d50576295c5588ad90302099c1eb842101c100ae000800300120034677873906520304014c3711946122439e402180420002006c00d0012000c0088029005e000453587388053000439c800101da33bc23e8099019a08dc53580f501ca10fc223844d0076197401483ad142a17641c24029894a2c445e582150a322acc0f4400d8012000411f8c5300c203dc1a6835100220af400680351429) (ReplayFast.packedGroup 3 0x10006002c39c8003000e002c0028001001208b400080f700de093c080807b0036009c04e81e303fd0026000800700de0cc407b80610006002c12782bb045a040408180f9016e02e41a8800d057a005c56680cf063612c40628a80800b093c0008193001201bc0398075000a02bc5ea818108721f2406481fc8013093c020810101f22f3460181ad0011002e003824f000600040d7800b179212740688a57002a020406f8333014e2f341eb83db087e111c07f80f9002208cc01182df0a5e129c018828e8017001c127800b00060004009806f01ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17025 : (runProg 6 (evenMask 217) (s17025,get4 s17025 0) p17025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h87 h88 h92 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u128 (R u96 (R u88 Z1660 88) 96) 128)
  have u94 := (R u128 (R u96 (R u88 Z1666 88) 96) 128)
  have u80 := (R u128 (R u96 (R u88 Z1671 88) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u28 := (R (R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92) u94 94)
  have u31 := (R (R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94) u95 95)
  have good : Claims4 f s17025 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5171 u78 78) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1016 88),(R (R Z7302 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u45 Z2309 45),Z3877⟩,⟨⟨Z188,(R Z5294 u120 120),Z188,Z188⟩,Z1341,Z2600,(R (R Z4399 u23 23) u87 87)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5519 u23 23) u87 87) u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1841,Z2963,(R Z4812 u127 127)⟩,⟨⟨(R u109 Z660 109),(R (R Z5707 u126 126) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2053,Z3495,(R (R Z4973 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5206 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R (R Z7384 u16 16) u80 80),Z1077,Z1077⟩,(R u45 Z2336 45),(R Z4048 u127 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5333 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1410 u92 92),(R u124 Z2668 124),(R Z4550 u127 127)⟩,⟨⟨Z475,(R (R (R Z5538 u23 23) u87 87) u120 120),Z475,Z475⟩,Z1889,(R u124 (R u107 Z3028 107) 124),Z4851⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R Z5798 u120 120),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z2069,Z3637,(R Z5008 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5229 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1133 88),(R (R Z7783 u30 30) u94 94),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u113 Z2508 113),(R (R Z4198 u23 23) u87 87)⟩,⟨⟨(R Z297 u78 78),(R (R Z5418 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,(R (R Z1516 u94 94) u95 95),Z2745,(R (R Z4708 u112 112) u127 127)⟩,⟨⟨Z512,(R (R (R Z5572 u23 23) u87 87) u112 112),Z512,Z512⟩,Z1979,(R u109 Z3150 109),(R (R Z4896 u112 112) u126 126)⟩,⟨⟨Z924,(R (R (R Z5864 u112 112) u120 120) u126 126),Z924,Z924⟩,(R Z2205 u105 105),Z3735,(R Z5057 u78 78)⟩⟩,⟨⟨⟨Z159,(R Z5257 u127 127),Z159,Z159⟩,Z1292,(R u49 Z2530 49),(R (R Z4316 u23 23) u87 87)⟩,⟨⟨(R Z349 u87 87),(R Z5460 u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1771,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z4763 u78 78) u112 112)⟩,⟨⟨(R u107 Z558 107),(R Z5628 u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1999,Z3392,(R Z4933 u120 120)⟩,⟨⟨(R Z983 u87 87),(R (R Z6983 u30 30) u94 94),(R Z983 u87 87),(R Z983 u87 87)⟩,Z2242,Z3823,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5183 u78 78) u112 112) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1022 88),(R (R Z7315 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u109 Z2315 109),Z3881⟩,⟨⟨Z192,(R Z5302 u127 127),Z192,Z192⟩,(R (R Z1354 u92 92) u94 94),(R u113 Z2613 113),(R (R (R Z4413 u23 23) u87 87) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z5524 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1858,(R Z2972 u60 60),(R (R Z4817 u23 23) u87 87)⟩,⟨⟨(R Z693 u16 16),(R Z5737 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2057,Z3505,(R (R (R Z4978 u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5210,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),(R (R Z7414 u30 30) u94 94),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2360 109),(R Z4120 u127 127)⟩,⟨⟨Z249,(R (R (R Z5338 u23 23) u87 87) u126 126),Z249,Z249⟩,(R u28 Z1421 28),(R u49 Z2688 49),(R Z4608 u120 120)⟩,⟨⟨Z488,(R (R Z5553 u23 23) u87 87),Z488,Z488⟩,(R u109 Z1918 109),(R u107 Z3045 107),(R Z4857 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5816 u126 126) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2088,Z3661,(R Z5024 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5234 u23 23) u87 87) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1146 u94 94),(R (R Z7791 u30 30) u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u113 Z2512 113),Z4210⟩,⟨⟨Z302,(R (R Z5423 u23 23) u87 87),Z302,Z302⟩,(R u31 Z1591 31),Z2754,(R Z4733 u78 78)⟩,⟨⟨(R u43 Z522 43),(R (R (R (R Z5577 u23 23) u87 87) u112 112) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1983,(R (R Z3180 u30 30) u64 64),(R (R Z4903 u126 126) u127 127)⟩,⟨⟨Z931,Z6758,Z931,Z931⟩,(R u43 Z2214 43),Z3760,(R (R (R Z5074 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z165,(R Z5264 u120 120),Z165,Z165⟩,Z1305,(R u113 Z2550 113),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨Z353,(R Z5487 u127 127),Z353,Z353⟩,Z1780,Z2846,Z4772⟩,⟨⟨(R Z587 u16 16),(R (R Z5652 u126 126) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z2020 u47 47),Z3451,Z4940⟩,⟨⟨(R Z988 u87 87),Z7023,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u43 Z2247 43),Z3831,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5189 u78 78) u120 120) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R (R Z7347 u16 16) u80 80),Z1031,Z1031⟩,(R u109 Z2326 109),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R u1 Z201 1),(R (R Z5309 u120 120) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1360,Z2628,(R Z4468 u127 127)⟩,⟨⟨(R Z455 u105 105),(R (R (R Z5528 u23 23) u87 87) u120 120),(R Z455 u105 105),(R Z455 u105 105)⟩,Z1866,(R u124 Z2986 124),(R (R (R Z4822 u23 23) u87 87) u120 120)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5748 u120 120) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z2061,Z3521,Z4991⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5218 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z7457 u30 30) u94 94),Z1105,Z1105⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4142 u78 78)⟩,⟨⟨Z263,Z5355,Z263,Z263⟩,Z1466,(R u113 Z2712 113),(R Z4648 u127 127)⟩,⟨⟨Z500,(R (R Z5560 u23 23) u87 87),Z500,Z500⟩,Z1943,(R u128 (R u124 Z3090 124) 128),(R Z4872 u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5830 u112 112) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2155,Z3677,(R Z5032 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5239,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u88 (R Z1250 u87 87) 88) u120 120),(R u113 Z2517 113),(R Z4236 u112 112)⟩,⟨⟨Z330,(R (R (R Z5427 u23 23) u87 87) u120 120),Z330,Z330⟩,(R u113 (R u65 Z1720 65) 113),(R (R Z2786 u120 120) u126 126),Z4742⟩,⟨⟨(R u107 Z542 107),(R (R (R (R Z5583 u23 23) u87 87) u120 120) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1988,(R (R Z3232 u47 47) u64 64),(R Z4913 u78 78)⟩,⟨⟨Z936,(R (R Z6784 u30 30) u94 94),Z936,Z936⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3764,(R (R Z5086 u78 78) u126 126)⟩⟩,⟨⟨⟨Z176,(R Z5281 u120 120),Z176,Z176⟩,(R u28 Z1310 28),(R u113 Z2554 113),(R (R Z4378 u23 23) u87 87)⟩,⟨⟨(R Z375 u16 16),(R (R Z5509 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u43 Z1789 43),(R (R Z2866 u24 24) u64 64),Z4777⟩,⟨⟨(R Z615 u92 92),(R Z5661 u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z2044 u111 111),Z3456,Z4959⟩,⟨⟨Z993,(R (R Z7184 u16 16) u80 80),Z993,Z993⟩,(R u124 (R u107 Z2271 107) 124),Z3854,(R (R Z5125 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1063 u23 23),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u45 Z2331 45),Z4008⟩,⟨⟨(R u65 Z226 65),(R (R Z5328 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u31 Z1371 31),Z2651,Z4492⟩,⟨⟨Z466,(R (R Z5534 u23 23) u87 87),Z466,Z466⟩,Z1879,(R Z2997 u126 126),(R Z4837 u127 127)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5791 u112 112),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z2065,Z3589,(R Z5000 u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5224 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1125 88),(R (R Z7579 u30 30) u94 94),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u49 Z2496 49),(R (R Z4174 u78 78) u120 120)⟩,⟨⟨Z286,(R Z5368 u112 112),Z286,Z286⟩,Z1510,(R u113 Z2725 113),(R Z4690 u127 127)⟩,⟨⟨(R Z507 u78 78),(R (R Z5566 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1965,(R u45 Z3111 45),(R Z4879 u120 120)⟩,⟨⟨Z907,(R (R Z5855 u112 112) u126 126),Z907,Z907⟩,Z2201,Z3710,(R (R Z5050 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5247,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1283,(R u49 Z2525 49),(R Z4250 u127 127)⟩,⟨⟨Z341,(R Z5442 u127 127),Z341,Z341⟩,Z1754,Z2795,(R Z4750 u127 127)⟩,⟨⟨(R u107 Z551 107),(R Z5597 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1993,Z3325,Z4924⟩,⟨⟨Z960,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z960,Z960⟩,(R u107 Z2238 107),Z3793,(R (R (R Z5102 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z184,(R Z5288 u120 120),Z184,Z184⟩,Z1317,(R u113 Z2558 113),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨(R u88 Z382 88),(R (R Z5514 u23 23) u87 87),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u107 Z1827 107),(R u113 Z2937 113),(R Z4783 u127 127)⟩,⟨⟨(R u45 Z622 45),(R Z5685 u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,Z2049,Z3467,(R (R Z4968 u23 23) u87 87)⟩,⟨⟨(R u28 Z1003 28),(R (R Z7293 u16 16) u80 80),(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u124 (R u107 Z2278 107) 124),Z3873,(R (R Z5144 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5172 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,(R (R Z7303 u16 16) u80 80),Z1018,Z1018⟩,(R u45 Z2310 45),Z3878⟩,⟨⟨Z189,(R Z5297 u127 127),Z189,Z189⟩,Z1342,(R u113 Z2603 113),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R u88 Z395 88),(R (R (R Z5520 u23 23) u87 87) u127 127),(R u88 Z395 88),(R u88 Z395 88)⟩,Z1849,Z2965,(R (R Z4813 u23 23) u87 87)⟩,⟨⟨(R u109 Z663 109),(R Z5724 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2054,Z3496,(R (R (R Z4974 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5207 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z7385 u16 16) u80 80),Z1088,Z1088⟩,(R u45 Z2337 45),Z4056⟩,⟨⟨(R u65 Z239 65),(R (R Z5334 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1411 u92 92) u95 95),(R u124 Z2669 124),(R Z4551 u127 127)⟩,⟨⟨Z476,(R (R (R Z5540 u23 23) u87 87) u126 126),Z476,Z476⟩,Z1890,(R u124 (R u107 Z3033 107) 124),Z4852⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5806 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2076,Z3639,(R Z5010 u126 126)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5230 u23 23) u87 87) u112 112),Z87,Z87⟩,⟨(R u88 Z1134 88),(R (R Z7784 u30 30) u94 94),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u113 Z2509 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R Z298 u78 78),(R (R Z5419 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u31 Z1584 31),Z2748,(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R u43 Z516 43),(R (R (R Z5573 u23 23) u87 87) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1980,(R u109 Z3151 109),(R (R Z4897 u112 112) u127 127)⟩,⟨⟨Z926,(R (R (R Z5865 u112 112) u120 120) u127 127),Z926,Z926⟩,(R Z2206 u105 105),Z3756,(R (R (R Z5059 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z160,Z5259,Z160,Z160⟩,Z1293,(R u49 Z2531 49),(R Z4352 u112 112)⟩,⟨⟨(R Z350 u87 87),(R Z5463 u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1772,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z4764 u78 78) u120 120)⟩,⟨⟨Z559,(R Z5631 u127 127),Z559,Z559⟩,Z2006,Z3399,(R Z4935 u126 126)⟩,⟨⟨(R Z984 u87 87),(R (R Z7003 u30 30) u94 94),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u43 Z2243 43),Z3826,(R (R (R Z5109 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5185 u78 78) u112 112) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z7316 u16 16) u80 80),Z1025,Z1025⟩,(R u109 Z2316 109),Z3884⟩,⟨⟨Z193,(R (R Z5303 u112 112) u120 120),Z193,Z193⟩,(R (R Z1355 u92 92) u94 94),(R u113 Z2614 113),(R (R (R Z4414 u23 23) u87 87) u126 126)⟩,⟨⟨(R u65 Z437 65),(R (R Z5525 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1859,(R u124 Z2975 124),(R (R Z4818 u23 23) u87 87)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5743 u112 112) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z2058,Z3506,Z4982⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z7435 u30 30) u94 94),Z1095,Z1095⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z4124 u78 78)⟩,⟨⟨Z258,(R (R (R Z5339 u23 23) u87 87) u127 127),Z258,Z258⟩,(R u28 Z1427 28),(R u49 Z2693 49),(R Z4620 u127 127)⟩,⟨⟨Z489,(R (R (R Z5555 u23 23) u87 87) u120 120),Z489,Z489⟩,(R u109 Z1924 109),(R u128 (R u124 Z3079 124) 128),(R Z4858 u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5818 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z2099 u112 112) u120 120),Z3670,(R Z5025 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5235,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z7833,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,(R u113 Z2513 113),Z4212⟩,⟨⟨Z305,(R (R Z5424 u23 23) u87 87),Z305,Z305⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z2782 u120 120) u126 126),Z4734⟩,⟨⟨(R u43 Z525 43),(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1984,(R (R Z3181 u30 30) u64 64),(R Z4905 u78 78)⟩,⟨⟨Z932,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),Z932,Z932⟩,(R u43 Z2222 43),Z3761,(R Z5076 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z5266 u126 126),Z172,Z172⟩,Z1306,(R u113 Z2551 113),(R (R Z4371 u23 23) u87 87)⟩,⟨⟨Z354,(R Z5495 u120 120),Z354,Z354⟩,Z1781,Z2852,Z4773⟩,⟨⟨Z593,Z5654,Z593,Z593⟩,(R Z2021 u47 47),Z3452,(R (R Z4952 u23 23) u87 87)⟩,⟨⟨Z989,(R (R Z7054 u16 16) u80 80),Z989,Z989⟩,(R u43 Z2249 43),Z3842,(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5192 u78 78) u126 126) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1034 88),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u109 Z2327 109),Z4002⟩,⟨⟨(R u1 Z206 1),(R (R Z5312 u126 126) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u31 (R u28 Z1361 28) 31),Z2634,Z4480⟩,⟨⟨Z459,(R (R (R Z5530 u23 23) u87 87) u126 126),Z459,Z459⟩,Z1873,(R u124 Z2987 124),(R (R (R Z4824 u23 23) u87 87) u126 126)⟩,⟨⟨Z724,(R (R Z5749 u120 120) u127 127),Z724,Z724⟩,Z2062,Z3553,Z4993⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5221 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R Z7459 u30 30) u94 94),Z1114,Z1114⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z4144 u78 78)⟩,⟨⟨Z267,Z5356,Z267,Z267⟩,(R u31 Z1477 31),(R u113 Z2713 113),(R Z4680 u120 120)⟩,⟨⟨Z501,(R (R (R Z5561 u23 23) u87 87) u112 112),Z501,Z501⟩,Z1950,(R u124 (R Z3102 u92 92) 124),(R Z4875 u127 127)⟩,⟨⟨Z894,(R (R Z5834 u120 120) u127 127),Z894,Z894⟩,Z2175,Z3680,(R Z5034 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5243 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1254,(R u113 Z2518 113),(R Z4238 u120 120)⟩,⟨⟨Z331,(R (R (R Z5429 u23 23) u87 87) u126 126),Z331,Z331⟩,(R u113 (R u65 Z1723 65) 113),Z2787,Z4743⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z5586 u23 23) u87 87) u126 126) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1989,Z3321,(R (R Z4919 u78 78) u126 126)⟩,⟨⟨(R Z957 u23 23),(R (R Z6797 u30 30) u94 94),(R Z957 u23 23),(R Z957 u23 23)⟩,(R u107 Z2228 107),Z3769,(R (R Z5087 u78 78) u127 127)⟩⟩,⟨⟨⟨Z178,(R Z5283 u126 126),Z178,Z178⟩,(R u28 Z1311 28),(R u113 Z2555 113),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5510 u23 23) u87 87),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u107 Z1815 107),(R u49 Z2902 49),(R Z4779 u112 112)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5662 u127 127),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R Z2046 u111 111),Z3458,(R Z4965 u127 127)⟩,⟨⟨(R u28 Z997 28),(R (R Z7185 u16 16) u80 80),(R u28 Z997 28),(R u28 Z997 28)⟩,(R u107 Z2272 107),Z3861,(R (R Z5126 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5202,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1064 u23 23),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u45 Z2332 45),(R Z4030 u112 112)⟩,⟨⟨(R u65 Z227 65),(R (R Z5329 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1407 u92 92) u95 95),(R Z2653 u60 60),(R Z4496 u112 112)⟩,⟨⟨Z470,(R (R Z5535 u23 23) u87 87),Z470,Z470⟩,Z1885,(R u43 Z3011 43),Z4838⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z5792 u120 120),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,Z2066,Z3613,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5226 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R (R Z7601 u30 30) u94 94),Z1127,Z1127⟩,(R u49 Z2505 49),(R (R Z4176 u78 78) u120 120)⟩,⟨⟨Z289,(R Z5372 u127 127),Z289,Z289⟩,(R (R Z1513 u94 94) u95 95),(R u113 Z2726 113),(R Z4692 u127 127)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5567 u23 23) u87 87) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1966,(R u45 Z3113 45),(R Z4882 u127 127)⟩,⟨⟨Z920,(R (R Z5856 u112 112) u127 127),Z920,Z920⟩,(R Z2202 u105 105),Z3716,(R (R Z5052 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5252,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1284,(R u49 Z2526 49),(R Z4252 u127 127)⟩,⟨⟨Z344,Z5445,Z344,Z344⟩,Z1755,(R (R Z2834 u120 120) u127 127),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨(R u107 Z554 107),Z5600,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1994,Z3327,Z4926⟩,⟨⟨Z970,(R (R Z6928 u16 16) u80 80),Z970,Z970⟩,(R u107 Z2239 107),Z3794,(R (R (R Z5103 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z185,(R Z5290 u126 126),Z185,Z185⟩,(R u28 Z1321 28),(R u49 Z2576 49),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R u88 Z385 88),(R (R Z5515 u23 23) u87 87),(R u88 Z385 88),(R u88 Z385 88)⟩,(R u107 Z1828 107),(R Z2942 u105 105),(R (R Z4785 u23 23) u87 87)⟩,⟨⟨(R u45 Z628 45),(R Z5686 u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,Z2050,Z3488,(R (R Z4970 u23 23) u87 87)⟩,⟨⟨(R u28 Z1004 28),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u45 Z2299 45),Z3874,(R (R Z5147 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5173 u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(R (R Z7304 u16 16) u80 80),Z1019,Z1019⟩,(R u45 Z2311 45),Z3879⟩,⟨⟨Z190,(R Z5299 u120 120),Z190,Z190⟩,Z1343,(R u113 Z2604 113),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩,⟨⟨(R u88 Z398 88),(R (R Z5521 u23 23) u87 87),(R u88 Z398 88),(R u88 Z398 88)⟩,Z1853,(R Z2968 u60 60),(R (R Z4814 u23 23) u87 87)⟩,⟨⟨(R u109 Z664 109),(R Z5728 u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2055,Z3498,(R (R (R Z4975 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5208 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1089 u87 87),(R (R Z7388 u16 16) u80 80),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u45 Z2338 45),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z244,(R (R (R Z5335 u23 23) u87 87) u112 112),Z244,Z244⟩,(R u28 Z1415 28),(R u124 Z2674 124),(R Z4552 u127 127)⟩,⟨⟨Z477,(R (R (R Z5541 u23 23) u87 87) u127 127),Z477,Z477⟩,(R u45 Z1892 45),(R u124 (R u107 Z3035 107) 124),(R Z4854 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5807 u112 112) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2079,Z3641,(R Z5011 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5231 u23 23) u87 87) u120 120),Z88,Z88⟩,⟨(R u88 Z1137 88),(R (R Z7787 u30 30) u94 94),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u113 Z2510 113),Z4206⟩,⟨⟨(R Z299 u78 78),(R (R Z5420 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u31 Z1585 31),Z2749,(R (R Z4730 u126 126) u127 127)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5575 u23 23) u87 87) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1981,(R (R Z3153 u126 126) u127 127),(R (R Z4899 u120 120) u126 126)⟩,⟨⟨Z927,(R (R (R Z5868 u112 112) u126 126) u127 127),Z927,Z927⟩,(R u43 Z2212 43),Z3758,(R Z5060 u78 78)⟩⟩,⟨⟨⟨Z161,Z5261,Z161,Z161⟩,Z1301,(R u49 Z2532 49),(R Z4368 u127 127)⟩,⟨⟨(R Z351 u87 87),(R Z5480 u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1774,Z2841,(R (R Z4770 u23 23) u87 87)⟩,⟨⟨Z565,(R (R Z5645 u112 112) u126 126),Z565,Z565⟩,(R Z2017 u47 47),Z3433,(R Z4936 u127 127)⟩,⟨⟨(R Z985 u87 87),(R (R Z7004 u30 30) u94 94),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u43 Z2244 43),Z3829,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5186 u78 78) u112 112) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1027 88),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 Z2317 109),Z3885⟩,⟨⟨(R u1 Z195 1),(R (R Z5305 u112 112) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1356 u92 92) u94 94),(R u113 Z2616 113),(R (R (R Z4416 u23 23) u87 87) u126 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z5526 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1862,(R u124 Z2976 124),(R (R Z4820 u23 23) u87 87)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5745 u112 112) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z2059,Z3517,Z4983⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5213,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,(R (R Z7455 u30 30) u94 94),Z1101,Z1101⟩,(R (R Z2456 u47 47) u64 64),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z261,(R Z5348 u120 120),Z261,Z261⟩,(R (R (R u28 Z1435 28) u32 32) u60 60),(R u49 Z2694 49),(R Z4636 u120 120)⟩,⟨⟨Z495,(R (R (R Z5557 u23 23) u87 87) u126 126),Z495,Z495⟩,(R u109 Z1925 109),(R u128 (R u124 Z3083 124) 128),Z4868⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5819 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z2100 u112 112) u120 120),Z3672,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5236,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 (R u88 Z1241 88) 96),(R u113 Z2515 113),Z4220⟩,⟨⟨Z309,(R (R Z5425 u23 23) u87 87),Z309,Z309⟩,(R u49 (R u1 Z1697 1) 49),(R Z2783 u120 120),(R (R Z4737 u23 23) u87 87)⟩,⟨⟨(R u43 Z530 43),(R (R (R (R Z5580 u23 23) u87 87) u112 112) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1985,(R (R Z3182 u30 30) u64 64),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩,⟨⟨Z933,(R (R Z6774 u16 16) u80 80),Z933,Z933⟩,(R u43 Z2223 43),Z3762,(R Z5080 u78 78)⟩⟩,⟨⟨⟨Z174,(R Z5267 u127 127),Z174,Z174⟩,Z1307,(R u113 Z2552 113),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z357,(R (R Z5499 u112 112) u120 120),Z357,Z357⟩,Z1782,(R (R Z2864 u24 24) u64 64),Z4775⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5655,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z2032,Z3454,Z4954⟩,⟨⟨(R u28 Z991 28),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R u28 Z991 28),(R u28 Z991 28)⟩,(R u43 Z2251 43),Z3843,(R Z5115 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5194 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z4004⟩,⟨⟨(R u65 Z221 65),(R (R Z5313 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u28 Z1362 28),Z2647,Z4484⟩,⟨⟨Z460,(R (R (R Z5531 u23 23) u87 87) u127 127),Z460,Z460⟩,Z1875,(R u124 Z2988 124),(R (R (R Z4825 u23 23) u87 87) u127 127)⟩,⟨⟨(R u31 Z741 31),(R (R Z5752 u126 126) u127 127),(R u31 Z741 31),(R u31 Z741 31)⟩,Z2063,Z3582,Z4994⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5222 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1122 88),(R (R Z7534 u30 30) u94 94),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z4156 u78 78)⟩,⟨⟨Z270,(R Z5358 u112 112),Z270,Z270⟩,(R Z1491 u30 30),(R u113 Z2714 113),(R Z4686 u126 126)⟩,⟨⟨Z505,(R (R (R Z5562 u23 23) u87 87) u120 120),Z505,Z505⟩,Z1962,Z3105,Z4876⟩,⟨⟨Z904,(R (R Z5843 u112 112) u120 120),Z904,Z904⟩,(R Z2177 u41 41),Z3684,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5245 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1276,(R u113 Z2521 113),(R Z4240 u120 120)⟩,⟨⟨Z333,(R (R (R Z5430 u23 23) u87 87) u127 127),Z333,Z333⟩,Z1731,Z2789,Z4744⟩,⟨⟨(R u107 Z547 107),Z5587,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1991,Z3322,Z4922⟩,⟨⟨(R Z958 u23 23),(R (R Z6850 u30 30) u94 94),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u107 Z2229 107),Z3773,(R (R (R Z5088 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z181,(R Z5284 u127 127),Z181,Z181⟩,Z1315,(R u113 Z2556 113),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5512 u23 23) u87 87),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u107 Z1818 107),(R u113 Z2928 113),(R Z4780 u120 120)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5679 u127 127),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R Z2047 u111 111),Z3460,(R (R Z4966 u23 23) u87 87)⟩,⟨⟨(R u28 Z998 28),(R (R Z7193 u30 30) u94 94),(R u28 Z998 28),(R u28 Z998 28)⟩,(R u124 (R u107 Z2276 107) 124),Z3866,(R Z5130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5203 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u45 Z2333 45),(R Z4032 u112 112)⟩,⟨⟨(R u65 Z231 65),(R (R Z5331 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1408 u92 92) u95 95),(R Z2654 u60 60),(R Z4512 u127 127)⟩,⟨⟨Z471,(R (R Z5536 u23 23) u87 87),Z471,Z471⟩,Z1886,(R u43 Z3016 43),Z4841⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z5795 u127 127),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,Z2067,Z3620,Z5003⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5227 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R (R Z7701 u30 30) u94 94),Z1128,Z1128⟩,(R u113 Z2506 113),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R Z294 u78 78),(R (R Z5410 u112 112) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,(R (R Z1514 u94 94) u95 95),Z2734,(R (R Z4702 u112 112) u126 126)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5570 u23 23) u87 87) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1967,(R u45 Z3115 45),(R Z4885 u120 120)⟩,⟨⟨Z921,(R (R Z5859 u120 120) u127 127),Z921,Z921⟩,(R Z2203 u105 105),Z3719,(R (R Z5053 u120 120) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5253 u112 112),Z141,Z141⟩,Z1286,(R u49 Z2528 49),(R Z4312 u127 127)⟩,⟨⟨(R Z347 u87 87),(R Z5453 u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1756,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4755 u78 78)⟩,⟨⟨(R u107 Z556 107),(R Z5604 u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1995,Z3357,Z4928⟩,⟨⟨Z971,(R (R Z6937 u30 30) u94 94),Z971,Z971⟩,(R u107 Z2240 107),Z3799,(R (R (R Z5104 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z186,(R Z5291 u127 127),Z186,Z186⟩,(R u28 Z1322 28),(R u49 Z2579 49),(R (R Z4397 u23 23) u87 87)⟩,⟨⟨Z386,(R (R (R Z5516 u23 23) u87 87) u112 112),Z386,Z386⟩,Z1833,Z2946,Z4787⟩,⟨⟨(R u109 Z657 109),(R Z5697 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2051,Z3489,(R (R Z4971 u23 23) u87 87)⟩,⟨⟨Z1005,(R (R Z7300 u16 16) u80 80),Z1005,Z1005⟩,(R u45 Z2300 45),Z3875,(R Z5159 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5182 u78 78) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1021 88),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3880⟩,⟨⟨Z191,(R Z5301 u126 126),Z191,Z191⟩,Z1353,(R u113 Z2605 113),(R (R (R Z4408 u23 23) u87 87) u120 120)⟩,⟨⟨(R Z401 u80 80),(R (R Z5523 u23 23) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1856,(R Z2970 u60 60),(R (R Z4815 u23 23) u87 87)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5731 u127 127),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z2056,Z3500,(R (R (R Z4977 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5209,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1090 u87 87),(R (R Z7402 u30 30) u94 94),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u45 Z2339 45),(R Z4108 u120 120)⟩,⟨⟨Z247,(R (R (R Z5336 u23 23) u87 87) u120 120),Z247,Z247⟩,(R u28 Z1416 28),(R Z2677 u120 120),(R Z4606 u120 120)⟩,⟨⟨Z478,(R (R Z5551 u23 23) u87 87),Z478,Z478⟩,Z1913,(R u107 Z3041 107),(R Z4855 u120 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5813 u120 120) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2082,Z3654,Z5022⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5233 u23 23) u87 87) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R Z7788 u30 30) u94 94),Z1140,Z1140⟩,(R u113 Z2511 113),Z4208⟩,⟨⟨Z300,(R (R Z5422 u23 23) u87 87),Z300,Z300⟩,(R u31 Z1588 31),Z2750,(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R u43 Z521 43),(R (R (R Z5576 u23 23) u87 87) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1982,(R Z3179 u64 64),(R (R Z4900 u120 120) u127 127)⟩,⟨⟨Z930,(R (R (R Z5871 u120 120) u126 126) u127 127),Z930,Z930⟩,(R u43 Z2213 43),Z3759,(R (R Z5069 u78 78) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z5263 u112 112),Z164,Z164⟩,Z1304,(R u113 Z2549 113),(R (R Z4369 u23 23) u87 87)⟩,⟨⟨(R Z352 u87 87),(R Z5483 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1775,Z2843,Z4771⟩,⟨⟨(R u28 Z579 28),(R (R Z5649 u120 120) u127 127),(R u28 Z579 28),(R u28 Z579 28)⟩,(R Z2018 u47 47),Z3434,(R (R Z4938 u23 23) u87 87)⟩,⟨⟨Z986,(R (R Z7005 u30 30) u94 94),Z986,Z986⟩,(R u43 Z2246 43),Z3830,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5188 u78 78) u120 120) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1028 88),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u109 Z2325 109),Z3886⟩,⟨⟨(R u1 Z200 1),(R (R Z5308 u120 120) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1359 u92 92) u94 94),(R u113 Z2617 113),(R (R (R Z4420 u23 23) u87 87) u127 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5527 u23 23) u87 87) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1863,Z2982,(R (R (R Z4821 u23 23) u87 87) u112 112)⟩,⟨⟨(R Z696 u30 30),(R (R Z5746 u112 112) u127 127),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2060,Z3519,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5214,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R (R Z7456 u30 30) u94 94),Z1102,Z1102⟩,(R (R Z2457 u16 16) u47 47),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z262,Z5354,Z262,Z262⟩,(R (R (R u28 Z1438 28) u32 32) u60 60),(R u113 Z2708 113),(R Z4646 u127 127)⟩,⟨⟨Z499,(R (R (R Z5558 u23 23) u87 87) u127 127),Z499,Z499⟩,(R u109 Z1931 109),(R u128 (R u124 Z3089 124) 128),Z4869⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5828 u112 112) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z2101 u112 112) u120 120),Z3675,Z5029⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5238,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 (R u88 Z1244 88) 96),(R u113 Z2516 113),Z4232⟩,⟨⟨Z328,(R (R (R Z5426 u23 23) u87 87) u112 112),Z328,Z328⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z2784 u120 120) u126 126),Z4739⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z5582 u23 23) u87 87) u120 120) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1986,(R (R Z3184 u30 30) u64 64),(R Z4912 u78 78)⟩,⟨⟨Z934,(R (R Z6775 u16 16) u80 80),Z934,Z934⟩,(R u43 Z2224 43),Z3763,(R (R Z5083 u78 78) u112 112)⟩⟩,⟨⟨⟨Z175,Z5279,Z175,Z175⟩,(R u28 Z1309 28),(R u113 Z2553 113),(R (R Z4377 u23 23) u87 87)⟩,⟨⟨Z366,(R (R Z5505 u120 120) u127 127),Z366,Z366⟩,Z1784,(R (R Z2865 u24 24) u64 64),Z4776⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5656,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R Z2043 u111 111),Z3455,Z4955⟩,⟨⟨Z992,(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),Z992,Z992⟩,(R u107 Z2270 107),Z3847,(R (R Z5122 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5199,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z1042,Z1042⟩,(R u45 Z2330 45),Z4006⟩,⟨⟨(R u65 Z225 65),(R (R Z5327 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u31 (R u28 Z1365 28) 31),(R Z2649 u60 60),Z4490⟩,⟨⟨Z465,(R (R Z5533 u23 23) u87 87),Z465,Z465⟩,Z1877,Z2992,Z4827⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5789,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z2064,Z3585,Z4995⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5223 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1124 88),Z7553,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u49 Z2490 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z277,(R Z5361 u126 126),Z277,Z277⟩,Z1509,(R u113 Z2720 113),(R Z4688 u126 126)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5565 u23 23) u87 87) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1964,(R u45 Z3108 45),(R Z4878 u112 112)⟩,⟨⟨Z906,(R (R Z5849 u120 120) u127 127),Z906,Z906⟩,(R Z2178 u41 41),Z3708,(R Z5038 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5246 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1281,(R u49 Z2523 49),(R Z4248 u126 126)⟩,⟨⟨Z335,Z5432,Z335,Z335⟩,Z1742,Z2792,(R Z4747 u120 120)⟩,⟨⟨(R u107 Z548 107),Z5591,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1992,Z3324,(R (R Z4923 u23 23) u87 87)⟩,⟨⟨(R Z959 u23 23),(R (R Z6851 u30 30) u94 94),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u107 Z2230 107),Z3784,(R (R Z5101 u78 78) u127 127)⟩⟩,⟨⟨⟨Z182,(R Z5287 u112 112),Z182,Z182⟩,Z1316,(R u113 Z2557 113),(R (R Z4390 u23 23) u87 87)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5513 u23 23) u87 87),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u107 Z1819 107),(R u113 Z2934 113),(R Z4782 u126 126)⟩,⟨⟨Z618,Z5680,Z618,Z618⟩,(R Z2048 u111 111),Z3464,(R (R Z4967 u23 23) u87 87)⟩,⟨⟨Z999,(R (R Z7263 u30 30) u94 94),Z999,Z999⟩,(R u107 Z2277 107),Z3868,(R (R Z5137 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5204 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z7380 u16 16) u80 80),Z1076,Z1076⟩,(R u45 Z2335 45),(R Z4046 u127 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5332 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1409 u92 92) u95 95),(R u124 Z2662 124),(R Z4549 u127 127)⟩,⟨⟨Z472,(R (R (R Z5537 u23 23) u87 87) u112 112),Z472,Z472⟩,Z1887,(R u43 Z3018 43),(R Z4844 u112 112)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z5797 u112 112),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,Z2068,Z3633,Z5004⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5228 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,(R (R Z7782 u30 30) u94 94),Z1131,Z1131⟩,(R u113 Z2507 113),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨Z296,(R (R Z5417 u126 126) u127 127),Z296,Z296⟩,(R (R Z1515 u94 94) u95 95),Z2736,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5571 u23 23) u87 87) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1969,(R u45 Z3121 45),(R (R Z4894 u112 112) u120 120)⟩,⟨⟨Z923,(R (R Z5862 u126 126) u127 127),Z923,Z923⟩,(R Z2204 u105 105),Z3733,(R (R Z5056 u126 126) u127 127)⟩⟩,⟨⟨⟨Z158,(R Z5256 u126 126),Z158,Z158⟩,Z1287,(R u49 Z2529 49),(R (R Z4314 u23 23) u87 87)⟩,⟨⟨Z348,Z5455,Z348,Z348⟩,Z1768,(R (R Z2836 u87 87) u120 120),(R Z4761 u78 78)⟩,⟨⟨(R u107 Z557 107),(R Z5607 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1996,Z3372,Z4929⟩,⟨⟨Z982,(R (R Z6962 u30 30) u94 94),Z982,Z982⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3800,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z187,Z5292,Z187,Z187⟩,(R u28 Z1323 28),(R u49 Z2588 49),(R (R Z4398 u23 23) u87 87)⟩,⟨⟨(R u88 Z389 88),(R (R (R Z5517 u23 23) u87 87) u120 120),(R u88 Z389 88),(R u88 Z389 88)⟩,Z1837,Z2953,(R (R Z4799 u23 23) u87 87)⟩,⟨⟨(R u109 Z659 109),(R (R Z5700 u112 112) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2052,Z3493,(R (R Z4972 u23 23) u87 87)⟩,⟨⟨(R u28 Z1009 28),(R (R Z7301 u16 16) u80 80),(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u45 Z2301 45),Z3876,(R (R Z5168 u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17025 ok17025)
