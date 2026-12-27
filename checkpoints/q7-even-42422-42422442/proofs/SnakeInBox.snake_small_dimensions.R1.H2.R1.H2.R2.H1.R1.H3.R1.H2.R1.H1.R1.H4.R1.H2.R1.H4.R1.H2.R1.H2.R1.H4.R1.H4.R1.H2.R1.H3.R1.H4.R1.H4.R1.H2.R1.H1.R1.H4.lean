import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s12526 : Store4 := (node (node (node (node (node (lf 548869) (lf 13893181639) (lf 14020102025499227619420) (lf 95661404307496)) (node (lf 663567) (lf 132506252353741) (lf 3375425) (lf 1117004865827602496)) (node (lf 57728185999397) (lf 1843297) (lf 107212987154456) (lf 6789167505832317108232)) (node (lf 2007225) (lf 7584194637) (lf 123151745237016) (lf 2007225))) (node (node (lf 1351813) (lf 13893214411) (lf 70927023743073) (lf 8264961095818015064110)) (node (lf 3825410057) (lf 974919) (lf 3457359) (lf 123153624596544)) (node (lf 164933992316970) (lf 1925315) (lf 131952334995520) (lf 9445615746041636225032)) (node (lf 31339772715033) (lf 1080995317645164718) (lf 1080973869248479256) (lf 31339772715033))) (node (node (lf 4899282953) (lf 100949364644900102929432590) (lf 3187075) (lf 927841584031465526)) (node (lf 303139) (lf 8120967257) (lf 3195235) (lf 1008922873220038740)) (node (lf 105015105872015) (lf 16443547845) (lf 109955994943512) (lf 828759092217905172)) (node (lf 34638576148527) (lf 68727329415253) (lf 1008922871206674456) (lf 34638576148527))) (node (node (lf 5301723147) (lf 62127843418185) (lf 3244331) (lf 8456241210)) (node (lf 88859811084653856798556166) (lf 1007643) (lf 3449251) (lf 1044951123838697520)) (node (lf 62126769446953) (lf 136905372803273) (lf 100059450884120) (lf 8707718980185845383210)) (node (lf 1663171) (lf 136905775456441) (lf 900806791724859422) (lf 1663171)))) (node (node (node (lf 1106053) (lf 57729796874249) (lf 115457138711704186634747998) (lf 100064014286888)) (node (lf 3422724115) (lf 1745107) (lf 3293509) (lf 1008919572671742016)) (node (lf 3959808043) (lf 140752589668568) (lf 123158389325848) (lf 7674638242969750470664)) (node (lf 31339772796967) (lf 130307833233612) (lf 8456192024) (lf 31339772796967))) (node (node (lf 2617319431) (lf 12249052440094493458500) (lf 70926889590881) (lf 1008901980485582894)) (node (lf 86441664369572064459407374) (lf 2023641) (lf 3473749) (lf 131949851967552)) (node (lf 97318524510375) (lf 7047258149) (lf 86865311154200) (lf 9002947931467330224136)) (node (lf 11511308769138242289688) (lf 111225898279995991730552880) (lf 954875276826345496) (lf 11511308769138242289688))) (node (node (lf 13422895236) (lf 8781650092566125265038) (lf 3514795) (lf 100064014368822)) (node (lf 1368227) (lf 8120901657) (lf 3244399) (lf 1117015861212676192)) (node (lf 4362477615) (lf 7449944167) (lf 131948911853592) (lf 7674593222366639472676)) (node (lf 69823216705567) (lf 16712114389) (lf 116556688949272) (lf 69823216705567))) (node (node (lf 96217938911371) (lf 62128917192777) (lf 3522861) (lf 131949851967546)) (node (lf 1035927981531652258) (lf 6510321741) (lf 3391869) (lf 936823494652624904)) (node (lf 1966257) (lf 1117024664621449416) (lf 927841584031383576) (lf 8707691961886615994416)) (node (lf 97926681115941660810297348) (lf 9445854497302812360920) (lf 954849988058759198) (lf 97926681115941660810297348)))) (node (node (node (lf 1597575) (lf 114912455598217) (lf 2105473) (lf 113254932676648)) (node (lf 3691192343) (lf 64327135043605) (lf 3490121) (lf 113258154016832)) (node (lf 95668988559498) (lf 942183) (lf 136352529055768) (lf 9445525674049088651272)) (node (lf 93696104730989123407757334) (lf 69826572574767) (lf 116553870213144) (lf 93696104730989123407757334))) (node (node (lf 11208351879) (lf 15906480331) (lf 70926889394241) (lf 95665967857710)) (node (lf 999903581552427150) (lf 2023575) (lf 3490135) (lf 1008916276016054344)) (node (lf 105015240155303) (lf 6778560549) (lf 927828389891653656) (lf 7674593210272011567118)) (node (lf 11585104751532957909018) (lf 141303419363505) (lf 112158508154904) (lf 11585104751532957909018))) (node (node (lf 1171595) (lf 62127843434573) (lf 3195173) (lf 109955995140154)) (node (lf 2751766533) (lf 15101272265) (lf 3457393) (lf 1117024657439916144)) (node (lf 4362477615) (lf 16577781927) (lf 918829986595848216) (lf 8560081973902582349860)) (node (lf 105015642808479) (lf 8523800631) (lf 123153758814232) (lf 105015642808479))) (node (node (lf 113810124955783) (lf 114912858317001) (lf 3227955) (lf 1008916274136809536)) (node (lf 31338833174565) (lf 8389369933) (lf 3506557) (lf 6789140484234552836104)) (node (lf 11289920815357227327522) (lf 15906726091) (lf 1116992771199516696) (lf 8781587024572645507120)) (node (lf 8412670172896167502018) (lf 9445854497302006923448) (lf 954849988058808350) (lf 8412670172896167502018)))) (node (node (node (lf 4630683653) (lf 8560262142083443753096) (lf 70927023841345) (lf 136347495432232)) (node (lf 12282224791) (lf 1098997070630109380) (lf 3539277) (lf 116556554731584)) (node (lf 3288686629) (lf 1925349) (lf 123151745286179) (lf 7674701293364533772296)) (node (lf 1515577) (lf 110621361578709332567834670) (lf 8322023448) (lf 1515577))) (node (node (lf 4899020807) (lf 1062963875027697860) (lf 141303956250849) (lf 1008901982499110958)) (node (lf 794655) (lf 5973385289) (lf 3375457) (lf 1008918475039309900)) (node (lf 131404458762415) (lf 15638241445) (lf 1116979577059786776) (lf 8707655914397899292686)) (node (lf 69823350956091) (lf 141303419314353) (lf 1080977167783411736) (lf 69823350956091))) (node (node (lf 1679499) (lf 5436465225) (lf 3211559) (lf 123151745286202)) (node (lf 1368103) (lf 1007709) (lf 3252619) (lf 950373879711924232)) (node (lf 532529) (lf 62129453998121) (lf 1080959575597105176) (lf 8560081975002093977638)) (node (lf 8657575993) (lf 66528306077753) (lf 136347764326424) (lf 8657575993))) (node (node (lf 927837190347636870) (lf 132505178595529) (lf 3522871) (lf 109959619084352)) (node (lf 57727649128487) (lf 778271) (lf 3441023) (lf 6789149491433807593480)) (node (lf 1515699) (lf 1941613) (lf 109955995090968) (lf 8707908152260916215888)) (node (lf 1630279) (lf 8523833403) (lf 86869740617758) (lf 1630279))))) (node (node (node (node (lf 90119) (lf 1646665) (lf 14020102025499227553884) (lf 1008901980485435432)) (node (lf 401417) (lf 132506252353737) (lf 3522881) (lf 112158508154944)) (node (lf 57727112224777) (lf 106390194929471084095537232) (lf 10939269144) (lf 7674611221371986198536)) (node (lf 2007205) (lf 8389501005) (lf 131948912001048) (lf 2007205))) (node (node (lf 1613957) (lf 13893197963) (lf 70927023743041) (lf 1008901980485533742)) (node (lf 3959676955) (lf 974871) (lf 3490127) (lf 123153758814272)) (node (lf 1433647) (lf 1925283) (lf 131954482479168) (lf 8560226073697495678984)) (node (lf 66524279136281) (lf 1974385) (lf 1117002666804314136) (lf 66524279136281))) (node (node (lf 109960357789828) (lf 8781650092566125297862) (lf 3195139) (lf 1008906378532094006)) (node (lf 319523) (lf 6510288921) (lf 3228003) (lf 116556689277012)) (node (lf 131404458745999) (lf 16443547813) (lf 112155286634520) (lf 1153018270220419092)) (node (lf 34638576148511) (lf 68727597867093) (lf 1080980466318344216) (lf 34638576148511))) (node (node (lf 3154370575) (lf 5436448841) (lf 3260715) (lf 1117015860944044090)) (node (lf 88859811120682653817520134) (lf 104576584825608356753915930) (lf 3187075) (lf 7674485120582419595272)) (node (lf 7583834161) (lf 9150666052579048063176) (lf 100059853537304) (lf 9445588743135569625130)) (node (lf 1613893) (lf 136905641238713) (lf 783713200876404766) (lf 1613893)))) (node (node (node (lf 1138821) (lf 99135754527527676485877828) (lf 115457138711704186634616894) (lf 8456192040)) (node (lf 115460667523219) (lf 1728707) (lf 3408201) (lf 1080977167783411776)) (node (lf 3959775243) (lf 140752589668560) (lf 136347495194648) (lf 8560081958509419560968)) (node (lf 31339772796951) (lf 131957302001868) (lf 109955995140120) (lf 31339772796951))) (node (node (lf 2617368583) (lf 12249124497688531386436) (lf 70926889590849) (lf 1080959575597252654)) (node (lf 122056462221454) (lf 1777815) (lf 3490133) (lf 136347764326464)) (node (lf 105015240155307) (lf 7315693605) (lf 86865713807384) (lf 9445669789237164769288)) (node (lf 16711622839) (lf 111225898279994892218925104) (lf 1008918473160097816) (lf 16711622839))) (node (node (lf 1138699) (lf 8781650092016033906830) (lf 3457291) (lf 9150593966940080570422)) (node (lf 1400995) (lf 15101272277) (lf 3285391) (lf 1117015861346893920)) (node (lf 401455) (lf 7047274535) (lf 8456044568) (lf 8560036937906308562980)) (node (lf 69823216672815) (lf 1117027414004498644) (lf 1080987063388209176) (lf 69823216672815))) (node (node (lf 113810124955787) (lf 6510223433) (lf 3457327) (lf 918844280247222336)) (node (lf 1035923583015338118) (lf 8389402717) (lf 3416479) (lf 1062924286098046984)) (node (lf 1466419) (lf 1925227) (lf 954863182198259736) (lf 8707718983484380266544)) (node (lf 97926681115943859833552900) (lf 9445854497302812360888) (lf 900806791725056030) (lf 97926681115943859833552900)))) (node (node (node (lf 7158066364012550996100) (lf 8560262142083443769540) (lf 70927023841401) (lf 116553870213160)) (node (lf 10671546515) (lf 102762974726248130400632900) (lf 3375437) (lf 1008922871206674496)) (node (lf 128654538793122) (lf 876611) (lf 10939777048) (lf 7674647250169005228040)) (node (lf 105015642841255) (lf 62129856700463) (lf 123151745286168) (lf 105015642841255))) (node (node (lf 11208417415) (lf 14027432133) (lf 70926621089857) (lf 8855446057362144362542)) (node (lf 253977) (lf 9076798002143725928598) (lf 3359067) (lf 1008916276150272072)) (node (lf 97318524477583) (lf 15906709733) (lf 954849988058529816) (lf 8560036925811680657422)) (node (lf 1564735) (lf 132507057856689) (lf 112158642372632) (lf 1564735))) (node (node (lf 1400971) (lf 5436465229) (lf 3227941) (lf 112155286831162)) (node (lf 6778331173) (lf 16711950553) (lf 3482023) (lf 131949852065904)) (node (lf 62126769446959) (lf 15503777959) (lf 927837185984806936) (lf 8707718976887310499876)) (node (lf 12819284142) (lf 16712130743) (lf 1117024657037197336) (lf 12819284142))) (node (node (lf 113811198697607) (lf 123709085573325) (lf 3277107) (lf 1080973869248479296)) (node (lf 22542605918217) (lf 794719) (lf 3359103) (lf 7674584199774221926408)) (node (lf 11289920813158002606098) (lf 15906726059) (lf 100063880069144) (lf 9445777897618454413360)) (node (lf 7822338331541218279556) (lf 9445854496202495295672) (lf 1008893184392560670) (lf 7822338331541218279556)))) (node (node (node (lf 4630814725) (lf 1663051) (lf 70927023808625) (lf 8322023464)) (node (lf 31337759301653) (lf 118761551708356) (lf 3359055) (lf 116556688949312)) (node (lf 7315267627) (lf 1925351) (lf 123156241842240) (lf 7674728314962298044424)) (node (lf 35737953558569) (lf 132507191861423) (lf 8456241176) (lf 35737953558569))) (node (node (lf 4899020805) (lf 100949364644900102929465414) (lf 17249009904) (lf 100059853570102)) (node (lf 532505) (lf 8120901717) (lf 3408225) (lf 1008918475173527628)) (node (lf 131403519221903) (lf 16443613413) (lf 86869740339224) (lf 8707800029585975410702)) (node (lf 69823350956087) (lf 141303419117745) (lf 1117005965339246616) (lf 69823350956087))) (node (node (lf 1679493) (lf 62128917192783) (lf 3227943) (lf 131948912050234)) (node (lf 30239724216359) (lf 680011) (lf 3375481) (lf 1004417075240370184)) (node (lf 7583834161) (lf 66527500509225) (lf 1116988373152940056) (lf 8560226090190170095654)) (node (lf 11806492703664705568816) (lf 113643749955258445950943320) (lf 136347898544152) (lf 11806492703664705568816))) (node (node (lf 122889) (lf 132506252353743) (lf 3211577) (lf 954875276826345536)) (node (lf 57727112241161) (lf 1843423) (lf 3473791) (lf 7674593206973476683784)) (node (lf 1466533) (lf 8389501035) (lf 112155286781976) (lf 1466533)) (node (lf 5302198343) (lf 16846307562) (lf 86869874835486) (lf 5302198343))))) (node (node (node (node (lf 548883) (lf 57729796874309) (lf 14020102025498824900700) (lf 95665967710248)) (node (lf 663561) (lf 1080978823360118984) (lf 3547567) (lf 112158642372672)) (node (lf 57727649128457) (lf 1153045214564909264) (lf 13086752792) (lf 6789194527430081380360)) (node (lf 1499191) (lf 131957302051044) (lf 136347495383064) (lf 1499191))) (node (node (lf 13221798021) (lf 1679437) (lf 70927023611969) (lf 927837185984954414)) (node (lf 3959644171) (lf 103367511432038938879508502) (lf 3391829) (lf 1117024657037197376)) (node (lf 25841409253391) (lf 1990851) (lf 10939760704) (lf 8707800026287440527368)) (node (lf 66524816023577) (lf 111225898279995991999184944) (lf 109959484866584) (lf 66524816023577))) (node (node (lf 109960357789828) (lf 8191291231262545068174) (lf 3293443) (lf 1080963973643763766)) (node (lf 352291) (lf 8120901705) (lf 3309923) (lf 1080987064193646688)) (node (lf 8781505959783715651750) (lf 15369543845) (lf 116553870016536) (lf 1062950674377408532)) (node (lf 69823216705591) (lf 68727329300565) (lf 1117009263874179096) (lf 69823216705591))) (node (node (lf 5301854223) (lf 62128917192781) (lf 3391789) (lf 123153624596538)) (node (lf 88859811120685952352403462) (lf 137453853360330) (lf 3219847) (lf 8559928836122088685576)) (node (lf 1450158) (lf 1117024664621465828) (lf 900819985864507416) (lf 9445615764733333897258)) (node (lf 46734412161093) (lf 141303956185273) (lf 819741997895434270) (lf 46734412161093)))) (node (node (node (lf 1138823) (lf 99135164195684672269221896) (lf 115457138711704186097745982) (lf 109955995140136)) (node (lf 46730922074131) (lf 1728659) (lf 3424585) (lf 1117005965339246656)) (node (lf 7181131819) (lf 1153045214564909264) (lf 136350381572120) (lf 8707655911099364409352)) (node (lf 34638307680295) (lf 1957999) (lf 112155286831128) (lf 34638307680295))) (node (node (lf 9597689991) (lf 12249124504285802504266) (lf 70926889525345) (lf 1116988373153087534)) (node (lf 122058542669974) (lf 1728663) (lf 3408215) (lf 136347898544192)) (node (lf 97318524510351) (lf 7852564549) (lf 900806791724777496) (lf 7674584203072756809742)) (node (lf 34638576115755) (lf 132507192107185) (lf 1080976068271767576) (lf 34638576115755))) (node (node (lf 2885804043) (lf 1712209) (lf 3473695) (lf 1008906380411404342)) (node (lf 1466531) (lf 14564368585) (lf 3375473) (lf 123153759043680)) (node (lf 7583703087) (lf 7449927719) (lf 95661806960664) (lf 7010528450110397169700)) (node (lf 69823216672799) (lf 8523817079) (lf 1117015860944044056) (lf 69823216672799))) (node (node (lf 113811198697611) (lf 7583965257) (lf 3162419) (lf 927851479636181056)) (node (lf 1035927981061849222) (lf 6241820749) (lf 3441021) (lf 6125057697579801018376)) (node (lf 32439284424723) (lf 7449960491) (lf 1008906378532012056) (lf 7674728336952530599984)) (node (lf 117111747322053) (lf 9445854497302812229816) (lf 918821190502973470) (lf 117111747322053)))) (node (node (node (lf 2483101701) (lf 8560226109437932765320) (lf 70927023841393) (lf 123151745286184)) (node (lf 12282159251) (lf 102762089264516544363790356) (lf 3391821) (lf 1080980466318344256)) (node (lf 1053937981793255562) (lf 106994141370981130044981282) (lf 89620801388574) (lf 7674674271766769500168)) (node (lf 9076653869361651925142) (lf 69826438291535) (lf 131948912050200) (lf 9076653869361651925142))) (node (node (lf 13356032135) (lf 15906513101) (lf 70926620958785) (lf 9150593962542034059310)) (node (lf 4362330137) (lf 1777753) (lf 3490139) (lf 1117002667073142856)) (node (lf 131403519221927) (lf 16443580645) (lf 1008893184392282136) (lf 7674611224670521081870)) (node (lf 35738356244535) (lf 141303419347121) (lf 954876376337989656) (lf 35738356244535))) (node (node (lf 11476787339) (lf 53331750412361) (lf 3309861) (lf 113254932676666)) (node (lf 10773348921001831055364) (lf 16711885001) (lf 3506545) (lf 136347898577016)) (node (lf 401449) (lf 1908841) (lf 954858784151683096) (lf 8560226089090658467876)) (node (lf 12819284126) (lf 2039929) (lf 131949717749784) (lf 12819284126))) (node (node (lf 113811198828687) (lf 132505178595533) (lf 3359031) (lf 1117002666804314176)) (node (lf 57727112241189) (lf 778319) (lf 3383707) (lf 8560027915313891016712)) (node (lf 11289920815357025861650) (lf 16846250155) (lf 100064014286872) (lf 9445831940813982957616)) (node (lf 8412634141899923931268) (lf 8523849851) (lf 1080950779504230430) (lf 8412634141899923931268)))) (node (node (node (lf 1122437) (lf 5302231115) (lf 70927023808609) (lf 8456241192)) (node (lf 1677893641) (lf 134154915848402) (lf 3408207) (lf 1080987063388209216)) (node (lf 7315218469) (lf 1990887) (lf 123151745310784) (lf 8707745983091911983112)) (node (lf 35737953558553) (lf 1080995317913796814) (lf 954873077803057176) (lf 35737953558553))) (node (node (lf 2751668233) (lf 100948774286038799349235726) (lf 17248944352) (lf 1008906378532044854)) (node (lf 794649) (lf 5973385241) (lf 3490145) (lf 112158642765900)) (node (lf 105015105904807) (lf 15906676933) (lf 86869874556952) (lf 8781587005880947834894)) (node (lf 69823350956079) (lf 7852679219) (lf 113258019799064) (lf 69823350956079))) (node (node (lf 13691338884) (lf 6510223439) (lf 3260711) (lf 136347495432250)) (node (lf 88858040197222780681601030) (lf 1007691) (lf 3408249) (lf 950356289404665892)) (node (lf 925745) (lf 136905372803303) (lf 95665833492504) (lf 7010555475006696325162)) (node (lf 565315) (lf 113643749955258445950812216) (lf 8456732696) (lf 565315))) (node (node (lf 3288457225) (lf 123709085556937) (lf 3391803) (lf 1008918473160097856)) (node (lf 26940786647049) (lf 1827023) (lf 3506559) (lf 8560036922513145774088)) (node (lf 2007219) (lf 68727060930637) (lf 113254932627480) (lf 2007219)) (node (lf 6912860231) (lf 114852675792889672658419804) (lf 1008893186271871006) (lf 6912860231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 57729259970569) (lf 70927023726655) (lf 100059450884136)) (node (lf 1204243) (lf 696403) (lf 3178821) (lf 954876376337989696)) (node (lf 57728185999369) (lf 123709958062288) (lf 123156241842200) (lf 7231916385199915925512)) (node (lf 34638441930803) (lf 131957302051020) (lf 8321974296) (lf 34638441930803))) (node (node (lf 1105927) (lf 100344827939109294114947140) (lf 70926889590897) (lf 954858784151830574)) (node (lf 1302559) (lf 1777863) (lf 3424597) (lf 131949717749824)) (node (lf 91277957943850287122169870) (lf 1876069) (lf 86864103194648) (lf 8781587002582412951560)) (node (lf 66524279021593) (lf 111225898279995991998988336) (lf 109959619084312) (lf 66524279021593))) (node (node (lf 13422895238) (lf 8781650092566125297806) (lf 3326211) (lf 100063880151094)) (node (lf 1351843) (lf 5973286937) (lf 3342691) (lf 1080987064327864416)) (node (lf 3288719401) (lf 1892455) (lf 123151745089560) (lf 6494001601647080685604)) (node (lf 69823216705583) (lf 13724918087124272316500) (lf 116556554731544) (lf 69823216705583))) (node (node (lf 5301985295) (lf 7583965261) (lf 3457325) (lf 123153758814266)) (node (lf 819750800901554310) (lf 6510321749) (lf 3375485) (lf 8781289765007005958152)) (node (lf 16107577518) (lf 1117024664621465800) (lf 918834384642424856) (lf 8560226092389193351210)) (node (lf 97926681079912863791333380) (lf 136904835801273) (lf 86865714036766) (lf 97926681079912863791333380)))) (node (node (node (lf 1335431) (lf 99135754527527676485877768) (lf 115457138711701987074490430) (lf 112155286831144)) (node (lf 46730922074117) (lf 1744981) (lf 3457353) (lf 113258019799104)) (node (lf 90068884532267569981440010) (lf 876647) (lf 136347495456792) (lf 8781442887394336833544)) (node (lf 93696104730989123407855638) (lf 69826572574799) (lf 113254932676632) (lf 93696104730989123407855638))) (node (node (lf 13355786375) (lf 12249124504285802504260) (lf 70926889525313) (lf 95665833639982)) (node (lf 122058542669966) (lf 1630359) (lf 3424599) (lf 8456732736)) (node (lf 131403519221931) (lf 7852564517) (lf 918821190502694936) (lf 8560027918612425900046)) (node (lf 32439015923739) (lf 132507192074417) (lf 1117004865827602456) (lf 32439015923739))) (node (node (lf 9814001136677396004875) (lf 44535523156041) (lf 3178789) (lf 1008906380545622070)) (node (lf 1351717) (lf 16711885013) (lf 3441009) (lf 1117024657305698416)) (node (lf 35737416622121) (lf 15638257831) (lf 900815587817930776) (lf 7010555471708161441828)) (node (lf 69823216607263) (lf 8121147447) (lf 123153624596504) (lf 69823216607263))) (node (node (lf 96217938911367) (lf 7584096337) (lf 3195187) (lf 954873077803057216)) (node (lf 26940786663461) (lf 8389369941) (lf 3473789) (lf 6493992579054663139336)) (node (lf 11289668611578869858322) (lf 16846266603) (lf 1080963973643681816) (lf 9445615768031868780592)) (node (lf 117111747289221) (lf 9187586568371679461560) (lf 927828389891932190) (lf 117111747289221)))) (node (node (node (lf 2483200005) (lf 8560262138234951729288) (lf 70927023841377) (lf 131948912050216)) (node (lf 10671546503) (lf 102762974726248130400632852) (lf 3490125) (lf 1117009263874179136)) (node (lf 128654337392778) (lf 1892581) (lf 107212987432990) (lf 8707691939896383438856)) (node (lf 9076626847213796245654) (lf 69826438094895) (lf 136347495432216) (lf 9076626847213796245654))) (node (node (lf 1122313) (lf 15906480325) (lf 70926084087873) (lf 1008901982364893230)) (node (lf 532511) (lf 6510288981) (lf 3318163) (lf 109959619510344)) (node (lf 105015240155279) (lf 15638241477) (lf 1080950779503951896) (lf 8560054940210190172174)) (node (lf 35738356244527) (lf 132507057660081) (lf 1008919572671741976) (lf 35738356244527))) (node (node (lf 13624500363) (lf 62127843434569) (lf 3162407) (lf 116553870213178)) (node (lf 125355399856260) (lf 761931) (lf 3178869) (lf 950356287525617672)) (node (lf 7583703081) (lf 66528037642313) (lf 1008901980485435416) (lf 7010555472807673069606)) (node (lf 4362592313) (lf 70926621122617) (lf 131949851967512) (lf 4362592313))) (node (node (lf 783713206178758790) (lf 123709085573321) (lf 3424567) (lf 109959484866624)) (node (lf 26940786663433) (lf 1040479) (lf 3408255) (lf 6494001586253917896712)) (node (lf 12282388627) (lf 15772246187) (lf 4295442456) (lf 9002947964452679057476)) (node (lf 8412670170696942895236) (lf 8389615675) (lf 1116979577060065310) (lf 8412670170696942895236)))) (node (node (node (lf 13221568645) (lf 5302214667) (lf 70927023808577) (lf 1080987063388209192)) (node (lf 3825410069) (lf 134154714497220) (lf 3440975) (lf 1117015860944044096)) (node (lf 7315267621) (lf 1892515) (lf 123158389325888) (lf 9002893888271801679880)) (node (lf 66524816023607) (lf 1080995317913600174) (lf 1008916274136809496) (lf 66524816023607))) (node (node (lf 4899151881) (lf 100949364644900102929465358) (lf 3162371) (lf 918834384642506806)) (node (lf 794689) (lf 6510288969) (lf 3514795) (lf 1008922873085821012)) (node (lf 105015105904783) (lf 15906676901) (lf 4295295000) (lf 8707908115977032499214)) (node (lf 69823350956063) (lf 2007157) (lf 113258154016792) (lf 69823350956063))) (node (node (lf 1171471) (lf 7583965263) (lf 3326247) (lf 8322023482)) (node (lf 88859811120685952419553314) (lf 614427) (lf 3424633) (lf 950360688256548912)) (node (lf 4362477609) (lf 136905372803301) (lf 95665967710232) (lf 7674638261661448142890)) (node (lf 1614019) (lf 113643749955258445145505848) (lf 86865713889310) (lf 1614019))) (node (node (lf 5435940873) (lf 132505178579145) (lf 3350935) (lf 1080976068271767616)) (node (lf 57727649128485) (lf 1826975) (lf 3539327) (lf 6494019600652427411464)) (node (lf 1515685) (lf 8389533805) (lf 116553870163992) (lf 1515685)) (node (lf 5302181895) (lf 14020102025499227619436) (lf 819750793317302312) (lf 5302181895))))))
set_option maxRecDepth 524288 in
private def p12526 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe00b871300361ca41de80190de60cbc00087190246030436c86db004a1c0c00186fb019204d409980c50e4e1b8c026810f08c2136423884c302e205d40c28187000a1c5418a811d068e0d2439280ed0e460c5c01a803307c20f9c1594003804a1c0c00b871300361ca41de80190de6000438c8123018206340b8847309961174231804b0dc604ec393836d069a000a025c04d00560a3c0874025802e1c4c00d8729077a006437980010e32048c060812d025204bc37186fb0e4e0634015834d02e21e1c072401b80321bcc025802506521c8c195801b0e49012e1b5804b0e4e015c392833b075a0e12025c0170e26000438c80c50df60634187831306d6048c00c86f301820db438180cb025a05bc371802b01ca11642728443022e012c003808981121ba2062c129026a035c381402580021c6400b871300321bcc01280c7031a061c37d8715025204d4381872706921c8c1f183170189031e1a380010e32048c00b871300321bcc06080c70e4e04bc09a813b0e061bec37181ad069600ac0268723021e0cd41d7846109b2116c06e80f1022a0d92063c31100021c6409180170e26006437980c1069a1bec09481330e061b8c0d6804d021e118426c847102e1015e00c86f3025e031a012c0250e4a006437986d90db6047438180cb00ad031e08e8702804b000438c8123002e1c4c00c86f3018205bc19d801b0e46034438181ad004a1bec09986e3009a043c23084d908a6035408080c681ab006437980d381820352012c0010e32005c389801b0e4605bc09180190de603040c680f5004a037a068c0010e32048c00b871300321bcc060812d025204bc1b986e30df61c9c1c2802b031a03d41d183b501c61cac22d840709b213241cc4025804a035200dc3b306760e141b781eb0db21b6c118400381ca000c08740018246006437980c10002006c3818119023a034c3848725026204dc09c86fb0dc61c9c07880f5009a0db41a687150e460ecc068810f08c213642618181002e1c4c00c86f301821ca409583bd0629034600c86f300361c0c08e872502321c2400081310df603d439183b302721c9c1a6836d026e1b8c026802b01a6034409180170e2603040928729077a04ac18a84c708fe117c22380e502da001a095c33303ba1c6c11b838a824b000400c86f302621bec07880c783021c52000c0190de6000437d8131027a07a4384400180321bcc00d87030002031608e87248003006c38180170e26006437980c102321c2409b81390dc61c9c1b6834d024a115c22c84e309ca113c26080c50e520cbc1de80d500020c52062c0190de6030436c86db02de0cec06a8331018a08dc38d401b80321bcc065812b0e12047c0c44017802e064c3844017818e075c0bc8715019a0064379831b0e060474392817d002e1ca4228845509ca12dc23d848900361cac1eb87150ef607640d4431b80a61bd218cc00900b9006e36c86db076a07ac00d836f0461075e0eb80c782f21c5400c86f302021c8c0638725076605a20ebc71902f21c540eb877b0a7d005e00c86f3018205f439486e9065e005c06a431787660ccc1a78364818f006437981790e2a033407886fb00321bcc08e87030252031a147c30f01c9006e00c86f30e520cbc1c281eb067a0ccc112871b00361c8a012c025089d08c611882e483d304643814193819a00643798119023e1c0c0c4c72502f7014c1b3416f80321bcc00b86e8822b0f8c38a40e987d60aa41f940d786da1c9a063c0530221015e0298057022e0dd417240c580420e2200cc0c703d2006438480c706320cfc392811b0f0a1c0a013c0e701d2003408a402589c6115a010c36f06e20b9200cc18900421c6409880c7003207a2010c189018a0cb401040198dd20d0c394818906ee0ce410a802502fe1c5439183d9064e0c5c06b8703018a1c6c00c81dd018e03a4075802700621b8c026816f051e1c640c9871301120ef400383c709ae10fa0b7c1850dd20d0c394818906ee0ce410a802502fe1c5439183d9064e03140108719032605ba06bc0c701ad031606380c502f5045618d8114865b031c147817b8e06035e094817b02220c6400580d6851f06b4147417b8252044a010c6e906ee1c6c1a2872905220cb40bf8715018e008406b83390e460f64243817b02df1c4c1de816f078e11b426bc4e309ad121e0bf8715030e0a3a0b7c08902dd110606380d68313062439483458686031c0f441898df60624147c17b0e2507de09b8166804b0a3c148871b03be00941a281f686cf0dcc08b41e98042035a0c4c0c30dd205fc38a8089077a06240b9846d0882121c26b83770e360774196801905220f1c0f483d507b20f5c10187230e560ee41b3478788b21394237478580a6045a38fc2cd05391bd6095811086ef031c012834501ad015e1bb8057022d0e1e165830683d70e1c18c838a824b0314015812501c1079e213841308561aa200dc1dd003607ac0f386f5040a0a4437446f58e52081438f448f80ae0b921b4c4d3091d0d9e1b4831706cd05460b181510ab1091607c80ef0de9086617d827304420912071c34b01c5085610c82a704291e0e27584a4897713ac25d44a3843a08a2111c2230495112622484a28f030bec13b877f840209221d0c2fb04fa0c121cfc3a106360e7a1b1c33506c51df616481a307b91dee374809f0e29) (ReplayFast.packedGroup 6 0x102e1fb83f50cd101ce3a2809d0e2d01b6036824900e6004a0f6c1c703d910261fb83c8880f0e0c1164405817a16521ffc30509a90fee05985ea87e717e4059859883e31654066c0b30be903261c083a6808b03340648196803b0074022406d80da07c200dc1b900350fbe0ad81da80370f3417683c300350e7605b853a86470a9c14f431f81320744056414582b2076a065c31f0192032c191839d02890d9605b80bf0a690d2e178836485f306ec1a542f3883e0be2173c2e705e50fb61fa83ec87af0b241eb42f987f206e417c43bd871e0abc19e42f9879a0be2172c189075505b61e1816d052505d61e68175003109de1de84f0835b0b4413b829e81af0b2c06b41a985960a6a07ec3fb05c903d61ab81a881c303d40d680e10e9603f437e41ad81ea1c2c3a880f30eb106a612b81ad03520eaa179c2b705e50fb620c80c487d705741f342d987fe0b6420243e786fe0e9a1f1c6190c260f0c30d43e18d5a0e5c346405380a604421efc6d3084a1b121edc5f103ca17aa0e1c1c30bf50f660e4863a81cf00c4073438b80ca18921a5c1cd038a179a0e1c1c30cc10d1e21b8423085e1b32174c43508561b3215fc397067909561e6841b06710416209834681ff0afc12a82f281bf162c06f858c81f30fe41c540f581ea03fc07c81050dd903d6174810301ea1bda174c6ef01f61d1a16ec2cb03ad09161e68244859b0ba417942af85ba08ea002c2cd000901e60288078842f0aac1578216823f047c3a64093812602b204bc09706950f5e15d82c50b390d961fb837d080502a61b280a885c70b8c27843cb838204243b143c98706100a0f6c1ed05e50f1e14c8018877b012417943b384f60c1a068c0d109fd0ebe14083068263088c09881e883db07b425c43ad87860f72005c00b00850e861c8827886cb0d9412043998736091e13a82468717071c1b142918ede0a443a1406b80d602aa146c08905190e26249822c870f0f4415284f886830d040ef437380460a6a121c201048507ce01181f2816302c4034c06900de004a087c04106b6043a1b8c3d106890dbe193822e85fb0bdc04883d105fa13f419c4335866a13ea1b6c23b02560ce21b5c05f013202aa1b3c02d00850d4e21383f5079a0d4a1b2c12508990d8e1c8833c86a70e3c19c435185ba0ce2186c2cb06190cd6092823e863b0fd41e6833882ef0cd41b1831d0795025604a817680bb007402e800d00850cee19d83ee869f0904095833c869b112426a417383f605ca1a5c09300250d1e1e6834587ea0be21a1c2ab015505de0bb808a83eb0d040fa433f8442090a181c093011509161fc82f884170f6c150820a81ef087411d401f803e0a6a013c0cb004d038607b82448187030c070423d85ea08f214bc287052d0a4e143829285e70bcc18142f985ee102a054c2f901510cf617b840c86730bdc204424185ea090211dc2f5047508fe17a823e8667121423442e3897e0b8a17ec4bf05f90cc625f8490865f1394228404f89a6013a196c4d308cd0a9627082a48657138426f432789d6125218dc4eb08c90c2e27a830a862b131418a42e3896a0b8a185c4b305c50a9625782a485fb12c4152428d895a0a92027c44b009d045e179811681bf0b3406f427985ee103a111c3cf0ef9077613c81dc83e30bf411141df83be07c2045c28d011503b606480ec8223032c088430785f60c2a14fc2fb060d03ae06480ea81cf0324073428985120a7a14dc289053507ce0ef81f283eb077c0fa430d85f60c32089c0cb0225091e17e824684870bf4121424985fa0922125c2fd049502ae17f80aa84fb0b4413e431785a20e82184c2fb05a20c22189c2fb05a20a0c183431185aa0d841f742cf81320744058c2ff016102b617f80ac853b0b3c14483c9053902be17f80ae84fb0bec13e41a983521232187c4f1060b12fc24b4299832613c2078c2fb01e1015e0fd84a3041a015c24a427d84fa0c1a14ac17108010a3e26e83da84d300940ed423789c212320eec39b03b908c61ef84db03db13d417b84f3081507a61fc82f7038a0f4420541dd85fe01d43bf41d9850e0a520ebc2fb061106b60fd820e835313842674007800e12dc2224193897e12aa0c6c4f50935037e14480de800b0a24002418989a613420c3c2ab05620fb20c2c4fb02f7134c235417587ba05c60b884e882db05b41ee417386ae083a0b8c4eb09b9043e08783da82df0a1c1e1829682db1e0c26e413d879a006a09dc2890e3d04e6275847c826b0a1c0f28292826713d423a4131818e136a097c2fb05060b44182412d890a120a095c4fb024b134c2504117857e09a4181411585f60b4c184410f8542083a078c281060903962708476804b009427940e385120a7206fc1ed05310376199838481af0a2414c4049897e12f2023c0470012012206ac3f7080103462428478806700cc25240c789ea13ca062c2f707a206ec20540c187a206ec00d408989d613a202bc4eb0915013627084a680370bdc1fa84190036102c025c4e9006713ac27b402b897613a2012c4f50901006e20c801987ea100200bc2fb070d00160f6829a80070d4c1a882b28003006437980010e12046408f87030e4a032c0bd400180021c6409180170e26006437980c100361ca41de8003035a1c0c0968129025e1b8c37d8727005606341a680e508b21394237808902e5)) (q (ReplayFast.packedGroup 6 0x6361c783a9099a0634063825482a7054c18e8391030905c61778170836f0bc40db40cf85de033a006c32d001908a6176822882e310ac0b841b788320d92036c28b00d9065e0cb81b6819f10ac1f74037806e033a120c39704810cfe19f844308321afa19fc4430d8100860108384806b0e6c01a41bd837a06ec31042b3837606e431e423f872e08fa0cbc1bd0372188a001c003032d09be12f838f04f209ba01ac273067d000e159800300690a5e1e38296865b0d1c1ef843108321b1a038c4ef065a0482035c06b00e2004a1f4c2590d0d09060338240878303241ff83dc82e709b41c98237059200fc0b9412b871e04aa166c2cd09ed0db633d80bb0b510d061a8830f021d0c961a085408227044c19242fd86da0b6c17e40d7871e0fd4178837d043a03dc24984e701ad0eb62218692838303840e0413585da04d20b7c16f0af1047e03480ae8233046408f43a184c20e8202ac0550155047e3a7876b023a1d7208cc11f0ea604643b0411f8236047a1d3c273060d0d2e01f85e084df13341d341cb84de09da0e0c1c10bfe18040e286048383072c0e381c10c11072e30381cb0c150d062a181e50a890b86033834e852b0a7c1f4830684cb0bbc1fa8419034a0f341e18295075902e605c8265017a02cc2f94265817602e2058c09903a202c2116c2df05c20ff4116402b885a0994015834a85cb0df4172836e827f04fc02a432f8d521a9c20986a485d3107c1a040d388b20cbc06941df85d2077c1e0869e883b112c34242e987aa0ba40ef841d08261a8209ac2b9026910be1a086d1085e1b521a0c41908461b3a0efc2e9084a107c20c86c881f7077c1a080fa880f0f0c149416d85de05b21a8c2f1080d08be165822e863b108c1a8426788260c720b6c2bb02d9032613380c88673105c21f41cd837e0732095c33902560902148c2910ee910a602a80ae880f094c20344018bf217c41e185f681d710bc0de80ea8727127c27c825483db0f3416083f9083a07b20b8c17107dd0e261e1828e82e305c41d64387837204f2147c40101120a3a145c38707120a2c28b4389870e02cc2824387851602dc1c3428b85fe03f614580fc870f02ec28040f185a610e4078433d81220e1c0f4433587f20e3c19e41b78c7206dc333430b8d220e4c31842e985d20f0436542e985d21abc21486a281bb008406e42f585ea087418583888633109c19a42af85de10d203cc051063201e2112c2ed044908c61ab823084ab07ec12b838f055e09521ccc0750731015e176805684f3031c0c6838f04be09e21b2c25106fa0fd41b2838f01ee139a077c7050df203bc378444d80d2074a02bc1e500ad112e05d85b288930e0c115424183f60964120434f872e0d3a203c21d080d08fe11f82e687fb0c3c20143e985a610ea1e2c09700d202aa19bc56f0176191207dc33707d1033e067874901f60ff2067c0cf02060ff209ec2ef078604f21d0c1e504550dd60ac815502ba185a1b1c07b0e1908d611a81ea815307ec12c8065015103de0c680c701ee0a8419c42cd811210d2015c02b059903ae1fa8362806b00d4075423f847e12e20fac01f03e908be00f822e86530264056400d878a1a7435184150d41002e006800a81a70ca4069436588320ef2112c21d03f60d9411242cf80ea0b3a1b2c49d04530c9c11440b986ca14ac05c859282230e3c11f405580aa0442114c1e5045108fe0c680c7047d06461e8819082270dd40894351837a0e8211fc241047e0a841a844478cc20e3c32d44438886109421886c288871a6420b869a8843110c20b84310cf10f061e0843108411116175842d08690dbe217834a849f0bb41b74057849e015a221c677084a1ada210c6ab084a1b521dec3f5080509e613c82a107790f161e286af085a1aa21e2c421082e1a9a1e0c6ad082e1aaa121c38d04850c561e083c5062910fe1758018886f06942b0443587ee0dfc201427584ea0e6c19f42478442091a14dc1ef05350e66110839881930574064427186fe05741d54243844209c4121440f8212049a1fec7230eaa03cc3ad42d7833e06942b641f5853607d40714231879a08c20b7c2d70af503b60fd824f041900c601880ec80670414019816e875b0aec1d6433587860cd216cc2e505b10fbe1e180d4844f0a0414f40d7844e035c1fe416f85de05ba191c27306460cfa1ecc273053d0d361d4834d04810f260c484ee866b098419a41cd839a0f62149c1e505250cd617681e506ae082a149c2bb05da0a4a105c2c5041508f61798025804a0fba087c2f10791029e08780a6830b0614093420b852612a43c1836909ba082a087c0b70166166411e859504ce043c2c7821d00ca166c1a9838f0669043e0d6810e847b0c4c087422584a608f2087c0b30b320bc42c582c504c608942c881e507860a4c254878306d21374087853e844b0894100440985ba16421b9c2cb01c508061658373045d01b6100806c87bb099c1c0822c81af078c1df80d6879f0fd41fb8660864b123c0884321879e067c1ee40a78166164c053836482c30bc4204414f829e18cc0b08602829f053c0a9861e83c30f0c20040fd864a0c840f080fc80ef0144016807685af07942bf422f8596038c0fa81a8845708ac16b822e80e7103403942e585ca13ba0b7c2bb02dd0aa62a781ad0aa5065615482ab0329103604f80a10dd5) (q (ReplayFast.packedGroup 6 0x6cc2c7827b01e5021614080f3002e06cc025828101e606cc11382a7002e0104189813f010a0fd408284f70112034c32b866f007e029c0438626814f0a0401a83e90001021633b865f007e021431780878296042437f4085850200d400082590d1d01a601c841100d202142fc85ed07060e04278830503260d442f7827b0626005c2f584070be102161808083814e0e12034c039079a0054208828100d2020c2fc852b0bc60b240a58313002e17ac2f8803f05de019c3848365013e08140b6408380d20a0401c8411002e02cc2a681cf009501a6140803900d214ac18982270bd60a9c01f8035000209642f74069850200e42088017016600ee1bc804a807310e404282090246033c04280150872104405d83f500720a0413d85af068216ea01cc3130b46005c2e2803903e616bc13181e50e36020c3b64039853e0aac00b85c501e6010418985a30a2214342c2813f00b600e42dd839900d602540e9403982b20bbc07981b300821444285850f0a1a0fd40fd825905c21c243af855b007600e4085810d063e01a40a18571010e1dc40608007072a0c52091c085020f10e403f40cf810a10e405d85d8810b041c189801508220bec091808501fa033c20e8201017604a62c485a70b920a640b040cf86260a0411382ab056a02ec0798041027e005c2c485130b4e172406783c309da0cac1908575012a0c7c02d81590abe01ac08485bf04b21d7a042c123020e0c4c00a8411010a0a0413d82010176006e1fa812902de05c409e801b03660ca412a416f86da0e1c2bd412987ea0f34094816f02e30d042da416f879a04a400d816f02d904a61b681710af5021600b80f30366041427f812d027a02ec02080f3027e06cc2bf8159028a067c2b5831f010a1552091c129020e0c4c00a841102460934140827b040202ec114c5870b4a171c2d885bd05e6087411484f682470104079813f0176056407981b30b0e048c0cf8573063e1574042c1090dfe02143af4107816e041c08180b70626020400b82810401020612481b9027a0202124c52904ca17a20bac2f106d9020605d853280cf0aec1e182ef052d005621c83bb002a0204033859702ea091e05985f680cf00541dd817500cd012e2cd85990b220fd4082804b01a5019e0338164842b17ec053868483c30e6c2954067877602041d88067062609b400080b30bd6096413185ed064617ba033c3bb010210e4208859b0b3214fc1e683f5002e0c4c0338591065a0f5c177828e810300541dd843901020782104c0bb0bb5078603f817581e604dc0b2412981761772091c1db0902031c1798586810305941dd8015082204dc07981030102047605b8107817614f2040c081016e02ec00b831307ae14cc29682ef06b60d92081c0bb073903ce05682ab053d034e17781e080c702cc2fd404186860a7a00ac3bb077210e400a804106260a7c15580ab00fe018c040c0bb016e149a03fc0bb016e14e2031c1650002020405d80b70dca0d6c29640418776010429f829f055602ac05985de80830eec208843907620ee400a8313002e0a7c15382ab049202ac020800100c6019c03f80c280c70204372404180c61b9c37280670081030e33a82630d0101fe12380670cea0964346406786b601ec0d3858a80830f843164029836604f200ac01507760c4c14f82ab015602dc033401587760ee421c8411002a060c1bb8373042a01fc014861b0c321874309860d058a0bbc1b2402987be01043378679005219d203fc07f07c6183410482070eed01fe020810700f719bc33c86750cee00de17783c3057605d2014c2ef05760d9200ac3bb07720ed400a832f02ca00a403f87790eaa00dc08e81290ecd00a6397873f01e6047439981290e6d00561d883b507760cfc0b281230692040c142801500f60ea439d811d0e6a04a4398802901a6030a1d4c2090c1a1e04308825304fa183a197c31307510a161dd832f07f9040e081828507fb0214396433f87760ec419780850e790cbe1dd828580f60592125c32f067e0a120d1c5930346190a017c02f04950f7e020867687170e2c34f4285850a0f7a03dc07b01020002142c421050a106435943ad817a166a19fc3ad03ca0cfa142c4210d61085e10b828487df02cc2ca43ad87be07941d643db812e02aa1e3c1e50b410cbe1ed83c685d30cbc174842f08561b4a1efc4210ce10f6e1ed86bb08321ae21edc431084a1af21e3c6830d0a105c33e43a984da14fa06dc6430c52036c30a423787f208da159c69d0176172a0dac2b30cce06d4327438b817617321a5c6290176155a033c0670a5a01042934067807a0d2a031c06700c60e2a033c5ef00ce178a1c4c0bb07110e6e2c680a70b2d0e4e33181090c690e26297853303ca14b21c2c0b30b190e0617883bc86f307242bb41bf839206fc32f4365879a0fd41c4434787b617b2196c5910786165a18ec31d0baa0e0c2d6431d86fe0e042d842998532101a17ec2fd06fe0e0434142fd8d4e0e0c33f40d78b1a035c2c7426d807e00f4306425784ae0e441c7862484af1a2c1cb862a84a3111c32a423784ae083e16383d1041d035e12880d6841f0e3c0fd82fc80fb0d5c162826d079a04ac1c981fb031a08dc03e820e85b30f24201428b86fa16320c6c357031909560cf843684730aec1e1829684170f0c1ab826d0416078c11c837905b1) (ReplayFast.packedGroup 6 0x2dc040400f87aa002a004c00900220072005c01305f610ec07e8313001300740058009001e00b41ed40a382be066c0ed4017802e004c14180468143165421c8596813b031c1b840698422005a00ac3f5021e0052032c4fb031204e2010c6610ca6094407b8654802b0ef4177836c802701a40098021002a01942ca8199036d019603480130042005420882fd03d610ec14e840d009b166c2cc806f035a162c2c6859102220c3c1d04021809a004c034801508220a5412682d307b209f414e806500421a9c2ca865b0d521a54339868b079e0a1c15e81fb00e60cdc194831f03660b84315407385ee0cf2010c29d00de0574010831f02ce06441cf80a10e1d008614e806f00421abc32f86770d1e08dc3234021853a01bc14a824d079e0dfc01081b300e619240d0861c80e70dfc0ae817104de1a1c32082ef059a07a2010c2d303320bec05682ad05620084206406f8b3616642bb858f0b220fe40c5406583e20b4c1ec827d00ca0a5403780dd06fe08d420640658b3606c4032406f82ba014c1bf80b30bf609bc2f740658b3615dc1fc806480a702cc2fc40518bb604a42d940238aee07a42b1401380d2005400980230b2a196c354841108760a5411a805102d20f940d5817f0c2e0cdc07081c5012207a406c80d080a31654290852300e6014417e816700b60164049813707b50146290852305fa016c02c827d07b6025c33980ad007e04fc382811b0e01008e00a801300d217d400a806907dd004e00a812b009a02741f28069082205a414a823505f606ac0bc817f01fa0dd418180230026014c0e980e703820462011c37501460d8c39c4013852a01d400981b30282038430d861d0c220dfc137401380ea01bc02880ad0196004c02d8023042d070e0e481c70bc506fe10a86ac81071a0404185ec8323095c18540d181a20642095c09d002a10ec0348295046a05740df81ab025605a40cf876a837f06ac0ea412b86fe0fca054c28b0b31028e17e837f00b6016429283da80cb14ac2c5858f01460194151812a814715dc29580a3015106de0f582fd00e502a6295858b0b1e0e3c054419f833e070c32440dd836e1aba010c0dd0676008204ec01502d202720ddc3c9077906de0df85f8833f07340cf409d80d2005404e8294836315dc0e4852a813b057438282350e821da404e837f0b31047e2c680050b15024e049811e833f0be42f241718c761944107865482db0bbc105415386ae09841724069802a10ec0348015082205b40b882d304fa0f640a980bb052a093414e80eb0b1217242d382ef086a13bc0c4827106b2152a075c19f03720fd40b1837f04de16d4177843509ce031c07580c50aa60c7c2b4419f87ea15fc2be818b86fe062a0a9c0bb02a601060b18041037202dc1bf826f0a61062e17782d9027105c60b68069002a104420582d3052a09f41ec824d0176175c2c185a10b7206e40ac81fb05c21564079831f066e0dc427f812d03b6066c2a4416d80d20054208816d053a0a5412680bb021a0a740b8837d031616242e483f706de0d0427885bf060a06b41d085a68317058c1be829d07ea04440db84e709e213bc0638305031203ac06283ab03160aa418f8569035a15920c5c35904060c9422441718b6615ec1b683f506fe0bbc20184e7018e03e40628551063e159a086c24d02e202dc29e810d022206b42788389060a11220b8c0b70a5d05b603480150822102c14e8295049a02ec2e185ad021e0d0427885b9060a06b41e38448808b0264022806b0155054e05b853c82870fb40dd819d04d104e61c7825f07d504461be8380821b14c40db852e81e702dc05d853681ab097c0884069817601a400a84110bb2033e2ee82950baa161c1ce80d509ee0c9c12680cf0b6206e40b1829d0b8e0c7413783a10b7a06b42d240d583d203e42b9831f0ab9033e169839d07f206e417b827d07b216942de8163071e09e419a81fb090213dc27c84fb05c2076c09c81250aba08ec18f82df05b615cc0d883d103160a9414e82b90b8d03060848152814f06e411e406987aa013600a843a808302dc2944039809a19e200ac039087201a42cb803900d210e42088015018217dc02083130cea0b1c053827b0d1a00fc10080c38d0219d402b8696814f01a401c8439018217dc1898675058e1aac208801500821a0417886ad01e6005c0d9869703ca19740b084e709e2031c1988193068a0764150809d01860832020c3130cea1ab435583f5050203cc02085970366017c32e813f007e033c3468399014e18b2067c25903f600041a7862c818310e401c80690166165a034c039002a1044034859b0d5e030434283130cf20134100869a809b101c02684ed079e034a060c6af050202cc2fd831301e6010400b86790d360f0c1778661027e0354276832b0446192418f8631014f0424042c03f02961bfa034c411007201a400a8085010e0b2418980a70182093413d820100f30fd417b80cf0286043404c831f00f202aa0a1c65706da1a1c091c161061e0d42086c3c301a613c4276819306560a4c111863e819f1944335866f0cda0bc41c18161050e087411682e281830fd407980170366041427b808901a6195c0b0836c814f00e400a86770d0600fc13180a704f61a3c02b82010d31029e0008709029618ba043c5990b1a0e0c1c084e709e2031c182810506a2)))) (q (q (ReplayFast.packedGroup 6 0xabc349401f80120d2a00dc0090b82164c1bf82ef077a139c06383ed01f215b418f8556801f003c00ac0bd017e1662007c00f017e1012007c00f0036005405f801c802b02fc20b8009088a139c06380b901f20c7c05e854c801f003c05f86a8801f006c004843d017e10b41758661088a0dfc27884ef0092062408b8679001e1ab41e9829d03560b5434d83f10c3a0adc1aa8157005600541d2868504861a42007c42d001d006e05f801a801f0b04007401b8036007605e85768037002400683ad080a111427380c700460b0c007401780120e2a00ac2eb088a096c13b401383020a22008c38300e20582007c2eb03961112005c1090c410026005811500160b7400a800f00221a0434b800b061219d40f28597057a00fc05985f7001207cc06187210d1a005c1d986a48023005400580110b360c242c58409001e1634180859908260c640f080870b290046009801500160b74007801b00160044174812f05920074209869b0cf2101c01f81e509520da407683b30d210076007801b00160044174812f0592007401f86990016015c1d9868e8037107420986828027002c16e80150036002c18480130d5e00e434d40138016075c1558307049a0c2400a80b3001e004c34c85f10cde002405680ab007e01e401083b30d29004e0058309002a006c00782ed003e19dc03d809f0025007e0f2803f00ba07cc390401b801e002c180841d0ca6020c1fc81d705560b2c056836d0366091427b808901a61a0a00ac00f0016006c05d807f02b216bc2c2830703ae093415582cb05a202b40f980ab0b8a168c02f813f03ca007c00a85d304f608942dd401f8eca1dbc08481370ab5006e05d800f0016007c16e8309003601442ee401b8016075c15582dd06120c1c05b801f001e00b40b78081015a02ac00d81b304f601d409e80290b8605440a9857e805b002c183824d05ba0c2400785870b62171c2d282f303ca13dc114824f04f60c7200bc6ad082a1aaa008c42708361aba007c00b022a00b4008800f0b2e166c20d800b062e162c2cc83f500fa005c2c7402d8016003c00883af0b29005621984230bb5004600581150022058c007800b062e007c00a802f005a02dc29c853b0a6209cc110830d02da14ca017c01f02c6002c18b825f005a02dc29e818d0a7100b605b852c802b0044007800b062e0c1c0eb801504e60aac16580ad015606cc01685bb0b7a16fc09e85b4805b06cc014805f003e058c1d181f703f609341d1871104661dbc103834d0ee60e3c0bb82910b9100a62d385a50b4604f42ce401f803e176c21585dc803f107c20c85d88023003c0058011003e03c4079401f801e02dc00580110a7214ec29e853705020c340404011860e075c14082ab05960b4c05685d50bae170c01485d2801f002c08a801f002202ec0078053084e091a00fc00b022a003c05d8011003e00fc00b8053058e05741bf80b30bee03d42f7401f80160c5c1fd4011803e002c0eb82d3060e09cc05d800f062e0e8c00881e7082a1ab200fc00b03ae0aac05680ab002a003c00f803f00430e8c0fb815d0e21004600886ae803f002c0eb82ab0156017c18382730176003c18b866d0cf2035426681390ced005e00583a6801f005c00780bb0199007633b86b7083e1ad200bc00b03ae0aac05682d305960c1c14081b305d202ec35286a90d2a1a9c02080328027104c11c40118b321aac353868f02e619da007c3af0017005c008800f002610442c6859b00160f5416980a10b32044427884ef060a062401080d705e2007c00b8011001e1634009841107ba00740644021802e0044007800b07aa028405484110099002e00b8011001e1044180800b03c1005e00b800f002210ec1ea82d3053a0f64208806f0141005e0078011082210e400585970a56166c00b803a803b06b410d838d00860d9c0174011805a004c00881a900d208ba008c0b30022003c1e78411003a00b417e803508060084009403585de05d2010c2fd09ce13c427783050312018c0ae8295049a0f9c01080350bda06b41a3822a80430a5412680c7079e00240d6802103220c7c03383510d2207a432040678d0a07a431f40638bea19fc0048351035a1a2a016c013002a0074008800f082200b4169829d07b202cc01ac5f50bf617c42f7837f05de06ec09c402d88760076009802d087200440078411060200740df808307060e0427384f1018e0c140c98351016614542fb85e70bde0914133827b0386067c1c68095006a0b2c00f806d03e900d621c8313080217c409a85ea803b005c008800f079e004c01684390822018c1898227054e007405980348083027c01b403585ee17dc2f585f10bde0b241e68067006e034c14381fb01360a32008c0350022010400786af0d061a9c0098411053a1a6417680770d1e06b402e4077843a0e3c1e04041802210ea01ac013002a003c029401584fa0022008c00f002600b4029400f8022003c0098411023a002413e81ad017616242d981230b7d00460088013002a00b61898008802b0474007c0bb002a003c008843b05a603cc208829d005a0f64020402d85a6043414f400f802a003a00ec219006a01da00ac01d00260024189843b035a09f4208829d01760c7400a84f1060a03ac2d683510b71007600980090626004621d84110176033a007c10707aa10ec00780170206) (q (ReplayFast.packedGroup 5 0xccc0c781af0241006602d8093004e00640be8022804f016c0bc8023860601641e2401981d2061c1ae835f06c202ac0188441008e04dc0774007857a0bbc14383f5001207a403984f709f607e43c1808902c20064201867d06f6001c13a8688800f07e415e82ef0a3214740fd81fd03fe19c418a836105aa09fc10981e303b2023c046800700c20294085821f009d00760078003003a02ec00481bd0832007e2b683ed09fe04b40518546803b000c00780090042008c0e986290296059406d801d004e1d5a001c00300120c7c05c4003801e000c006c0210176007a001c00f00160024001819701720f4c0d580bb08320fd4004855702b2042400885ab0a12026404a80ab00b6017c022800d0b6d000e0048629017204240a5809905fe0024314859302ca18540018671008e0154042400383560f4c1b082d5062205f40c180030dc21b7408086de804b164c30a803d02ca18a43388047010a1b5c0894023838a065c321401d82121d740a481470c29003e05f801d017a003c05f859a801f006c05e8029001e105c175800b004a0ce40b083bf017e008c2c684fd073201242c7825d01fe0b9c06f8590804b105c27380c7004900a605e800f03a6105c01284f70112058405f85050b1a016c056850300b2025a012c0bf0045003e00d80bd063e003c04c841705d602b40d980bf0a9a165c084814b03da012c008826b023d003e05f80990156017c0d583d3053a025420b85050a9a1644084814b0022163402d80450b1e097411f400d872e061415f400b8012003c00586650016002400786a10d9a06e400683f90d8a173c014864d033a0094062402980160024007800d0d421b142e786cd001202d42fe8029063e18da014c15b001206e41c880f9021213ec05a817b0bfa0dac093400b8012003c00585d101761a8a010c0090cb1007e00485808017002c00dc0090171002e007800905660024007800b0cb202ec2c0400b80120034007800b0036002400f831f0012056c01085cd0286192a010c2d7014d007e34f801f059e1a240328352803f164c16483f5003e190c0d181c5026208c41df813b0ce1006e0058009001a10f4007801b037200ac0e980af0852017c3b1802100520e4a015c0990156017c00d800900420e2c014c1a5014d00860dc85cd0aae0f34060401b801218a41bf8109029a03e427b831b0241002e14e8009001a003c00d800b063e02ec00fc0210c86139c0e2809c8017003c004800d053a006c21e801f03a610a4014814f0372050c0058762805318a41e58642803f003c004800d053a026405680ab0366017c00f80f9072213dc27d808902f600840a7840e8043) (ReplayFast.packedGroup 3 0xaac0b0818f0cfa05ac0f7808b015a113405540038012164c010851f0a36025400386930016074405882cf0d12048c33e800303de004a005c00900420bfc31481090296004433e80050049001e0048037034e1852001c29b03de06540be82888003003c0068003001e002400081b501761064004801e8003002405c800f001200040aa86148003002c007801d0012164c0018643053a1a4c00381c507a20fd400780090b26185401e86430342104414e869305de0a1c048851f0a36002c00c867d0706008c34481dd00ea19c4023824b0156098c00082ab056203ec38383b70e39008e1c1835104a6124c24c82f50266))) (q (ReplayFast.packedGroup 2 0xfd409e8007020a13fc09684fb024a13dc0448009021e00342d58005012a0264055805b0015003600481a503b605241a5400b8a0e155c2cf806b048216da003c00901761702001c0090002077c007851b0a3e1a7c0108593079a000c32181a3026202440e281e9006e0efc27b84f90d26038c144808901ca) (q (ReplayFast.packedGroup 1 0x174405d8001001e002435140018036002400081df001e000c00b800505ae06d408284ff025a0512002c31f001e000400481df0006005c17f819701fa) (ReplayFast.packedGroup 0 0x80090006173c0048003000202ec3504003802a00060008009001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12526 : (runProg 5 (evenMask 217) (s12526,get4 s12526 0) p12526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h76 h78 h84 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12526 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u107 Z1815 107),(R Z3181 u30 30),(R (R Z5329 u84 84) u93 93)⟩,⟨(R u16 (R u8 Z362 8) 16),Z2089,Z3614,(R Z5765 u96 96)⟩,⟨Z1004,Z2435,(R Z4056 u76 76),Z6808⟩,⟨(R u94 (R u90 Z1346 90) 94),(R u22 Z2750 22),(R (R Z5007 u76 76) u93 93),(R u94 (R u90 Z1346 90) 94)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u109 Z1918 109),Z3272,Z5527⟩,⟨(R u16 Z582 16),(R u43 Z2222 43),Z3684,(R (R Z5781 u96 96) u126 126)⟩,⟨(R (R u22 (R Z1119 u6 6) 22) u30 30),(R u113 Z2516 113),(R Z4574 u96 96),Z6868⟩,⟨Z1421,(R Z2838 u127 127),(R Z5025 u76 76),Z1421⟩⟩,⟨⟨(R u8 Z160 8),Z2021,Z3318,(R Z5665 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2248 43),Z3767,(R Z5856 u127 127)⟩,⟨Z1191,(R u113 Z2556 113),(R (R Z4943 u76 76) u84 84),(R Z7228 u74 74)⟩,⟨Z1583,Z2952,(R Z5042 u76 76),Z1583⟩⟩,⟨⟨(R u8 Z304 8),Z2061,Z3521,(R (R (R Z5716 u93 93) u96 96) u127 127)⟩,⟨Z959,(R u45 Z2311 45),Z3861,Z6474⟩,⟨Z1219,Z2671,(R (R Z4991 u76 76) u93 93),Z7608⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3087,(R Z5199 u84 84),(R u113 (R u65 Z1723 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1856,Z3232,(R (R Z5362 u84 84) u127 127)⟩,⟨(R u1 Z414 1),(R u109 (R u107 Z2129 107) 109),Z3639,(R Z5769 u96 96)⟩,⟨(R u22 Z1044 22),(R (R Z2484 u80 80) u110 110),(R Z4104 u76 76),Z6823⟩,⟨Z1362,(R (R Z2785 u86 86) u126 126),(R (R (R Z5011 u76 76) u93 93) u127 127),Z1362⟩⟩,⟨⟨(R u1 Z91 1),(R Z1965 u6 6),Z3276,(R Z5546 u96 96)⟩,⟨Z750,(R u107 Z2229 107),Z3712,(R (R Z5785 u96 96) u127 127)⟩,⟨Z1175,(R u49 Z2526 49),(R (R Z4926 u76 76) u93 93),Z6872⟩,⟨(R Z1439 u26 26),Z2865,(R Z5030 u76 76),(R Z1439 u26 26)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z2047,Z3337,(R (R Z5671 u96 96) u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2252 43),Z3821,(R Z5866 u126 126)⟩,⟨(R u22 Z1203 22),(R u49 Z2576 49),(R (R Z4948 u76 76) u84 84),Z7405⟩,⟨Z1588,(R u90 Z2988 90),(R (R Z5046 u76 76) u127 127),Z1588⟩⟩,⟨⟨Z340,Z2066,Z3534,(R (R Z5749 u93 93) u127 127)⟩,⟨(R Z984 u84 84),(R u45 Z2331 45),Z3874,(R Z6758 u74 74)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u86 86) u96 96),(R Z2680 u84 84),(R Z4995 u76 76),Z7648⟩,⟨Z1755,Z3099,(R Z5262 u93 93),Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1876,Z3264,(R (R Z5375 u84 84) u96 96)⟩,⟨(R u43 Z522 43),Z2175,Z3658,(R (R Z5773 u96 96) u127 127)⟩,⟨(R (R Z1089 u86 86) u93 93),(R u49 Z2496 49),(R Z4112 u76 76),Z6828⟩,⟨Z1385,Z2796,(R (R Z5015 u76 76) u96 96),Z1385⟩⟩,⟨⟨(R u65 Z126 65),(R u70 Z1979 70),Z3280,(R (R Z5550 u96 96) u127 127)⟩,⟨(R Z776 u77 77),(R u107 Z2240 107),Z3722,(R Z5809 u126 126)⟩,⟨Z1179,(R u49 Z2532 49),(R Z4930 u76 76),Z7089⟩,⟨(R Z1489 u30 30),Z2875,(R (R Z5034 u76 76) u126 126),(R Z1489 u30 30)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z2052,Z3489,(R (R Z5708 u93 93) u96 96)⟩,⟨(R u22 Z895 22),(R u107 Z2273 107),Z3829,(R Z5870 u127 127)⟩,⟨(R u8 Z1209 8),(R u113 Z2616 113),(R Z4971 u76 76),Z7429⟩,⟨Z1615,(R u43 Z3018 43),(R (R Z5050 u76 76) u127 127),Z1615⟩⟩,⟨⟨Z344,Z2076,Z3557,(R Z5756 u96 96)⟩,⟨Z991,(R u45 Z2337 45),Z3878,Z6783⟩,⟨(R Z1276 u26 26),(R u113 Z2713 113),(R Z4999 u76 76),Z7675⟩,⟨Z1778,Z3103,(R Z5271 u96 96),Z1778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1889,Z3268,(R (R Z5379 u84 84) u96 96)⟩,⟨(R u107 Z557 107),(R Z2202 u110 110),Z3679,(R (R Z5777 u96 96) u126 126)⟩,⟨(R u22 Z1096 22),(R u113 Z2507 113),(R Z4569 u96 96),Z6857⟩,⟨Z1413,Z2809,(R (R (R Z5019 u76 76) u96 96) u126 126),Z1413⟩⟩,⟨⟨(R u8 Z148 8),(R Z1990 u110 110),Z3307,(R Z5580 u127 127)⟩,⟨(R u16 (R u8 Z786 8) 16),(R u43 Z2244 43),Z3758,(R Z5830 u126 126)⟩,⟨Z1183,(R u113 Z2552 113),(R Z4934 u76 76),Z7114⟩,⟨Z1576,Z2884,(R Z5038 u76 76),Z1576⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R u8 Z2056 8),Z3500,(R (R Z5712 u93 93) u96 96)⟩,⟨Z936,(R u45 Z2300 45),Z3854,Z6006⟩,⟨(R u22 (R u8 Z1215 8) 22),Z2647,(R Z4975 u76 76),Z7507⟩,⟨(R u16 Z1644 16),Z3067,(R (R Z5054 u76 76) u126 126),(R u16 Z1644 16)⟩⟩,⟨⟨(R Z349 u72 72),Z2081,Z3579,(R (R Z5760 u96 96) u127 127)⟩,⟨Z996,(R u45 (R u43 Z2395 43) 45),Z3883,Z6796⟩,⟨(R u94 (R u90 Z1334 90) 94),Z2734,(R (R Z5003 u76 76) u93 93),Z7833⟩,⟨Z1784,(R u45 Z3121 45),(R (R Z5275 u96 96) u126 126),Z1784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1837,(R Z3182 u30 30),(R Z5335 u84 84)⟩,⟨(R u16 (R u8 Z370 8) 16),Z2092,Z3619,(R (R Z5766 u96 96) u126 126)⟩,⟨Z1005,Z2456,(R (R Z4082 u76 76) u96 96),Z6812⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u22 Z2754 22),(R (R Z5008 u76 76) u93 93),(R u94 (R u90 Z1351 90) 94)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u109 Z1931 109),Z3273,(R Z5537 u93 93)⟩,⟨(R u45 Z634 45),(R u43 Z2224 43),Z3686,(R (R Z5782 u96 96) u127 127)⟩,⟨Z1148,(R u113 Z2517 113),(R Z4576 u96 96),Z6869⟩,⟨Z1423,Z2840,(R Z5026 u76 76),Z1423⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z2043,Z3319,(R Z5667 u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2249 43),Z3769,(R (R Z5862 u126 126) u127 127)⟩,⟨Z1194,(R u113 Z2557 113),(R (R Z4944 u76 76) u84 84),(R Z7237 u74 74)⟩,⟨Z1584,Z2958,(R Z5043 u76 76),Z1584⟩⟩,⟨⟨(R u8 Z308 8),(R u8 Z2062 8),Z3522,(R Z5744 u93 93)⟩,⟨Z960,(R u45 Z2312 45),Z3866,Z6742⟩,⟨(R u8 Z1221 8),Z2675,(R (R Z4992 u76 76) u96 96),Z7611⟩,⟨Z1731,Z3093,(R Z5225 u96 96),Z1731⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1858,Z3234,(R (R (R Z5372 u84 84) u93 93) u127 127)⟩,⟨(R (R Z455 u74 74) u77 77),(R u109 (R u107 Z2139 107) 109),Z3653,(R Z5770 u96 96)⟩,⟨(R u22 Z1050 22),(R (R Z2485 u80 80) u110 110),(R Z4109 u76 76),Z6824⟩,⟨Z1363,(R (R Z2786 u86 86) u126 126),(R (R Z5012 u76 76) u96 96),Z1363⟩⟩,⟨⟨(R u1 Z100 1),(R Z1966 u6 6),Z3277,(R Z5547 u96 96)⟩,⟨(R (R Z772 u77 77) u80 80),(R u107 Z2230 107),Z3713,(R (R Z5786 u96 96) u126 126)⟩,⟨Z1176,(R u49 Z2529 49),(R (R Z4927 u76 76) u96 96),Z6873⟩,⟨(R u90 Z1443 90),Z2866,(R Z5031 u76 76),(R u90 Z1443 90)⟩⟩,⟨⟨Z194,Z2048,Z3366,Z5699⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2269 107),Z3823,(R Z5867 u127 127)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R u49 Z2579 49),(R (R (R Z4951 u76 76) u84 84) u127 127),Z7406⟩,⟨Z1590,(R Z2993 u126 126),(R Z5047 u76 76),Z1590⟩⟩,⟨⟨Z341,(R u8 Z2067 8),Z3540,(R Z5753 u96 96)⟩,⟨(R Z985 u84 84),(R u45 Z2332 45),Z3875,(R Z6760 u74 74)⟩,⟨Z1254,Z2681,(R Z4996 u76 76),Z7663⟩,⟨Z1756,Z3100,(R Z5268 u96 96),Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1884,Z3265,(R (R Z5376 u84 84) u96 96)⟩,⟨(R u107 Z551 107),Z2176,Z3671,(R Z5774 u96 96)⟩,⟨(R (R Z1090 u86 86) u93 93),(R u49 Z2500 49),(R (R Z4118 u76 76) u127 127),Z6833⟩,⟨Z1397,Z2797,(R (R Z5016 u76 76) u96 96),Z1397⟩⟩,⟨⟨(R u65 Z128 65),(R u70 Z1982 70),Z3282,Z5577⟩,⟨(R u16 (R u8 Z782 8) 16),(R u107 Z2241 107),Z3733,(R Z5810 u127 127)⟩,⟨Z1180,(R u113 Z2549 113),(R Z4931 u76 76),Z7090⟩,⟨Z1572,Z2879,(R (R Z5035 u76 76) u127 127),Z1572⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R u8 Z2053 8),Z3491,(R (R Z5709 u93 93) u96 96)⟩,⟨(R u22 Z896 22),(R u107 Z2274 107),Z3830,(R (R Z5871 u126 126) u127 127)⟩,⟨Z1210,(R u113 Z2617 113),(R Z4972 u76 76),Z7464⟩,⟨(R (R (R Z1620 u93 93) u96 96) u127 127),(R u107 Z3035 107),(R Z5051 u76 76),(R (R (R Z1620 u93 93) u96 96) u127 127)⟩⟩,⟨⟨Z345,Z2077,Z3559,(R Z5757 u96 96)⟩,⟨Z992,(R u45 (R u43 Z2383 43) 45),Z3880,Z6787⟩,⟨(R Z1278 u26 26),(R u113 Z2714 113),(R (R Z5000 u76 76) u126 126),Z7681⟩,⟨Z1779,Z3104,(R Z5272 u96 96),Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1890,Z3269,(R (R (R Z5380 u84 84) u96 96) u126 126)⟩,⟨Z568,(R (R Z2203 u74 74) u110 110),Z3680,(R (R Z5778 u96 96) u127 127)⟩,⟨(R u22 Z1099 22),(R u113 Z2511 113),(R Z4570 u96 96),Z6863⟩,⟨Z1418,Z2823,(R (R (R Z5020 u76 76) u96 96) u127 127),Z1418⟩⟩,⟨⟨(R u8 Z154 8),Z2017,(R (R (R Z3312 u96 96) u126 126) u127 127),(R (R Z5653 u93 93) u96 96)⟩,⟨(R u16 (R u8 Z794 8) 16),(R u43 Z2245 43),Z3759,(R Z5831 u127 127)⟩,⟨Z1184,(R u113 Z2553 113),(R (R Z4935 u76 76) u126 126),Z7159⟩,⟨Z1579,Z2886,(R Z5039 u76 76),Z1579⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z2057,Z3501,(R (R Z5713 u93 93) u96 96)⟩,⟨Z941,(R u45 Z2306 45),Z3858,Z6008⟩,⟨(R u22 Z1216 22),Z2648,(R Z4976 u76 76),Z7552⟩,⟨(R Z1647 u30 30),Z3073,(R (R Z5055 u76 76) u127 127),(R Z1647 u30 30)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z2083,Z3582,(R Z5762 u96 96)⟩,⟨Z999,(R u109 (R u107 Z2409 107) 109),Z3884,Z6800⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u22 Z2743 22),(R (R Z5004 u76 76) u93 93),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u43 Z1789 43),(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R Z5276 u96 96) u127 127),(R u43 Z1789 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1849,(R Z3184 u30 30),(R (R Z5339 u84 84) u127 127)⟩,⟨(R u16 (R u8 Z371 8) 16),(R Z2098 u72 72),Z3620,(R (R Z5767 u96 96) u127 127)⟩,⟨Z1008,(R Z2482 u110 110),(R (R Z4084 u76 76) u96 96),Z6819⟩,⟨Z1360,(R (R Z2782 u86 86) u126 126),(R (R Z5009 u76 76) u93 93),Z1360⟩⟩,⟨⟨(R u65 Z71 65),Z1943,Z3274,(R Z5544 u96 96)⟩,⟨(R u45 Z638 45),(R u43 Z2225 43),Z3708,(R Z5783 u96 96)⟩,⟨Z1160,(R u113 Z2518 113),(R (R Z4582 u96 96) u126 126),Z6870⟩,⟨Z1432,Z2862,(R (R Z5027 u76 76) u126 126),Z1432⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z2044,Z3325,(R Z5668 u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2250 43),Z3773,(R Z5864 u126 126)⟩,⟨Z1196,(R u113 Z2558 113),(R (R Z4946 u76 76) u84 84),(R Z7253 u74 74)⟩,⟨Z1585,Z2963,(R Z5044 u76 76),Z1585⟩⟩,⟨⟨(R u8 Z309 8),Z2063,Z3528,(R (R Z5745 u93 93) u126 126)⟩,⟨Z962,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3868,Z6743⟩,⟨(R (R (R (R Z1248 u72 72) u84 84) u86 86) u96 96),(R Z2676 u84 84),(R Z4993 u76 76),Z7617⟩,⟨Z1742,Z3096,(R Z5248 u96 96),Z1742⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1859,Z3235,(R (R Z5373 u84 84) u96 96)⟩,⟨Z463,(R u109 (R u107 Z2141 107) 109),Z3654,(R Z5771 u96 96)⟩,⟨(R u22 Z1051 22),(R Z2486 u80 80),(R Z4110 u76 76),Z6825⟩,⟨Z1371,Z2787,(R (R Z5013 u76 76) u96 96),Z1371⟩⟩,⟨⟨(R u65 Z115 65),(R Z1967 u6 6),Z3278,(R Z5548 u96 96)⟩,⟨(R (R Z773 u77 77) u80 80),(R u107 Z2234 107),Z3718,(R (R Z5787 u96 96) u127 127)⟩,⟨Z1177,(R u49 Z2530 49),(R Z4928 u76 76),Z7076⟩,⟨Z1477,Z2870,(R Z5032 u76 76),Z1477⟩⟩,⟨⟨(R u1 Z206 1),Z2049,Z3464,(R Z5700 u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u107 Z2270 107),Z3826,(R (R Z5868 u126 126) u127 127)⟩,⟨(R u22 Z1205 22),(R u49 Z2588 49),(R (R Z4969 u76 76) u96 96),Z7415⟩,⟨Z1591,(R u43 Z3005 43),(R Z5048 u76 76),Z1591⟩⟩,⟨⟨Z342,(R u8 Z2068 8),Z3553,(R Z5754 u96 96)⟩,⟨(R Z986 u84 84),(R u45 Z2334 45),Z3876,Z6779⟩,⟨Z1266,(R u49 Z2694 49),(R Z4997 u76 76),Z7667⟩,⟨Z1768,Z3101,(R Z5269 u96 96),Z1768⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1886,Z3266,(R (R Z5377 u84 84) u96 96)⟩,⟨(R u107 Z554 107),Z2177,Z3672,(R Z5775 u96 96)⟩,⟨(R Z1091 u86 86),(R u49 Z2505 49),(R Z4214 u96 96),Z6842⟩,⟨Z1409,Z2804,(R (R Z5017 u76 76) u96 96),Z1409⟩⟩,⟨⟨(R u65 Z130 65),(R u70 Z1985 70),Z3283,Z5578⟩,⟨(R u16 Z783 16),Z2242,Z3739,(R Z5814 u126 126)⟩,⟨Z1181,(R u113 Z2550 113),(R Z4932 u76 76),Z7101⟩,⟨Z1573,Z2881,(R Z5036 u76 76),Z1573⟩⟩,⟨⟨(R u65 Z232 65),Z2054,Z3495,(R (R Z5710 u93 93) u96 96)⟩,⟨(R Z907 u26 26),(R u107 Z2276 107),Z3831,(R (R Z5872 u126 126) u127 127)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z2628,(R Z4973 u76 76),Z7474⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),Z3052,(R (R Z5052 u76 76) u126 126),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩⟩,⟨⟨Z346,Z2078,Z3572,(R Z5758 u96 96)⟩,⟨Z993,(R u45 (R u43 Z2393 43) 45),Z3881,Z6788⟩,⟨(R Z1279 u26 26),(R u113 Z2725 113),(R (R Z5001 u76 76) u127 127),Z7687⟩,⟨Z1780,(R u45 Z3108 45),(R Z5273 u96 96),Z1780⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u45 Z1892 45),Z3270,(R (R (R Z5381 u84 84) u96 96) u127 127)⟩,⟨(R u16 Z576 16),(R (R Z2204 u74 74) u110 110),Z3682,(R Z5779 u96 96)⟩,⟨(R u22 Z1102 22),(R u113 Z2512 113),(R Z4571 u96 96),Z6865⟩,⟨Z1419,(R Z2834 u127 127),(R Z5023 u76 76),Z1419⟩⟩,⟨⟨(R u8 Z158 8),Z2018,(R (R (R Z3314 u96 96) u126 126) u127 127),(R Z5658 u93 93)⟩,⟨(R u16 (R u8 Z795 8) 16),(R u43 Z2246 43),Z3762,(R (R Z5837 u126 126) u127 127)⟩,⟨Z1185,(R u113 Z2554 113),(R (R Z4936 u76 76) u127 127),Z7160⟩,⟨Z1581,(R u49 Z2902 49),(R (R Z5040 u76 76) u126 126),Z1581⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R u8 Z2058 8),Z3503,(R (R Z5714 u93 93) u96 96)⟩,⟨Z957,(R u45 Z2309 45),Z3859,Z6302⟩,⟨(R u22 (R u8 Z1217 8) 22),Z2659,(R (R Z4977 u76 76) u126 126),Z7570⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3075,(R (R (R Z5056 u76 76) u126 126) u127 127),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u8 Z359 8),Z2086,Z3591,(R Z5763 u96 96)⟩,⟨Z1001,(R u109 (R u107 Z2419 107) 109),Z3885,Z6801⟩,⟨(R u94 (R u90 Z1340 90) 94),Z2748,(R (R Z5005 u76 76) u93 93),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u43 Z1801 43),Z3179,(R Z5305 u126 126),(R u43 Z1801 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1853,Z3220,(R (R Z5352 u84 84) u93 93)⟩,⟨Z406,(R u45 (R u43 Z2103 43) 45),Z3632,(R Z5768 u96 96)⟩,⟨Z1009,(R (R Z2483 u80 80) u110 110),(R Z4102 u76 76),Z6822⟩,⟨Z1361,(R (R Z2784 u86 86) u126 126),(R (R (R Z5010 u76 76) u93 93) u126 126),Z1361⟩⟩,⟨⟨Z88,Z1964,Z3275,(R Z5545 u96 96)⟩,⟨Z724,(R u107 Z2228 107),Z3710,(R (R Z5784 u96 96) u126 126)⟩,⟨Z1172,Z2522,(R (R Z4921 u76 76) u84 84),Z6871⟩,⟨Z1433,Z2864,(R (R Z5028 u76 76) u127 127),Z1433⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z2046,Z3327,(R (R Z5670 u96 96) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2251 43),Z3774,(R Z5865 u127 127)⟩,⟨(R u22 Z1202 22),Z2575,(R (R Z4947 u76 76) u84 84),Z7399⟩,⟨Z1587,(R Z2970 u26 26),(R (R Z5045 u76 76) u126 126),Z1587⟩⟩,⟨⟨(R u8 Z310 8),(R u8 Z2065 8),Z3531,(R (R Z5746 u93 93) u127 127)⟩,⟨(R Z983 u84 84),(R u45 Z2330 45),Z3873,Z6745⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),(R Z2679 u84 84),(R Z4994 u76 76),Z7618⟩,⟨Z1754,Z3098,(R (R Z5258 u93 93) u96 96),Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1862,Z3236,(R (R Z5374 u84 84) u96 96)⟩,⟨Z474,Z2155,Z3656,(R (R Z5772 u96 96) u126 126)⟩,⟨Z1068,(R u49 Z2495 49),(R Z4111 u76 76),Z6826⟩,⟨Z1383,Z2795,(R (R Z5014 u76 76) u96 96),Z1383⟩⟩,⟨⟨(R u65 Z118 65),(R Z1969 u6 6),Z3279,(R (R Z5549 u96 96) u126 126)⟩,⟨(R (R Z774 u77 77) u80 80),(R u107 Z2239 107),Z3719,(R (R (R Z5788 u96 96) u126 126) u127 127)⟩,⟨Z1178,(R u49 Z2531 49),(R Z4929 u76 76),Z7077⟩,⟨Z1483,Z2873,(R Z5033 u76 76),Z1483⟩⟩,⟨⟨(R Z218 u6 6),Z2050,Z3488,(R Z5701 u127 127)⟩,⟨Z883,(R u107 Z2271 107),Z3828,(R Z5869 u126 126)⟩,⟨Z1206,(R u113 Z2605 113),(R Z4970 u76 76),Z7426⟩,⟨Z1592,(R u43 Z3009 43),(R (R Z5049 u76 76) u126 126),Z1592⟩⟩,⟨⟨Z343,(R u8 Z2069 8),Z3555,(R Z5755 u96 96)⟩,⟨Z990,(R u45 Z2335 45),Z3877,Z6781⟩,⟨(R Z1275 u26 26),(R u113 Z2712 113),(R Z4998 u76 76),Z7672⟩,⟨Z1775,Z3102,(R Z5270 u96 96),Z1775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1887,Z3267,(R (R Z5378 u84 84) u96 96)⟩,⟨(R u107 Z556 107),Z2178,Z3677,(R Z5776 u96 96)⟩,⟨(R (R Z1093 u86 86) u93 93),(R u113 Z2506 113),(R Z4216 u96 96),Z6844⟩,⟨Z1410,Z2807,(R (R Z5018 u76 76) u96 96),Z1410⟩⟩,⟨⟨Z141,(R u70 Z1988 70),Z3284,(R Z5579 u126 126)⟩,⟨(R u16 (R u8 Z785 8) 16),(R u43 Z2243 43),Z3756,(R (R Z5816 u126 126) u127 127)⟩,⟨Z1182,(R u113 Z2551 113),(R Z4933 u76 76),Z7102⟩,⟨Z1574,Z2882,(R Z5037 u76 76),Z1574⟩⟩,⟨⟨(R u65 Z239 65),Z2055,Z3498,(R (R Z5711 u93 93) u96 96)⟩,⟨(R (R Z932 u84 84) u86 86),(R u45 Z2299 45),Z3842,Z5982⟩,⟨(R u22 Z1214 22),Z2645,(R Z4974 u76 76),Z7504⟩,⟨(R u16 Z1631 16),Z3065,(R (R Z5053 u76 76) u127 127),(R u16 Z1631 16)⟩⟩,⟨⟨(R Z347 u72 72),Z2080,Z3575,(R (R Z5759 u96 96) u126 126)⟩,⟨Z995,(R u45 (R u43 Z2394 43) 45),Z3882,Z6794⟩,⟨(R u90 Z1283 90),(R u113 Z2726 113),(R (R (R Z5002 u76 76) u93 93) u96 96),Z7821⟩,⟨Z1781,(R u45 Z3115 45),(R Z5274 u96 96),Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z1905 45),Z3271,(R Z5408 u84 84)⟩,⟨(R u16 Z577 16),(R (R Z2206 u74 74) u110 110),Z3683,(R Z5780 u96 96)⟩,⟨(R u22 Z1108 22),(R u113 Z2514 113),(R Z4572 u96 96),Z6867⟩,⟨Z1420,(R Z2837 u127 127),(R Z5024 u76 76),Z1420⟩⟩,⟨⟨(R u8 Z159 8),Z2020,Z3317,(R Z5664 u96 96)⟩,⟨(R u16 (R u8 Z797 8) 16),(R u43 Z2247 43),Z3763,(R Z5855 u126 126)⟩,⟨Z1188,(R u113 Z2555 113),(R (R (R Z4942 u76 76) u84 84) u96 96),Z7163⟩,⟨Z1582,Z2946,(R (R Z5041 u76 76) u127 127),Z1582⟩⟩,⟨⟨Z300,(R u8 Z2059 8),Z3506,(R (R (R Z5715 u93 93) u96 96) u126 126)⟩,⟨Z958,(R u45 Z2310 45),Z3860,Z6454⟩,⟨(R u8 Z1218 8),Z2665,(R (R Z4978 u76 76) u127 127),Z7572⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3077,(R (R Z5198 u84 84) u96 96),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u8 Z360 8),Z2087,Z3613,(R Z5764 u96 96)⟩,⟨Z1002,(R u109 (R u107 Z2421 107) 109),Z3886,Z6806⟩,⟨(R u94 (R u90 Z1344 90) 94),(R u22 Z2749 22),(R (R Z5006 u76 76) u93 93),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u43 Z1802 43),(R Z3180 u30 30),(R Z5328 u84 84),(R u43 Z1802 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12526 ok12526)
