import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35034 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 6886012574026480702) (lf 3589) (lf 3589)) (node (lf 31050257063) (lf 24199063576) (lf 31050257063) (lf 31050257063)) (node (lf 33737762475) (lf 14522662278152) (lf 33737762475) (lf 33737762475)) (node (lf 52837) (lf 9023436949084180) (lf 52837) (lf 52837))) (node (node (lf 9808654857) (lf 215327) (lf 9808654857) (lf 9808654857)) (node (lf 31590276779) (lf 33330098216) (lf 31590276779) (lf 31590276779)) (node (lf 8950050333482142) (lf 6694807132445704) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 31773257) (lf 14316489175082) (lf 31773257) (lf 31773257))) (node (node (lf 25103) (lf 214359) (lf 25103) (lf 25103)) (node (lf 8386960926004390) (lf 33878505556) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31325522569) (lf 9023160460562440) (lf 31325522569) (lf 31325522569)) (node (lf 33873457) (lf 16386939738168) (lf 33873457) (lf 33873457))) (node (node (lf 14863981684872) (lf 45696558) (lf 14863981684872) (lf 14863981684872)) (node (lf 32930883237) (lf 8951009304419368) (lf 32930883237) (lf 32930883237)) (node (lf 32940337861) (lf 8385581955961870) (lf 32940337861) (lf 32940337861)) (lf 66973415))) (node (node (node (lf 83591) (lf 33881725) (lf 83591) (lf 83591)) (node (lf 14103629349) (lf 12392631134232) (lf 14103629349) (lf 14103629349)) (node (lf 97855) (lf 14522670142502) (lf 97855) (lf 97855)) (node (lf 118467) (lf 12254093272100) (lf 118467) (lf 118467))) (node (node (lf 7084555) (lf 204075) (lf 7084555) (lf 7084555)) (node (lf 12117892221068) (lf 25010140206) (lf 12117892221068) (lf 12117892221068)) (node (lf 17068593) (lf 5992768952880136) (lf 17068593) (lf 17068593)) (node (lf 29153899) (lf 8386136275182640) (lf 29153899) (lf 29153899))) (node (node (lf 39660179) (lf 203117) (lf 39660179) (lf 39660179)) (node (lf 25950510761) (lf 17065557159966) (lf 25950510761) (lf 25950510761)) (node (lf 53316237) (lf 8383657542163468) (lf 53316237) (lf 53316237)) (node (lf 32302643) (lf 9023170124238928) (lf 32302643) (lf 32302643))) (node (node (lf 25677344399) (lf 65095288) (lf 25677344399) (lf 25677344399)) (node (lf 25683650199) (lf 17480562048064) (lf 25683650199) (lf 25683650199)) (node (lf 126681) (lf 8175850111400974) (lf 126681) (lf 126681)) (lf 33485089513))) (node (node (node (lf 9710085) (lf 34560406209) (lf 9710085) (lf 9710085)) (node (lf 14107824649) (lf 8738251655375896) (lf 14107824649) (lf 14107824649)) (node (lf 17062196767) (lf 16246162642992) (lf 17062196767) (lf 17062196767)) (node (lf 28625445) (lf 7331840444631076) (lf 28625445) (lf 28625445))) (node (node (lf 72205) (lf 207161) (lf 72205) (lf 72205)) (node (lf 14910510631) (lf 34138553396) (lf 14910510631) (lf 14910510631)) (node (lf 60134085) (lf 6697143594672136) (lf 60134085) (lf 60134085)) (node (lf 34019333805) (lf 9021516561817648) (lf 34019333805) (lf 34019333805))) (node (node (lf 28635900563) (lf 203659) (lf 28635900563) (lf 28635900563)) (node (lf 24609384083) (lf 8738939655454750) (lf 24609384083) (lf 24609384083)) (node (lf 32132931275) (lf 16374054809612) (lf 32132931275) (lf 32132931275)) (lf 6705727369733253172)) (node (node (lf 87715) (lf 13218609922102) (lf 87715) (lf 87715)) (node (lf 8739122713) (lf 8879679292342318) (lf 8739122713) (lf 8739122713)) (node (lf 111317) (lf 11289873106964) (lf 111317) (lf 111317)) (lf 33355371))) (node (node (node (lf 10231303) (lf 208137) (lf 10231303) (lf 10231303)) (node (lf 15966585310344) (lf 25811255326) (lf 15966585310344) (lf 15966585310344)) (node (lf 34276212399) (lf 5779876012365832) (lf 34276212399) (lf 34276212399)) (node (lf 29151847) (lf 9019316196368422) (lf 29151847) (lf 29151847))) (node (node (lf 27824823943) (lf 211273) (lf 27824823943) (lf 27824823943)) (node (lf 23802498703) (lf 26893914176) (lf 23802498703) (lf 23802498703)) (node (lf 14112033289) (lf 16785836371976) (lf 14112033289) (lf 14112033289)) (node (lf 34288291535) (lf 8386961177345074) (lf 34288291535) (lf 34288291535))) (node (node (lf 40185479) (lf 217471) (lf 40185479) (lf 40185479)) (node (lf 7664330277) (lf 6345166727175208) (lf 7664330277) (lf 7664330277)) (node (lf 41551) (lf 9023985631160332) (lf 41551) (lf 41551)) (lf 8883537143515348)) (node (node (lf 30781295237) (lf 14595423774792) (lf 30781295237) (lf 30781295237)) (node (lf 5624718865320142888) (lf 8740317266225206) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 108235) (lf 8597238751192084) (lf 108235) (lf 108235)) (lf 33880685)))) (node (node (node (node (lf 9735) (lf 34560931519) (lf 9735) (lf 9735)) (node (lf 31052357287) (lf 26883428376) (lf 31052357287) (lf 31052357287)) (node (lf 17205419660442) (lf 14527762571272) (lf 17205419660442) (lf 17205419660442)) (node (lf 58983) (lf 11429459545124) (lf 58983) (lf 58983))) (node (node (lf 27022135943) (lf 202021) (lf 27022135943) (lf 27022135943)) (node (lf 8245948021818506) (lf 47274036) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 17071665) (lf 8383657005292552) (lf 17071665) (lf 17071665)) (node (lf 6489412817325690920) (lf 9020278805920810) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 12851721) (lf 215387) (lf 12851721) (lf 12851721)) (node (lf 90673) (lf 34157427836) (lf 90673) (lf 90673)) (node (lf 7614145052117128) (lf 8601360309214216) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28627505) (lf 8388199738548286) (lf 28627505) (lf 28627505))) (node (node (lf 29031213192) (lf 51211318) (lf 29031213192) (lf 29031213192)) (node (lf 32796664996) (lf 12530343767086) (lf 32796664996) (lf 32796664996)) (node (lf 16796599297220) (lf 7330463102296078) (lf 16796599297220) (lf 16796599297220)) (lf 127609))) (node (node (node (lf 99979) (lf 33881665) (lf 99979) (lf 99979)) (node (lf 7661178377) (lf 14179337542680) (lf 7661178377) (lf 7661178377)) (node (lf 17062723131) (lf 28364533802) (lf 17062723131) (lf 17062723131)) (node (lf 120483) (lf 8386134664569892) (lf 120483) (lf 120483))) (node (node (lf 11286027) (lf 220463) (lf 11286027) (lf 11286027)) (node (lf 16241060825228) (lf 28499814446) (lf 16241060825228) (lf 16241060825228)) (node (lf 67207870) (lf 7329775102217224) (lf 67207870) (lf 67207870)) (node (lf 62773995) (lf 16241447170096) (lf 62773995) (lf 62773995))) (node (node (lf 47001235) (lf 205711) (lf 47001235) (lf 47001235)) (node (lf 25816292524) (lf 6767377853209630) (lf 25816292524) (lf 25816292524)) (node (lf 62235277) (lf 7330050516997132) (lf 62235277) (lf 62235277)) (node (lf 65924851) (lf 9023582441102416) (lf 65924851) (lf 65924851))) (node (node (lf 25543126158) (lf 66160252) (lf 25543126158) (lf 25543126158)) (node (lf 25683644055) (lf 6556686083450926) (lf 25683644055) (lf 25683644055)) (node (lf 108183) (lf 8387368662370318) (lf 108183) (lf 108183)) (lf 33484559065))) (node (node (node (lf 39129733) (lf 197891) (lf 39129733) (lf 39129733)) (node (lf 31317118629) (lf 8739488605966360) (lf 31317118629) (lf 31317118629)) (node (lf 17062190623) (lf 31999188024) (lf 17062190623) (lf 17062190623)) (node (lf 62247653) (lf 8317827504185380) (lf 62247653) (lf 62247653))) (node (node (lf 23122482308) (lf 205117) (lf 23122482308) (lf 23122482308)) (node (lf 8468057615) (lf 27696602166) (lf 8468057615) (lf 8468057615)) (node (lf 8036632260609156) (lf 8385993467518984) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62245549) (lf 9023165829271600) (lf 62245549) (lf 62245549))) (node (node (lf 28635900549) (lf 215971) (lf 28635900549) (lf 28635900549)) (node (lf 32662447763) (lf 7473264323501086) (lf 32662447763) (lf 32662447763)) (node (lf 32132931215) (lf 9020274779388940) (lf 32132931215) (lf 32132931215)) (lf 34021435093)) (node (node (lf 10277415441155076) (lf 17480967322678) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 16255315481) (lf 8880641365023790) (lf 16255315481) (lf 16255315481)) (node (lf 111305) (lf 8596276678510612) (lf 111305) (lf 111305)) (lf 66451179))) (node (node (node (lf 52236935) (lf 208141) (lf 52236935) (lf 52236935)) (node (lf 10488934797427722) (lf 33327476766) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 34275686071) (lf 9638995040264) (lf 34275686071) (lf 34275686071)) (node (lf 64869095) (lf 17614499770406) (lf 64869095) (lf 64869095))) (node (node (lf 14177456166022) (lf 218441) (lf 14177456166022) (lf 14177456166022)) (node (lf 32124526223) (lf 33873262656) (lf 32124526223) (lf 32124526223)) (node (lf 5912387393181747208) (lf 8386955540200456) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 17486886587598) (lf 9023166097707058) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 41758343) (lf 51195928) (lf 41758343) (lf 41758343)) (node (lf 30698035) (lf 8948810281147432) (lf 30698035) (lf 30698035)) (node (lf 54894281) (lf 7329638468569102) (lf 54894281) (lf 54894281)) (lf 8883330578753716)) (node (node (lf 8033879178167428) (lf 14596229081166) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5624718865319612440) (lf 8950049647657018) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 104091) (lf 15962810118164) (lf 104091) (lf 104091)) (lf 34560407285)))) (node (node (node (node (lf 4650039322884967428) (lf 34290392767) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8104935923207842) (lf 33862776856) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 32801339) (lf 14522663326732) (lf 32801339) (lf 32801339)) (node (lf 6381115388755739682) (lf 9018628733160484) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 11565309168772) (lf 197927) (lf 11565309168772) (lf 11565309168772)) (node (lf 31856089771) (lf 52516936) (lf 31856089771) (lf 31856089771)) (node (lf 17071673) (lf 5851894024521736) (lf 17071673) (lf 17071673)) (node (lf 33481411241) (lf 8388197054193706) (lf 33481411241) (lf 33481411241))) (node (node (lf 21258765) (lf 209251) (lf 21258765) (lf 21258765)) (node (lf 17064495) (lf 6766965536346142) (lf 17064495) (lf 17064495)) (node (lf 8177645701662856) (lf 5850382732893196) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33870417) (lf 9023992342046782) (lf 33870417) (lf 33870417))) (node (node (lf 49102491) (lf 51216448) (lf 49102491) (lf 49102491)) (node (lf 93751) (lf 13218343845940) (lf 93751) (lf 93751)) (node (lf 45639) (lf 8175025477673998) (lf 45639) (lf 45639)) (lf 17345860153))) (node (node (node (lf 68101) (lf 33878593) (lf 68101) (lf 68101)) (node (lf 6587435529) (lf 6415533324393496) (lf 6587435529) (lf 6587435529)) (node (lf 8740691487) (lf 15971283161130) (lf 8740691487) (lf 8740691487)) (node (lf 8530729332999330) (lf 15964957601828) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 44898955) (lf 205107) (lf 44898955) (lf 44898955)) (node (lf 8468586027) (lf 24474840116) (lf 8468586027) (lf 8468586027)) (node (lf 101059) (lf 6204150064894984) (lf 101059) (lf 101059)) (node (lf 62772939) (lf 8598067143015472) (lf 62772939) (lf 62772939))) (node (node (lf 11422411283) (lf 216433) (lf 11422411283) (lf 11422411283)) (node (lf 7933291059) (lf 6556821374921758) (lf 7933291059) (lf 7933291059)) (node (lf 16245766850700) (lf 6908250365648908) (lf 16245766850700) (lf 16245766850700)) (node (lf 125557) (lf 9023585662327912) (lf 125557) (lf 125557))) (node (node (lf 33311) (lf 17343522076702) (lf 33311) (lf 33311)) (node (lf 16930540709014) (lf 8949223403317294) (lf 16930540709014) (lf 16930540709014)) (node (lf 16934037458070) (lf 8389842563551246) (lf 16934037458070) (lf 16934037458070)) (lf 17625670871256))) (node (node (node (lf 43326085) (lf 201987) (lf 43326085) (lf 43326085)) (node (lf 23800924809) (lf 8951419473799192) (lf 23800924809) (lf 23800924809)) (node (lf 25954186935) (lf 16383606840388) (lf 25954186935) (lf 25954186935)) (node (lf 64346853) (lf 8389845516341284) (lf 64346853) (lf 64346853))) (node (node (lf 20725263) (lf 209815) (lf 20725263) (lf 20725263)) (node (lf 5444222897855681574) (lf 34139077686) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 60658375) (lf 7330599735944200) (lf 60658375) (lf 60658375)) (node (lf 29152847) (lf 9023578146135088) (lf 29152847) (lf 29152847))) (node (node (lf 7471476828873860) (lf 201607) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 32664020627) (lf 8951420279105566) (lf 32664020627) (lf 32664020627)) (node (lf 16383207118022) (lf 8317824282959884) (lf 16383207118022) (lf 16383207118022)) (lf 34022484661)) (node (node (lf 10280715586651140) (lf 13770118172736) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 7664325145) (lf 8739904680926260) (lf 7664325145) (lf 7664325145)) (node (lf 56988313) (lf 12114506833940) (lf 56988313) (lf 56988313)) (lf 66975419))) (node (node (node (lf 43855495) (lf 216337) (lf 43855495) (lf 43855495)) (node (lf 5372024291182003210) (lf 23397948456) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25683648159) (lf 8313150821636104) (lf 25683648159) (lf 25683648159)) (node (lf 62770887) (lf 8317827772620838) (lf 62770887) (lf 62770887))) (node (node (lf 7259959083209862) (lf 215375) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25681548943) (lf 33338486856) (lf 25681548943) (lf 25681548943)) (node (lf 27030030985) (lf 8177086256685064) (lf 27030030985) (lf 27030030985)) (node (lf 17486885526702) (lf 17618526308408) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 78361) (lf 17068642594840) (lf 78361) (lf 78361)) (node (lf 14969365) (lf 8949360036965416) (lf 14969365) (lf 14969365)) (node (lf 108227) (lf 6203875992292366) (lf 108227) (lf 108227)) (lf 31780407)) (node (node (lf 7394316839) (lf 17345813477460) (lf 7394316839) (lf 7394316839)) (node (lf 15492651) (lf 8880643780942912) (lf 15492651) (lf 15492651)) (node (lf 48719) (lf 9020275853130772) (lf 48719) (lf 48719)) (lf 34426189044)))) (node (node (node (node (lf 83589) (lf 17626476174526) (lf 83589) (lf 83589)) (node (lf 86569) (lf 8947708622027800) (lf 86569) (lf 86569)) (node (lf 21732014453812) (lf 14522665423892) (lf 21732014453812) (lf 21732014453812)) (node (lf 117443) (lf 7330466055086116) (lf 117443) (lf 117443))) (node (node (lf 13766483841670) (lf 216361) (lf 13766483841670) (lf 13766483841670)) (node (lf 23801973389) (lf 66148476) (lf 23801973389) (lf 23801973389)) (node (lf 33849913) (lf 7329637663262728) (lf 33849913) (lf 33849913)) (node (lf 16042568028328) (lf 12255703884848) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 41521) (lf 207209) (lf 41521) (lf 41521)) (node (lf 25129) (lf 8948396622106654) (lf 25129) (lf 25129)) (node (lf 54892229) (lf 6694807669316620) (lf 54892229) (lf 54892229)) (node (lf 12956659812966448) (lf 9023580830489668) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 81439) (lf 54101582) (lf 81439) (lf 81439)) (node (lf 8470160935) (lf 13219149152314) (lf 8470160935) (lf 8470160935)) (node (lf 36375) (lf 16236883767310) (lf 36375) (lf 36375)) (lf 6777679273082794040))) (node (node (node (lf 18092549) (lf 67501817) (lf 18092549) (lf 18092549)) (node (lf 14103628297) (lf 8737701899557912) (lf 14103628297) (lf 14103628297)) (node (lf 8471211551) (lf 17620550615082) (lf 8471211551) (lf 8471211551)) (node (lf 27576901) (lf 17614231334948) (lf 27576901) (lf 27576901))) (node (node (lf 53288587) (lf 220471) (lf 53288587) (lf 53288587)) (node (lf 6589009423) (lf 27696077876) (lf 6589009423) (lf 6589009423)) (node (lf 11406618186253316) (lf 7330049980126216) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 8812479994762410) (lf 8177091625394224) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9716666117399556) (lf 200053) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 5516420955310679586) (lf 6768202486936606) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 106063) (lf 8175025209238540) (lf 106063) (lf 106063)) (lf 16807930421)) (node (node (lf 22051) (lf 13217511014446) (lf 22051) (lf 22051)) (node (lf 7664855593) (lf 8738254608165934) (lf 7664855593) (lf 7664855593)) (node (lf 23374361) (lf 8601361114520590) (lf 23374361) (lf 23374361)) (lf 128635))) (node (node (node (lf 51726981) (lf 207763) (lf 51726981) (lf 51726981)) (node (lf 12117354301576) (lf 23395327006) (lf 12117354301576) (lf 12117354301576)) (node (lf 25954184879) (lf 16798746208360) (lf 25954184879) (lf 25954184879)) (node (lf 64342693) (lf 9023439096567844) (lf 64342693) (lf 64342693))) (node (node (lf 23529856651) (lf 202053) (lf 23529856651) (lf 23529856651)) (node (lf 25682075307) (lf 28502960186) (lf 25682075307) (lf 25682075307)) (node (lf 8106588688450694) (lf 14311925772296) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29138479) (lf 16241715605554) (lf 29138479) (lf 29138479))) (node (node (lf 14430743) (lf 210303) (lf 14430743) (lf 14430743)) (node (lf 8527424074368146) (lf 11980318465064) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 16383071587470) (lf 8600948529221644) (lf 16383071587470) (lf 16383071587470)) (lf 34021427925)) (node (node (lf 24337795717) (lf 17068653080640) (lf 24337795717) (lf 24337795717)) (node (lf 16257413673) (lf 8879268049220662) (lf 16257413673) (lf 16257413673)) (node (lf 42523) (lf 8385995078131732) (lf 42523) (lf 42523)) (lf 129661))) (node (node (node (lf 19141127) (lf 202005) (lf 19141127) (lf 19141127)) (node (lf 25144153739) (lf 25813876776) (lf 25144153739) (lf 25144153739)) (node (lf 6768549873409182) (lf 5850382196022280) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 8671741968485542) (lf 9023576803957798) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 21241357) (lf 212309) (lf 21241357) (lf 21241357)) (node (lf 32128196263) (lf 33340059726) (lf 32128196263) (lf 32128196263)) (node (lf 31327621829) (lf 9021511193108488) (lf 31327621829) (lf 31327621829)) (node (lf 29153841) (lf 16248963387448) (lf 29153841) (lf 29153841))) (node (node (lf 14955017) (lf 44123688) (lf 14955017) (lf 14955017)) (node (lf 13912597) (lf 8879678487035944) (lf 13912597) (lf 13912597)) (node (lf 15725791765) (lf 9018625780370446) (lf 15725791765) (lf 15725791765)) (lf 65400551)) (node (node (lf 5299825683971458054) (lf 21246262296) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33738815155) (lf 8740319682144328) (lf 33738815155) (lf 33738815155)) (node (lf 67219664) (lf 8389843368857620) (lf 67219664) (lf 67219664)) (lf 130687))))) (node (node (node (node (node (lf 5637) (lf 6886012573489609790) (lf 5637) (lf 5637)) (node (lf 24606232199) (lf 24467500056) (lf 24606232199) (lf 24606232199)) (node (lf 13081846043802) (lf 18275397640) (lf 13081846043802) (lf 13081846043802)) (node (lf 54885) (lf 9023574388038676) (lf 54885) (lf 54885))) (node (node (lf 4758337233296296964) (lf 218399) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6556273527833738) (lf 33866971176) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8949980942916766) (lf 7328125834763272) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 31773225) (lf 15965762908202) (lf 31773225) (lf 31773225))) (node (node (lf 41487) (lf 217431) (lf 41487) (lf 41487)) (node (lf 8385998717799566) (lf 34146942036) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31329723081) (lf 8390116636153864) (lf 31329723081) (lf 31329723081)) (node (lf 29139505) (lf 17624968783928) (lf 29139505) (lf 29139505))) (node (node (lf 29031214228) (lf 47269428) (lf 29031214228) (lf 29031214228)) (node (lf 32930883221) (lf 8740315387177000) (lf 32930883221) (lf 32930883221)) (node (lf 29181184661) (lf 12113701527566) (lf 29181184661) (lf 29181184661)) (lf 66973367))) (node (node (node (lf 99975) (lf 17347443265) (lf 99975) (lf 99975)) (node (lf 7663276583) (lf 12530070088728) (lf 7663276583) (lf 7663276583)) (node (lf 8740697655) (lf 16383598976038) (lf 8740697655) (lf 8740697655)) (node (lf 118435) (lf 6697284791723044) (lf 118435) (lf 118435))) (node (node (lf 11278859) (lf 207147) (lf 11278859) (lf 11278859)) (node (lf 16241464267940) (lf 25815449646) (lf 16241464267940) (lf 16241464267940)) (node (lf 33849913) (lf 6203875186985992) (lf 33849913) (lf 33849913)) (node (lf 32299627) (lf 13080339181616) (lf 32299627) (lf 32299627))) (node (node (lf 40708755) (lf 204141) (lf 40708755) (lf 40708755)) (node (lf 25950509737) (lf 17477874023454) (lf 25950509737) (lf 25950509737)) (node (lf 62232205) (lf 8172963624921100) (lf 62232205) (lf 62232205)) (node (lf 64875251) (lf 8390126299830352) (lf 64875251) (lf 64875251))) (node (node (lf 21381065870) (lf 65073219) (lf 21381065870) (lf 21381065870)) (node (lf 33201942195) (lf 17350639286392) (lf 33201942195) (lf 33201942195)) (node (lf 111255) (lf 8386956345506830) (lf 111255) (lf 111255)) (lf 34559356649))) (node (node (node (lf 18098693) (lf 67500737) (lf 18098693) (lf 18098693)) (node (lf 5335924988247820296) (lf 8949357889481752) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 8470158879) (lf 16383601597488) (lf 8470158879) (lf 8470158879)) (node (lf 30722629) (lf 8387371615160356) (lf 30722629) (lf 30722629))) (node (node (lf 35973764100) (lf 198973) (lf 35973764100) (lf 35973764100)) (node (lf 8468059663) (lf 25012237366) (lf 8468059663) (lf 8468059663)) (node (lf 52791941) (lf 7330462296989704) (lf 52791941) (lf 52791941)) (node (lf 62248621) (lf 8319478382252080) (lf 62248621) (lf 62248621))) (node (node (lf 24333593221) (lf 211321) (lf 24333593221) (lf 24333593221)) (node (lf 32662973107) (lf 8950045889560606) (lf 32662973107) (lf 32662973107)) (node (lf 28105873039) (lf 17611010109452) (lf 28105873039) (lf 28105873039)) (lf 34022484723)) (node (node (lf 91811) (lf 13426115510326) (lf 91811) (lf 91811)) (node (lf 16257413687) (lf 8950048037044270) (lf 16257413687) (lf 16257413687)) (node (lf 56994505) (lf 6696320571557908) (lf 56994505) (lf 56994505)) (lf 33355323))) (node (node (node (lf 37556871) (lf 198925) (lf 37556871) (lf 37556871)) (node (lf 15966585309320) (lf 26885001246) (lf 15966585309320) (lf 15966585309320)) (node (lf 34276212383) (lf 5850244757067784) (lf 34276212383) (lf 34276212383)) (node (lf 27577895) (lf 13078997004326) (lf 27577895) (lf 27577895))) (node (node (lf 27829018247) (lf 213321) (lf 27829018247) (lf 27829018247)) (node (lf 32124526247) (lf 27699223616) (lf 32124526247) (lf 32124526247)) (node (lf 14114132489) (lf 17610473238536) (lf 14114132489) (lf 14114132489)) (node (lf 34288291503) (lf 8598067411450930) (lf 34288291503) (lf 34288291503))) (node (node (lf 48050839) (lf 219519) (lf 48050839) (lf 48050839)) (node (lf 7664330261) (lf 6415535471877160) (lf 7664330261) (lf 7664330261)) (node (lf 41545) (lf 8384070127462414) (lf 41545) (lf 41545)) (lf 8883537143515316)) (node (node (lf 30783392389) (lf 17069324955720) (lf 30783392389) (lf 30783392389)) (node (lf 5624718865320142872) (lf 8951423500331062) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 128723) (lf 9019451219403796) (lf 128723) (lf 128723)) (lf 32828013)))) (node (node (node (node (lf 34311) (lf 34560929519) (lf 34311) (lf 34311)) (node (lf 31050256007) (lf 27688737816) (lf 31050256007) (lf 31050256007)) (node (lf 17205014647962) (lf 15971274248200) (lf 17205014647962) (lf 17205014647962)) (node (lf 52803) (lf 6696460157996068) (lf 52803) (lf 52803))) (node (node (lf 22722974341) (lf 204069) (lf 22722974341) (lf 22722974341)) (node (lf 8245948290253962) (lf 47798326) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 33343) (lf 10188750858248) (lf 33343) (lf 33343)) (node (lf 33481412297) (lf 9020691122784298) (lf 33481412297) (lf 33481412297))) (node (node (lf 21240329) (lf 207763) (lf 21240329) (lf 21240329)) (node (lf 12869161) (lf 6133646834028574) (lf 12869161) (lf 12869161)) (node (lf 8177095005538440) (lf 9023572777425928) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33872465) (lf 8389849006002238) (lf 33872465) (lf 33872465))) (node (node (lf 15482395) (lf 48842298) (lf 15482395) (lf 15482395)) (node (lf 32796664980) (lf 12805221676078) (lf 32796664980) (lf 32796664980)) (node (lf 14872050501780) (lf 8174888038719502) (lf 14872050501780) (lf 14872050501780)) (lf 17345866345))) (node (node (node (lf 83603) (lf 33880697) (lf 83603) (lf 83603)) (node (lf 14107824679) (lf 14591654406168) (lf 14107824679) (lf 14107824679)) (node (lf 8740695599) (lf 14525355555882) (lf 8740695599) (lf 8740695599)) (node (lf 124611) (lf 8597240898675748) (lf 124611) (lf 124611))) (node (node (lf 19682827) (lf 197939) (lf 19682827) (lf 19682827)) (node (lf 16241464264844) (lf 33331671086) (lf 16241464264844) (lf 16241464264844)) (node (lf 34410429616) (lf 8174200038640648) (lf 34410429616) (lf 34410429616)) (node (lf 65919723) (lf 16378886647856) (lf 65919723) (lf 65919723))) (node (node (lf 47003283) (lf 211313) (lf 47003283) (lf 47003283)) (node (lf 25816292520) (lf 7259959066123294) (lf 25816292520) (lf 25816292520)) (node (lf 62229133) (lf 8174475453420556) (lf 62229133) (lf 62229133)) (node (lf 64874163) (lf 8390129521055848) (lf 64874163) (lf 64874163))) (node (node (lf 13078081645710) (lf 66668158) (lf 13078081645710) (lf 13078081645710)) (node (lf 33201942183) (lf 6767792317556782) (lf 33201942183) (lf 33201942183)) (node (lf 126663) (lf 8177087061991438) (lf 126663) (lf 126663)) (lf 34559349465))) (node (node (node (lf 43324037) (lf 199555) (lf 43324037) (lf 43324037)) (node (lf 23800925833) (lf 7473263518194712) (lf 23800925833) (lf 23800925833)) (node (lf 5730834862954798110) (lf 15971288404030) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 64344805) (lf 8388196248887332) (lf 64344805) (lf 64344805))) (node (node (lf 73231) (lf 208189) (lf 73231) (lf 73231)) (node (lf 14914706983) (lf 28501911606) (lf 14914706983) (lf 14914706983)) (node (lf 101959) (lf 8597099701624840) (lf 101959) (lf 101959)) (node (lf 66443949) (lf 8390122004863024) (lf 66443949) (lf 66443949))) (node (node (lf 12389946041476) (lf 217465) (lf 12389946041476) (lf 12389946041476)) (node (lf 25146779283) (lf 8739901728136222) (lf 25146779283) (lf 25146779283)) (node (lf 27836386959) (lf 8176262159829004) (lf 27836386959) (lf 27836386959)) (lf 34021435061)) (node (node (lf 10280715587439138) (lf 13219146793018) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 8739121705) (lf 8883527583068206) (lf 8739121705) (lf 8739121705)) (node (lf 127705) (lf 9018626585676820) (lf 127705) (lf 127705)) (lf 66451131))) (node (node (node (lf 39657095) (lf 197903) (lf 39657095) (lf 39657095)) (node (lf 10492234943714850) (lf 33864349726) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 25684696735) (lf 6694669693491208) (lf 25684696735) (lf 25684696735)) (node (lf 61198023) (lf 8175853332626470) (lf 61198023) (lf 61198023))) (node (node (lf 14179603649670) (lf 221513) (lf 14179603649670) (lf 14179603649670)) (node (lf 25681548967) (lf 34141699136) (lf 25681548967) (lf 25681548967)) (node (lf 5912387943877872648) (lf 9020274242518024) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17486886587566) (lf 8390122273298482) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 48053911) (lf 13423691717656) (lf 48053911) (lf 48053911)) (node (lf 7126927893) (lf 6767928951204904) (lf 7126927893) (lf 7126927893)) (node (lf 107209) (lf 8174063404992526) (lf 107209) (lf 107209)) (lf 8883537139837108)) (node (node (lf 8034428933981316) (lf 17070130262094) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 95803) (lf 7261750335934528) (lf 95803) (lf 95803)) (node (lf 128667) (lf 16787446984724) (lf 128667) (lf 128667)) (lf 34023009005)))) (node (node (node (node (lf 69253) (lf 17626477227246) (lf 69253) (lf 69253)) (node (lf 8104385361822854) (lf 34131213336) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 32798261) (lf 16383592160268) (lf 32798261) (lf 32798261)) (node (lf 118501) (lf 9018903611069476) (lf 118501) (lf 118501))) (node (node (lf 13764332424324) (lf 200999) (lf 13764332424324) (lf 13764332424324)) (node (lf 23264578189) (lf 54089806) (lf 23264578189) (lf 23264578189)) (node (lf 17331158585) (lf 6203737748031496) (lf 17331158585) (lf 17331158585)) (node (lf 31332864681) (lf 9023165023965226) (lf 31332864681) (lf 31332864681))) (node (node (lf 25097) (lf 199017) (lf 25097) (lf 25097)) (node (lf 25135) (lf 7048440515153950) (lf 25135) (lf 25135)) (node (lf 106187) (lf 5991120222297100) (lf 106187) (lf 106187)) (node (lf 33870385) (lf 8317831799152708) (lf 33870385) (lf 33870385))) (node (node (lf 49100435) (lf 52512328) (lf 49100435) (lf 49100435)) (node (lf 8470687283) (lf 12806295417910) (lf 8470687283) (lf 8470687283)) (node (lf 61017) (lf 13075775778830) (lf 61017) (lf 61017)) (lf 6777925770117435480))) (node (node (node (lf 3412485) (lf 34560932601) (lf 3412485) (lf 3412485)) (node (lf 14105727525) (lf 6767377047903256) (lf 14105727525) (lf 14105727525)) (node (lf 17062723119) (lf 16246161070122) (lf 17062723119) (lf 17062723119)) (node (lf 117349) (lf 16239836557348) (lf 117349) (lf 117349))) (node (node (lf 53287563) (lf 210231) (lf 53287563) (lf 53287563)) (node (lf 6589011471) (lf 25011713076) (lf 6589011471) (lf 6589011471)) (node (lf 102083) (lf 11700579357704) (lf 102083) (lf 102083)) (node (lf 62772907) (lf 8176266991667248) (lf 62772907) (lf 62772907))) (node (node (lf 11422413333) (lf 218023) (lf 11422413333) (lf 11422413333)) (node (lf 15449483827) (lf 6767927609027614) (lf 15449483827) (lf 15449483827)) (node (lf 31730013324) (lf 7330462833860620) (lf 31730013324) (lf 31730013324)) (node (lf 16808995413) (lf 9023997979191400) (lf 16808995413) (lf 16808995413))) (node (node (lf 33305) (lf 13423695911976) (lf 33305) (lf 33305)) (node (lf 16929599868054) (lf 6556823522405422) (lf 16929599868054) (lf 16929599868054)) (node (lf 111193) (lf 9023161265868814) (lf 111193) (lf 111193)) (lf 17144231350488))) (node (node (node (lf 51714693) (lf 203659) (lf 51714693) (lf 51714693)) (node (lf 31319216805) (lf 8953893374980120) (lf 31319216805) (lf 31319216805)) (node (lf 25954186927) (lf 15971293122640) (lf 25954186927) (lf 25954186927)) (node (lf 62245573) (lf 8600951750447140) (lf 62245573) (lf 62245573))) (node (node (lf 20733455) (lf 222127) (lf 20733455) (lf 20733455)) (node (lf 5444222897855681550) (lf 25818595386) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 60661447) (lf 8175024672367624) (lf 60661447) (lf 60661447)) (node (lf 29152815) (lf 13080607617074) (lf 29152815) (lf 29152815))) (node (node (lf 14592727393412) (lf 212349) (lf 14592727393412) (lf 14592727393412)) (node (lf 6556824359486610) (lf 8883525435584542) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 14321487285390) (lf 8388193027661836) (lf 14321487285390) (lf 14321487285390)) (lf 33484557013)) (node (node (lf 24338846373) (lf 14182024780864) (lf 24338846373) (lf 24338846373)) (node (lf 16255314473) (lf 8951010915032116) (lf 16255314473) (lf 16255314473)) (node (lf 65385113) (lf 7330463907602452) (lf 65385113) (lf 65385113)) (lf 65922747))) (node (node (node (lf 52252295) (lf 220433) (lf 52252295) (lf 52252295)) (node (lf 25144679083) (lf 24203257896) (lf 25144679083) (lf 25144679083)) (node (lf 34275684015) (lf 8383519566338056) (lf 34275684015) (lf 34275684015)) (node (lf 62770855) (lf 8388196517322790) (lf 62770855) (lf 62770855))) (node (node (lf 3938825) (lf 216399) (lf 3938825) (lf 3938825)) (node (lf 32128196267) (lf 33875359816) (lf 32128196267) (lf 32128196267)) (node (lf 31327621831) (lf 8317823746088968) (lf 31327621831) (lf 31327621831)) (node (lf 29153897) (lf 15970863194168) (lf 29153897) (lf 29153897))) (node (node (lf 6564361) (lf 17343520503832) (lf 6564361) (lf 6564361)) (node (lf 30700085) (lf 8949634914874408) (lf 30700085) (lf 30700085)) (node (lf 124627) (lf 6696457205206030) (lf 124627) (lf 124627)) (lf 33353271)) (node (node (lf 5298136284355380230) (lf 17483252431956) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8471209515) (lf 8951012525644864) (lf 8471209515) (lf 8471209515)) (node (lf 65119) (lf 8177087867297812) (lf 65119) (lf 65119)) (lf 34426189036)))) (node (node (node (node (lf 99973) (lf 17557085609150) (lf 99973) (lf 99973)) (node (lf 6587436581) (lf 6133646028722200) (lf 6587436581) (lf 6587436581)) (node (lf 42445340730) (lf 14522669618212) (lf 42445340730) (lf 42445340730)) (node (lf 117411) (lf 8174890991509540) (lf 117411) (lf 117411))) (node (node (lf 13766483841668) (lf 197931) (lf 13766483841668) (lf 13766483841668)) (node (lf 31856089765) (lf 66672766) (lf 31856089765) (lf 31856089765)) (node (lf 33329) (lf 8174062599686152) (lf 33329) (lf 33329)) (node (lf 17073763356840) (lf 7330605104653360) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 9575653212428296) (lf 209257) (lf 9575653212428296) (lf 9575653212428296)) (node (lf 33329) (lf 11980315843614) (lf 33329) (lf 33329)) (node (lf 62235339) (lf 7328126371634188) (lf 62235339) (lf 62235339)) (node (lf 12956659544530992) (lf 8319482677219408) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 16530959) (lf 55658068) (lf 16530959) (lf 16530959)) (node (lf 5588619561984091158) (lf 14181221833786) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6165082517612825622) (lf 16374323245070) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 6777925770114281528))) (node (node (node (lf 5511685) (lf 34560930497) (lf 5511685) (lf 5511685)) (node (lf 7663276553) (lf 8878439388961816) (lf 7663276553) (lf 7663276553)) (node (lf 17062196791) (lf 28366106672) (lf 17062196791) (lf 17062196791)) (node (lf 27576869) (lf 8175853064191012) (lf 27576869) (lf 27576869))) (node (node (lf 44906123) (lf 198969) (lf 44906123) (lf 44906123)) (node (lf 14911036967) (lf 28501387316) (lf 14911036967) (lf 14911036967)) (node (lf 5840189336398889988) (lf 8174474916549640) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 121453) (lf 8317829114798128) (lf 121453) (lf 121453))) (node (node (lf 9716666118187524) (lf 202101) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 5516420680164066322) (lf 8949633572697118) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6020685853485732934) (lf 8597237677450252) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 6705727369736931380)) (node (node (lf 26147) (lf 13426113413166) (lf 26147) (lf 26147)) (node (lf 7664855577) (lf 8878992097569838) (lf 7664855577) (lf 7664855577)) (node (lf 31765065) (lf 9023573582732302) (lf 31765065) (lf 31765065)) (lf 33356411))) (node (node (node (lf 69127) (lf 209815) (lf 69127) (lf 69127)) (node (lf 15966585310372) (lf 24200636446) (lf 15966585310372) (lf 15966585310372)) (node (lf 25954184863) (lf 17623358165075) (lf 25954184863) (lf 25954184863)) (node (lf 60132005) (lf 9023576535522340) (lf 60132005) (lf 60132005))) (node (node (lf 27824823947) (lf 204101) (lf 27824823947) (lf 27824823947)) (node (lf 23802500751) (lf 33334816826) (lf 23802500751) (lf 23802500751)) (node (lf 102985) (lf 15961199505416) (lf 102985) (lf 102985)) (node (lf 17074789935) (lf 16379155083314) (lf 17074789935) (lf 17074789935))) (node (node (lf 14433815) (lf 211867) (lf 14433815) (lf 14433815)) (node (lf 8527424342803602) (lf 12392635328552) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 107089) (lf 9023160997433356) (lf 107089) (lf 107089)) (lf 34021427893)) (node (node (lf 30783394469) (lf 17343530989632) (lf 30783394469) (lf 30783394469)) (node (lf 16257413657) (lf 8949636793922614) (lf 16257413657) (lf 16257413657)) (node (lf 63051) (lf 12251945788436) (lf 63051) (lf 63051)) (lf 32831093))) (node (node (node (lf 10760713) (lf 205077) (lf 10760713) (lf 10760713)) (node (lf 31590275755) (lf 26887622696) (lf 31590275755) (lf 31590275755)) (node (lf 8950050334534830) (lf 5991119685426184) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 119401) (lf 12117459623978) (lf 119401) (lf 119401))) (node (node (lf 7689) (lf 214357) (lf 7689) (lf 7689)) (node (lf 32123997839) (lf 33876932686) (lf 32123997839) (lf 32123997839)) (node (lf 28104297097) (lf 8319473013542920) (lf 28104297097) (lf 28104297097)) (node (lf 33873513) (lf 16386402865208) (lf 33873513) (lf 33873513))) (node (node (lf 20574972553) (lf 51204136) (lf 20574972553) (lf 20574972553)) (node (lf 30698021) (lf 7472853348814888) (lf 30698021) (lf 30698021)) (node (lf 6128983214411523140) (lf 6204150870201358) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65400503)) (node (node (lf 5299825684776764422) (lf 22588444696) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25684694683) (lf 8740320487450702) (lf 25684694683) (lf 25684694683)) (node (lf 110800) (lf 8600949602963476) (lf 110800) (lf 110800)) (lf 17347436095))))) (node (node (node (node (node (lf 9733) (lf 6885977045520137278) (lf 9733) (lf 9733)) (node (lf 31052354215) (lf 25004373016) (lf 31052354215) (lf 31052354215)) (node (lf 17205419664554) (lf 28355620872) (lf 17205419664554) (lf 17205419664554)) (node (lf 58981) (lf 9023986704902164) (lf 58981) (lf 58981))) (node (node (lf 22722974343) (lf 198949) (lf 22722974343) (lf 22722974343)) (node (lf 8245948290520738) (lf 34135407656) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 98881) (lf 8172550771186696) (lf 98881) (lf 98881)) (node (lf 27562537) (lf 16240641863722) (lf 27562537) (lf 27562537))) (node (node (lf 21258767) (lf 218455) (lf 21258767) (lf 21258767)) (node (lf 8386960926002318) (lf 33887942776) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31327621769) (lf 8601222870259720) (lf 31327621769) (lf 31327621769)) (node (lf 33872489) (lf 8177093504442430) (lf 33872489) (lf 33872489))) (node (node (lf 14863981684872) (lf 47793718) (lf 14863981684872) (lf 14863981684872)) (node (lf 32930876053) (lf 8953895522463784) (lf 32930876053) (lf 32930876053)) (node (lf 32940337813) (lf 6697144399978510) (lf 32940337813) (lf 32940337813)) (lf 64868023))) (node (node (node (lf 75403) (lf 33881721) (lf 75403) (lf 75403)) (node (lf 6587436553) (lf 12804947997720) (lf 6587436553) (lf 6587436553)) (node (lf 8740697647) (lf 14523476500522) (lf 8740697647) (lf 8740697647)) (node (lf 124651) (lf 7330603494040612) (lf 124651) (lf 124651))) (node (node (lf 19667467) (lf 208171) (lf 19667467) (lf 19667467)) (node (lf 8315629705185420) (lf 26889195566) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 34544647857) (lf 11425701448712) (lf 34544647857) (lf 34544647857)) (node (lf 28628523) (lf 14317294481456) (lf 28628523) (lf 28628523))) (node (node (lf 47000211) (lf 207213) (lf 47000211) (lf 47000211)) (node (lf 13217941772456) (lf 6415534129699870) (lf 13217941772456) (lf 13217941772456)) (node (lf 62235333) (lf 7329638200133644) (lf 62235333) (lf 62235333)) (node (lf 65923827) (lf 8601232533936208) (lf 65923827) (lf 65923827))) (node (node (lf 25543128214) (lf 65111672) (lf 25543128214) (lf 25543128214)) (node (lf 24608853655) (lf 17488078240888) (lf 24608853655) (lf 24608853655)) (node (lf 108231) (lf 9020275047824398) (lf 108231) (lf 108231)) (lf 34559355625))) (node (node (node (lf 18106885) (lf 67498689) (lf 18106885) (lf 18106885)) (node (lf 23800925861) (lf 7050088977301528) (lf 23800925861) (lf 23800925861)) (node (lf 17062194735) (lf 16795918460976) (lf 17062194735) (lf 17062194735)) (node (lf 30722597) (lf 9020690317477924) (lf 30722597) (lf 30722597))) (node (node (lf 45423243) (lf 199997) (lf 45423243) (lf 45423243)) (node (lf 14914706987) (lf 25817546806) (lf 14914706987) (lf 14914706987)) (node (lf 60140229) (lf 8174887233413128) (lf 60140229) (lf 60140229)) (node (lf 66444005) (lf 8389847126954032) (lf 66444005) (lf 66444005))) (node (node (lf 28628560517) (lf 213369) (lf 28628560517) (lf 28628560517)) (node (lf 25146254995) (lf 7472852006637598) (lf 25146254995) (lf 25146254995)) (node (lf 32132931271) (lf 7331424906542092) (lf 32132931271) (lf 32132931271)) (lf 33484564181)) (node (node (lf 84517) (lf 14594749278262) (lf 84517) (lf 84517)) (node (lf 7664849433) (lf 7261747920015406) (lf 7664849433) (lf 7664849433)) (node (lf 65385173) (lf 7329639273875476) (lf 65385173) (lf 65385173)) (lf 66976507))) (node (node (node (lf 39654023) (lf 203021) (lf 39654023) (lf 39654023)) (node (lf 87595) (lf 27690310686) (lf 87595) (lf 87595)) (node (lf 25684700847) (lf 5990982246471688) (lf 25684700847) (lf 25684700847)) (node (lf 29150759) (lf 14315952304166) (lf 29150759) (lf 29150759))) (node (node (lf 27829026447) (lf 214345) (lf 27829026447) (lf 27829026447)) (node (lf 25682075279) (lf 28504533056) (lf 25682075279) (lf 25682075279)) (node (lf 5912387943877872708) (lf 7331424369671176) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32138698415) (lf 8319478650687538) (lf 32138698415) (lf 32138698415))) (node (node (lf 41758355) (lf 221567) (lf 41758355) (lf 41758355)) (node (lf 13919781) (lf 6556272961281064) (lf 13919781) (lf 13919781)) (node (lf 54894281) (lf 6203738553337870) (lf 54894281) (lf 54894281)) (lf 8883537143507124)) (node (node (lf 6345029317903492) (lf 17344202864712) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 5624718383880622104) (lf 8954172279420982) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 108187) (lf 13076581085204) (lf 108187) (lf 108187)) (lf 32823901)))) (node (node (node (node (lf 9739) (lf 34560925375) (lf 9739) (lf 9739)) (node (lf 31052353159) (lf 28494047256) (lf 31052353159) (lf 31052353159)) (node (lf 8809174868251802) (lf 16383591111688) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 58987) (lf 7329778860313636) (lf 58987) (lf 58987))) (node (node (lf 27017941637) (lf 207141) (lf 27017941637) (lf 27017941637)) (node (lf 23801976485) (lf 48846906) (lf 23801976485) (lf 23801976485)) (node (lf 33849919) (lf 7328538151626760) (lf 33849919) (lf 33849919)) (node (lf 33481412265) (lf 8177090820087850) (lf 33481412265) (lf 33481412265))) (node (node (lf 25101) (lf 220075) (lf 25101) (lf 25101)) (node (lf 12869161) (lf 6415121812836382) (lf 12869161) (lf 12869161)) (node (lf 8177644761352328) (lf 9023985094289416) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33872433) (lf 9023442586228798) (lf 33872433) (lf 33872433))) (node (node (lf 41760403) (lf 51213370) (lf 41760403) (lf 41760403)) (node (lf 16791892478100) (lf 13217538539566) (lf 16791892478100) (lf 16791892478100)) (node (lf 16796599297172) (lf 8315625528123406) (lf 16796599297172) (lf 16796599297172)) (lf 17345866297))) (node (node (node (lf 99987) (lf 17346916929) (lf 99987) (lf 99987)) (node (lf 14103629321) (lf 17065555587096) (lf 14103629321) (lf 14103629321)) (node (lf 8740695583) (lf 14526160865322) (lf 8740695583) (lf 8740695583)) (node (lf 124579) (lf 13078728568868) (lf 124579) (lf 124579))) (node (node (lf 37558923) (lf 199987) (lf 37558923) (lf 37558923)) (node (lf 89647) (lf 33868544046) (lf 89647) (lf 89647)) (node (lf 67207856) (lf 8385306272746504) (lf 67207856) (lf 67207856)) (node (lf 62248619) (lf 16791205081136) (lf 62248619) (lf 62248619))) (node (node (lf 7400970914441363) (lf 213361) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25816291496) (lf 7471065300229150) (lf 25816291496) (lf 25816291496)) (node (lf 31730013380) (lf 12113433092108) (lf 31730013380) (lf 31730013380)) (node (lf 65922739) (lf 9023448223373416) (lf 65922739) (lf 65922739))) (node (node (lf 15897) (lf 66684542) (lf 15897) (lf 15897)) (node (lf 13081309170838) (lf 8738117169211438) (lf 13081309170838) (lf 13081309170838)) (node (lf 102039) (lf 8388193296097294) (lf 102039) (lf 102039)) (lf 9024343486091480))) (node (node (node (lf 51712645) (lf 199939) (lf 51712645) (lf 51712645)) (node (lf 31319216807) (lf 8740313239693336) (lf 31319216807) (lf 31319216807)) (node (lf 5733016363415923758) (lf 16246166313022) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 61196997) (lf 8599302482993188) (lf 61196997) (lf 61196997))) (node (node (lf 12328459) (lf 197951) (lf 12328459) (lf 12328459)) (node (lf 14910508559) (lf 33333768246) (lf 14910508559) (lf 14910508559)) (node (lf 20746823) (lf 9019312169836552) (lf 20746823) (lf 20746823)) (node (lf 17349179197612) (lf 8601228238968880) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 14588969297028) (lf 219513) (lf 14588969297028) (lf 14588969297028)) (node (lf 32664022707) (lf 8740314044999710) (lf 32664022707) (lf 32664022707)) (node (lf 32132404879) (lf 8387368393934860) (lf 32132404879) (lf 32132404879)) (lf 34022484709)) (node (node (lf 10280713976038404) (lf 13426116558906) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8739121689) (lf 8739492364062772) (lf 8739121689) (lf 8739121689)) (node (lf 111257) (lf 9018901463585812) (lf 111257) (lf 111257)) (lf 66975475))) (node (node (node (lf 43851399) (lf 211217) (lf 43851399) (lf 43851399)) (node (lf 10492233332311050) (lf 34132786206) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 34275686063) (lf 7327988395808776) (lf 34275686063) (lf 34275686063)) (node (lf 61197991) (lf 8386959566732326) (lf 61197991) (lf 61197991))) (node (node (lf 14179607584394) (lf 210255) (lf 14179607584394) (lf 14179607584394)) (node (lf 23533014671) (lf 27701320776) (lf 23533014671) (lf 23533014671)) (node (lf 5912387943877871624) (lf 7331836686534664) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16455422287022) (lf 15968447265848) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 48049799) (lf 13424765463576) (lf 48049799) (lf 48049799)) (node (lf 15717393957) (lf 7471616398224424) (lf 15717393957) (lf 15717393957)) (node (lf 43603) (lf 8385169639098382) (lf 43603) (lf 43603)) (lf 126583)) (node (node (lf 8034429470852228) (lf 17345008171086) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 16545331) (lf 8739493974675520) (lf 16545331) (lf 16545331)) (node (lf 33609585818) (lf 17612083851284) (lf 33609585818) (lf 33609585818)) (lf 34560404205)))) (node (node (node (node (lf 71301) (lf 17626477227198) (lf 71301) (lf 71301)) (node (lf 8104935117636742) (lf 5921852599843864) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 32801333) (lf 14522663851022) (lf 32801333) (lf 32801333)) (node (lf 120549) (lf 12116654317604) (lf 120549) (lf 120549))) (node (node (lf 13766479907972) (lf 202023) (lf 13766479907972) (lf 13766479907972)) (node (lf 31855040165) (lf 55662676) (lf 31855040165) (lf 31855040165)) (node (lf 17068593) (lf 11288262494216) (lf 17068593) (lf 17068593)) (node (lf 17073763371208) (lf 9023439901874218) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 41481) (lf 201065) (lf 41481) (lf 41481)) (node (lf 17064489) (lf 7259546749259806) (lf 17064489) (lf 17064489)) (node (lf 120523) (lf 6202226456402956) (lf 120523) (lf 120523)) (node (lf 27566641) (lf 8388200543854660) (lf 27566641) (lf 27566641))) (node (node (lf 49100427) (lf 52528712) (lf 49100427) (lf 49100427)) (node (lf 7664854567) (lf 13218612281398) (lf 7664854567) (lf 7664854567)) (node (lf 45591) (lf 14312731078670) (lf 45591) (lf 45591)) (lf 6777925770117435448))) (node (node (node (lf 5509637) (lf 67501821) (lf 5509637) (lf 5509637)) (node (lf 7661177353) (lf 7048852026711064) (lf 7661177353) (lf 7661177353)) (node (lf 17062723103) (lf 16383600024618) (lf 17062723103) (lf 17062723103)) (node (lf 28627557) (lf 16377276035108) (lf 28627557) (lf 28627557))) (node (node (lf 40705675) (lf 214327) (lf 40705675) (lf 40705675)) (node (lf 14911036971) (lf 25817022516) (lf 14911036971) (lf 14911036971)) (node (lf 104131) (lf 6696731277808648) (lf 104131) (lf 104131)) (node (lf 65918635) (lf 8317004481071152) (lf 65918635) (lf 65918635))) (node (node (lf 9714463336047620) (lf 219505) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 15450533427) (lf 8738252460682270) (lf 15450533427) (lf 15450533427)) (node (lf 31728437388) (lf 8174887770284044) (lf 31728437388) (lf 31728437388)) (node (lf 16808995381) (lf 9023586199198828) (lf 16808995381) (lf 16808995381))) (node (node (lf 18979) (lf 13424502794286) (lf 18979) (lf 18979)) (node (lf 16930540702870) (lf 6767929756511278) (lf 16930540702870) (lf 16930540702870)) (node (lf 23374409) (lf 8390117441460238) (lf 23374409) (lf 23374409)) (lf 17625670865112))) (node (node (node (lf 43330181) (lf 205711) (lf 43330181) (lf 43330181)) (node (lf 31317117577) (lf 22590017566) (lf 31317117577) (lf 31317117577)) (node (lf 25954186911) (lf 16248990390376) (lf 25954186911) (lf 25954186911)) (node (lf 62245541) (lf 9023164218658852) (lf 62245541) (lf 62245541))) (node (node (lf 10615537167) (lf 198981) (lf 10615537167) (lf 10615537167)) (node (lf 5444222897855679502) (lf 26892341306) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 54365831) (lf 13074970472456) (lf 54365831) (lf 54365831)) (node (lf 33349199) (lf 14317562916914) (lf 33349199) (lf 33349199))) (node (node (lf 14592728181380) (lf 213919) (lf 14592728181380) (lf 14592728181380)) (node (lf 8527424343074466) (lf 8953894180286494) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 16383207117966) (lf 8319473550413836) (lf 16383207117966) (lf 16383207117966)) (lf 33484556981)) (node (node (lf 23264053893) (lf 14182002492992) (lf 23264053893) (lf 23264053893)) (node (lf 16255314457) (lf 8953897133076532) (lf 16255314457) (lf 16255314457)) (node (lf 42571) (lf 8174888844025876) (lf 42571) (lf 42571)) (lf 65918651))) (node (node (node (lf 6977933276680327) (lf 198933) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23533541003) (lf 24471694376) (lf 23533541003) (lf 23533541003)) (node (lf 34275683999) (lf 9016838268655624) (lf 34275683999) (lf 34275683999)) (node (lf 64868007) (lf 8389845784776742) (lf 64868007) (lf 64868007))) (node (node (lf 7693) (lf 218447) (lf 7693) (lf 7693)) (node (lf 32123999887) (lf 34143796296) (lf 32123999887) (lf 32123999887)) (node (lf 28104298121) (lf 8388192490790920) (lf 28104298121) (lf 28104298121)) (node (lf 33873517) (lf 16245742149688) (lf 33873517) (lf 33873517))) (node (node (lf 14955029) (lf 42810398) (lf 14955029) (lf 14955029)) (node (lf 7664323093) (lf 7050091124785192) (lf 7664323093) (lf 7664323093)) (node (lf 108179) (lf 7329775907523598) (lf 108179) (lf 108179)) (lf 65400563)) (node (node (lf 5299825684777029154) (lf 17350645315704) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25684698795) (lf 8953898743689280) (lf 25684698795) (lf 25684698795)) (node (lf 48671) (lf 8388194101403668) (lf 48671) (lf 48671)) (lf 34022746348)))) (node (node (node (node (lf 71303) (lf 131713) (lf 71303) (lf 71303)) (node (lf 7661178405) (lf 6766964731039768) (lf 7661178405) (lf 7661178405)) (node (lf 42445337652) (lf 28362960932) (lf 42445337652) (lf 42445337652)) (node (lf 120551) (lf 8385997225615396) (lf 120551) (lf 120551))) (node (node (lf 71179) (lf 199979) (lf 71179) (lf 71179)) (node (lf 31856089741) (lf 24204830766) (lf 31856089741) (lf 31856089741)) (node (lf 33849905) (lf 8385168833792008) (lf 33849905) (lf 33849905)) (node (lf 17073762832552) (lf 8175030041076784) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 75283) (lf 199021) (lf 75283) (lf 75283)) (node (lf 23802501801) (lf 13767022252062) (lf 23802501801) (lf 23802501801)) (node (lf 54892173) (lf 8172551308057612) (lf 54892173) (lf 54892173)) (node (lf 124531) (lf 8389851421921360) (lf 124531) (lf 124531))) (node (node (lf 5155429569463331854) (lf 55674452) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5588619561984085014) (lf 17067439878202) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111315) (lf 17611278544910) (lf 111315) (lf 111315)) (lf 6777925769845846072))) (node (node (node (lf 9705989) (lf 67501761) (lf 9705989) (lf 9705989)) (node (lf 14107828777) (lf 7260508016634904) (lf 14107828777) (lf 14107828777)) (node (lf 8471207455) (lf 14527773057072) (lf 8471207455) (lf 8471207455)) (node (lf 30726757) (lf 8598065532402724) (lf 30726757) (lf 30726757))) (node (node (lf 53302923) (lf 201017) (lf 53302923) (lf 53302923)) (node (lf 8468059687) (lf 33333243956) (lf 8468059687) (lf 8468059687)) (node (lf 11406619796866052) (lf 8385581150655496) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 25030561158244) (lf 8388197859500080) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 24333593235) (lf 205173) (lf 24333593235) (lf 24333593235)) (node (lf 5516420955041973266) (lf 7050089782607902) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6020685853485732878) (lf 14312462643212) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 6705586425683814452)) (node (node (lf 84643) (lf 17065826906158) (lf 84643) (lf 84643)) (node (lf 16255315509) (lf 6768204634420270) (lf 16255315509) (lf 16255315509)) (node (lf 23368217) (lf 9023985899595790) (lf 23368217) (lf 23368217)) (lf 32831035))) (node (node (node (lf 10228231) (lf 220075) (lf 10228231) (lf 10228231)) (node (lf 8174891678910600) (lf 24469072926) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 34276212407) (lf 16386966215788) (lf 34276212407) (lf 34276212407)) (node (lf 8601235784829092) (lf 12116922753062) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27829018251) (lf 206149) (lf 27829018251) (lf 27829018251)) (node (lf 32124526251) (lf 33871689786) (lf 32124526251) (lf 32124526251)) (node (lf 14114132549) (lf 16236078460936) (lf 14114132549) (lf 14114132549)) (node (lf 34288293583) (lf 16791473516594) (lf 34288293583) (lf 34288293583))) (node (node (lf 40185491) (lf 213375) (lf 40185491) (lf 40185491)) (node (lf 92725) (lf 12804952192040) (lf 92725) (lf 92725)) (node (lf 21274185) (lf 8390117173024780) (lf 21274185) (lf 21274185)) (lf 34021419701)) (node (node (lf 24338844293) (lf 17480559688768) (lf 24338844293) (lf 24338844293)) (node (lf 16255308313) (lf 7261199237939254) (lf 16255308313) (lf 16255308313)) (node (lf 63003) (lf 6697282644239380) (lf 63003) (lf 63003)) (lf 32831085))) (node (node (node (lf 19149321) (lf 206101) (lf 19149321) (lf 19149321)) (node (lf 31586604683) (lf 27692932136) (lf 31586604683) (lf 31586604683)) (node (lf 8950050334534814) (lf 6202225919532040) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27577929) (lf 8385998030921770) (lf 27577929) (lf 27577929))) (node (node (lf 12852745) (lf 217429) (lf 12852745) (lf 12852745)) (node (lf 32128196239) (lf 34145369166) (lf 32128196239) (lf 32128196239)) (node (lf 31329718981) (lf 8389841758244872) (lf 31329718981) (lf 31329718981)) (node (lf 29151825) (lf 16798721298488) (lf 29151825) (lf 29151825))) (node (node (lf 29165431433) (lf 88227) (lf 29165431433) (lf 29165431433)) (node (lf 30698005) (lf 8739490753450024) (lf 30698005) (lf 30698005)) (node (lf 6128983214411523092) (lf 7330050785432590) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66973427)) (node (node (lf 24607806119) (lf 45166616) (lf 24607806119) (lf 24607806119)) (node (lf 33738815147) (lf 8883532683341908) (lf 33738815147) (lf 33738815147)) (node (lf 131288) (lf 9023162071175188) (lf 131288) (lf 131288)) (lf 6886012574028586078))))) (node (node (node (node (node (lf 5639) (lf 34560931567) (lf 5639) (lf 5639)) (node (lf 31048683143) (lf 25809682456) (lf 31048683143) (lf 31048683143)) (node (lf 17205419664538) (lf 18278543368) (lf 17205419664538) (lf 17205419664538)) (node (lf 54887) (lf 6203878945082404) (lf 54887) (lf 54887))) (node (node (lf 27017941639) (lf 199973) (lf 27017941639) (lf 27017941639)) (node (lf 8245123388097674) (lf 45701166) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17071673) (lf 8313288260590600) (lf 17071673) (lf 17071673)) (node (lf 16267907625) (lf 16378081341482) (lf 16267907625) (lf 16267907625))) (node (node (lf 6665) (lf 212315) (lf 6665) (lf 6665)) (node (lf 8386960790473870) (lf 34156379256) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 8177645701663940) (lf 9023435338471432) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28627537) (lf 8317830993846334) (lf 28627537) (lf 28627537))) (node (node (lf 29031214216) (lf 47744566) (lf 29031214216) (lf 29031214216)) (node (lf 24340154516) (lf 12392904812590) (lf 24340154516) (lf 24340154516)) (node (lf 32939281045) (lf 6908250634084366) (lf 32939281045) (lf 32939281045)) (lf 8953906156129462))) (node (node (node (lf 83595) (lf 17347441217) (lf 83595) (lf 83595)) (node (lf 14105727527) (lf 13217264861208) (lf 14105727527) (lf 14105727527)) (node (lf 8740697631) (lf 14523744937002) (lf 8740697631) (lf 8740697631)) (node (lf 120515) (lf 8315765919867940) (lf 120515) (lf 120515))) (node (node (lf 11279883) (lf 216367) (lf 11279883) (lf 11279883)) (node (lf 16241464267916) (lf 27694505006) (lf 16241464267916) (lf 16241464267916)) (node (lf 50691248) (lf 6696456399899656) (lf 50691248) (lf 50691248)) (node (lf 29152811) (lf 15966568214576) (lf 29152811) (lf 29152811))) (node (node (lf 40709779) (lf 209261) (lf 40709779) (lf 40709779)) (node (lf 23802239144) (lf 6556271619103774) (lf 23802239144) (lf 23802239144)) (node (lf 54889101) (lf 8174200575511564) (lf 54889101) (lf 54889101)) (node (lf 64349875) (lf 8601369972890704) (lf 64349875) (lf 64349875))) (node (node (lf 25543128206) (lf 66143868) (lf 25543128206) (lf 25543128206)) (node (lf 33199842983) (lf 6415948594047022) (lf 33199842983) (lf 33199842983)) (node (lf 126675) (lf 8176262428264462) (lf 126675) (lf 126675)) (lf 34559355609))) (node (node (node (lf 37032581) (lf 17695063011520) (lf 37032581) (lf 37032581)) (node (lf 22726658697) (lf 7472851201331224) (lf 22726658697) (lf 22726658697)) (node (lf 17062194719) (lf 28369779768) (lf 17062194719) (lf 17062194719)) (node (lf 26511909) (lf 8177090014781476) (lf 26511909) (lf 26511909))) (node (node (lf 45423237) (lf 203069) (lf 45423237) (lf 45423237)) (node (lf 14910510607) (lf 26891292726) (lf 14910510607) (lf 14910510607)) (node (lf 55937669) (lf 8315624722817032) (lf 55937669) (lf 55937669)) (node (lf 34019330733) (lf 8600953361059888) (lf 34019330733) (lf 34019330733))) (node (node (lf 28635902613) (lf 214393) (lf 28635902613) (lf 28635902613)) (node (lf 32664021683) (lf 8739489411272734) (lf 32664021683) (lf 32664021683)) (node (lf 28105870991) (lf 8175849842965516) (lf 28105870991) (lf 28105870991)) (lf 33484564149)) (node (node (lf 13569905189) (lf 17343528368182) (lf 13569905189) (lf 13569905189)) (node (lf 16255315497) (lf 8739903875619886) (lf 16255315497) (lf 16255315497)) (node (lf 56994457) (lf 8174064210298900) (lf 56994457) (lf 56994457)) (lf 66451187))) (node (node (node (lf 43848327) (lf 206093) (lf 43848327) (lf 43848327)) (node (lf 14376785419) (lf 28495620126) (lf 14376785419) (lf 14376785419)) (node (lf 25684700831) (lf 6202088480577544) (lf 25684700831) (lf 25684700831)) (node (lf 62771943) (lf 15965226037286) (lf 62771943) (lf 62771943))) (node (node (lf 11978432910470) (lf 216393) (lf 11978432910470) (lf 11978432910470)) (node (lf 32128197295) (lf 33336389696) (lf 32128197295) (lf 32128197295)) (node (lf 5911824443228325896) (lf 8175849306094600) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 34288279215) (lf 8389847395389490) (lf 34288279215) (lf 34288279215))) (node (node (lf 48049811) (lf 42807320) (lf 48049811) (lf 48049811)) (node (lf 13919765) (lf 7048854174194728) (lf 13919765) (lf 13919765)) (node (lf 107215) (lf 6696319766251534) (lf 107215) (lf 107215)) (lf 8742593090398388)) (node (node (lf 8034429471640226) (lf 17481641819208) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 5624718865320136728) (lf 7261199774810170) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 128715) (lf 14313536385044) (lf 128715) (lf 128715)) (lf 6849983639570143324)))) (node (node (node (node (lf 34315) (lf 34291441343) (lf 34315) (lf 34315)) (node (lf 6415535501558918) (lf 33325903896) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17069621) (lf 17620541702152) (lf 17069621) (lf 17069621)) (node (lf 58947) (lf 8174203796737060) (lf 58947) (lf 58947))) (node (node (lf 27022144137) (lf 208165) (lf 27022144137) (lf 27022144137)) (node (lf 23801976461) (lf 50419776) (lf 23801976461) (lf 23801976461)) (node (lf 8740696625) (lf 9017388024473608) (lf 8740696625) (lf 8740696625)) (node (lf 31333388969) (lf 8317828309491754) (lf 31333388969) (lf 31333388969))) (node (node (lf 41485) (lf 197987) (lf 41485) (lf 41485)) (node (lf 17064495) (lf 6555859302240286) (lf 17064495) (lf 17064495)) (node (lf 8177645701663880) (lf 5780013988191244) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28615217) (lf 9023580025183294) (lf 28615217) (lf 28615217))) (node (node (lf 41760395) (lf 50415168) (lf 41760395) (lf 41760395)) (node (lf 32796657812) (lf 12806026982452) (lf 32796657812) (lf 32796657812)) (node (lf 16796195850388) (lf 8385994272825358) (lf 16796195850388) (lf 16796195850388)) (lf 16271069753))) (node (node (node (lf 6836920372497540) (lf 33880641) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7663276581) (lf 17477872450584) (lf 7663276581) (lf 7663276581)) (node (lf 17062723127) (lf 14527771484202) (lf 17062723127) (lf 17062723127)) (node (lf 100003) (lf 14315683868708) (lf 100003) (lf 100003))) (node (node (lf 40704651) (lf 202035) (lf 40704651) (lf 40704651)) (node (lf 6589011495) (lf 34136980526) (lf 6589011495) (lf 6589011495)) (node (lf 35395) (lf 9018624975064072) (lf 35395) (lf 35395)) (node (lf 65920747) (lf 17615841947696) (lf 65920747) (lf 65920747))) (node (node (lf 76309) (lf 215409) (lf 76309) (lf 76309)) (node (lf 91699) (lf 8737702704864286) (lf 91699) (lf 91699)) (node (lf 27970341004) (lf 6697144131543052) (lf 27970341004) (lf 27970341004)) (node (lf 8813030826419378) (lf 8601373194116200) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 17055257) (lf 14594742986782) (lf 17055257) (lf 17055257)) (node (lf 16930540709030) (lf 8878854658615342) (lf 16930540709030) (lf 16930540709030)) (node (lf 126615) (lf 8319473818849294) (lf 126615) (lf 126615)) (lf 17625670871272))) (node (node (node (lf 39131781) (lf 201607) (lf 39131781) (lf 39131781)) (node (lf 31317118601) (lf 8881050729097240) (lf 31317118601) (lf 31317118601)) (node (lf 5733016363414871070) (lf 16383605267518) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 61196965) (lf 9021514951204900) (lf 61196965) (lf 61196965))) (node (node (lf 12336655) (lf 201023) (lf 12336655) (lf 12336655)) (node (lf 14914706959) (lf 33870641206) (lf 14914706959) (lf 14914706959)) (node (lf 54366919) (lf 12250335175688) (lf 54366919) (lf 54366919)) (node (lf 122479) (lf 9023440707180592) (lf 122479) (lf 122479))) (node (node (lf 14592728181394) (lf 199555) (lf 14592728181394) (lf 14592728181394)) (node (lf 32662972051) (lf 8881051534403614) (lf 32662972051) (lf 32662972051)) (node (lf 32132402831) (lf 8177086793555980) (lf 32132402831) (lf 32132402831)) (lf 34022484693)) (node (node (lf 5263726380768838660) (lf 13769707917376) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16257413685) (lf 8950598598168628) (lf 16257413685) (lf 16257413685)) (node (lf 65385161) (lf 6274932737073172) (lf 65385161) (lf 65385161)) (lf 66975467))) (node (node (node (lf 52240007) (lf 213265) (lf 52240007) (lf 52240007)) (node (lf 10492234942923786) (lf 45174824) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 34275686047) (lf 8172413332232200) (lf 34275686047) (lf 34275686047)) (node (lf 64872167) (lf 8177090283216934) (lf 64872167) (lf 64872167))) (node (node (lf 14179607584390) (lf 213327) (lf 14179607584390) (lf 14179607584390)) (node (lf 32123999911) (lf 28506630216) (lf 32123999911) (lf 32123999911)) (node (lf 31325523653) (lf 8387367857063944) (lf 31325523653) (lf 31325523653)) (node (lf 17486886575278) (lf 16380765699128) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 6414433838244998) (lf 13426107645976) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 14969381) (lf 8878991292263464) (lf 14969381) (lf 14969381)) (node (lf 109267) (lf 9018488341415950) (lf 109267) (lf 109267)) (lf 33354359)) (node (node (lf 85543) (lf 17070935568468) (lf 85543) (lf 85543)) (node (lf 16545323) (lf 8739906291539008) (lf 16545323) (lf 16545323)) (node (lf 32815701) (lf 8386957150813204) (lf 32815701) (lf 32815701)) (lf 17626208790764)))) (node (node (node (node (lf 75397) (lf 17626477223102) (lf 75397) (lf 75397)) (node (lf 8104935922943110) (lf 7047752515075096) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 42429609012) (lf 16383592684558) (lf 42429609012) (lf 42429609012)) (node (lf 124645) (lf 6908253586874404) (lf 124645) (lf 124645))) (node (node (lf 7048439726935172) (lf 204071) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31855040141) (lf 65099896) (lf 31855040141) (lf 31855040141)) (node (lf 33337) (lf 6696318960945160) (lf 33337) (lf 33337)) (node (lf 17073763371176) (lf 9023577340828714) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 21258761) (lf 204137) (lf 21258761) (lf 21258761)) (node (lf 17064489) (lf 8737290388000798) (lf 17064489) (lf 17064489)) (node (lf 104075) (lf 9776970865676) (lf 104075) (lf 104075)) (node (lf 12956659814015024) (lf 9023443391535172) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 12803069781130) (lf 54085198) (lf 12803069781130) (lf 12803069781130)) (node (lf 8470687271) (lf 17066903007286) (lf 8470687271) (lf 8470687271)) (node (lf 60999) (lf 15962004811790) (lf 60999) (lf 60999)) (lf 6777925770117427256))) (node (node (node (lf 9703941) (lf 34560932545) (lf 9703941) (lf 9703941)) (node (lf 14107824677) (lf 7259958260816920) (lf 14107824677) (lf 14107824677)) (node (lf 8471211567) (lf 16795916888106) (lf 8471211567) (lf 8471211567)) (node (lf 30724709) (lf 16789594468388) (lf 30724709) (lf 30724709))) (node (node (lf 44899979) (lf 219447) (lf 44899979) (lf 44899979)) (node (lf 8468586023) (lf 26890768436) (lf 8468586023) (lf 8468586023)) (node (lf 100933) (lf 6907837511914504) (lf 100933) (lf 100933)) (node (lf 61707947) (lf 8387373225773104) (lf 61707947) (lf 61707947))) (node (node (lf 4974933052512019460) (lf 199029) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5514450355327091730) (lf 8949358694788126) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31730010252) (lf 8385994004389900) (lf 31730010252) (lf 31730010252)) (lf 16271059509)) (node (node (lf 20003) (lf 13217536180270) (lf 20003) (lf 20003)) (node (lf 8739122741) (lf 7260510969424942) (lf 8739122741) (lf 8739122741)) (node (lf 31765077) (lf 9023436143777806) (lf 31765077) (lf 31765077)) (lf 17625670340824))) (node (node (node (lf 51718789) (lf 206083) (lf 51718789) (lf 51718789)) (node (lf 31319216777) (lf 45169694) (lf 31319216777) (lf 31319216777)) (node (lf 34276212411) (lf 16386429344872) (lf 34276212411) (lf 34276212411)) (node (lf 64342725) (lf 8390120394250276) (lf 64342725) (lf 64342725))) (node (node (lf 4866635143709463558) (lf 200005) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 23802500775) (lf 27697650746) (lf 23802500775) (lf 23802500775)) (node (lf 60657287) (lf 13487288905736) (lf 60657287) (lf 60657287)) (node (lf 33349167) (lf 15966836650034) (lf 33349167) (lf 33349167))) (node (node (lf 77335) (lf 219517) (lf 77335) (lf 77335)) (node (lf 8527149196461202) (lf 8954169058195486) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 16383207115918) (lf 8389842295115788) (lf 16383207115918) (lf 16383207115918)) (lf 33484548789)) (node (node (lf 30781297317) (lf 14594751899712) (lf 30781297317) (lf 30781297317)) (node (lf 8739115545) (lf 6768205708162102) (lf 8739115545) (lf 8739115545)) (node (lf 63059) (lf 8315626333429780) (lf 63059) (lf 63059)) (lf 8954181570909370))) (node (node (node (lf 70153) (lf 199957) (lf 70153) (lf 70153)) (node (lf 31587130027) (lf 25008567336) (lf 31587130027) (lf 31587130027)) (node (lf 34275679903) (lf 5780013451320328) (lf 34275679903) (lf 34275679903)) (node (lf 60657319) (lf 9023439365003302) (lf 60657319) (lf 60657319))) (node (node (lf 12852749) (lf 221519) (lf 12852749) (lf 12852749)) (node (lf 25681546895) (lf 28508203086) (lf 25681546895) (lf 25681546895)) (node (lf 31325523593) (lf 8599298724896776) (lf 31325523593) (lf 31325523593)) (node (lf 29153873) (lf 16383181627448) (lf 29153873) (lf 29153873))) (node (node (lf 7656974857) (lf 51199006) (lf 7656974857) (lf 7656974857)) (node (lf 15718443557) (lf 8738940997632040) (lf 15718443557) (lf 15718443557)) (node (lf 109141) (lf 8174200843947022) (lf 109141) (lf 109141)) (lf 66974455)) (node (node (lf 5299825134215644166) (lf 17488621141116) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25684698779) (lf 8880644854684744) (lf 25684698779) (lf 25684698779)) (node (lf 67482321) (lf 8319474624155668) (lf 67482321) (lf 67482321)) (lf 34426185964)))) (node (node (node (node (lf 75399) (lf 17347443321) (lf 75399) (lf 75399)) (node (lf 5513169417) (lf 7470652178059288) (lf 5513169417) (lf 5513169417)) (node (lf 42445340724) (lf 16383598451748) (lf 42445340724) (lf 42445340724)) (node (lf 124647) (lf 9019315927932964) (lf 124647) (lf 124647))) (node (node (lf 3938827) (lf 203051) (lf 3938827) (lf 3938827)) (node (lf 31855037069) (lf 24473267246) (lf 31855037069) (lf 31855037069)) (node (lf 66113) (lf 9018487536109576) (lf 66113) (lf 66113)) (node (lf 120427) (lf 8315767530480688) (lf 120427) (lf 120427))) (node (node (lf 13380115) (lf 200045) (lf 13380115) (lf 13380115)) (node (lf 25950510765) (lf 14179339115550) (lf 25950510765) (lf 25950510765)) (node (lf 62232261) (lf 8313288797461516) (lf 62232261) (lf 62232261)) (node (lf 30729779) (lf 8600957656027216) (lf 30729779) (lf 30729779))) (node (node (lf 25677346447) (lf 65073187) (lf 25677346447) (lf 25677346447)) (node (lf 25683650215) (lf 17068245184576) (lf 25683650215) (lf 25683650215)) (node (lf 111303) (lf 7331425174977550) (lf 111303) (lf 111303)) (lf 34559356661))) (node (node (node (lf 18094597) (lf 67500793) (lf 18094597) (lf 18094597)) (node (lf 14105727497) (lf 7471614250740760) (lf 14105727497) (lf 14105727497)) (node (lf 17062196783) (lf 15971284734000) (lf 17062196783) (lf 17062196783)) (node (lf 28625477) (lf 9020278000614436) (lf 28625477) (lf 28625477))) (node (node (lf 7118946179815563) (lf 205113) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6319525391) (lf 33870116916) (lf 6319525391) (lf 6319525391)) (node (lf 55939781) (lf 12112896221192) (lf 55939781) (lf 55939781)) (node (lf 66444011) (lf 8599304093605936) (lf 66444011) (lf 66444011))) (node (node (lf 28628560531) (lf 209269) (lf 28628560531) (lf 28628560531)) (node (lf 25146780339) (lf 7261196016713758) (lf 25146780339) (lf 25146780339)) (node (lf 6020685853485730830) (lf 15961736376332) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 6705727163172169780)) (node (node (lf 85667) (lf 17343526271022) (lf 85667) (lf 85667)) (node (lf 8739122729) (lf 7261198164197422) (lf 8739122729) (lf 8739122729)) (node (lf 31765017) (lf 6274108103346196) (lf 31765017) (lf 31765017)) (lf 33355379))) (node (node (node (lf 18616839) (lf 206089) (lf 18616839) (lf 18616839)) (node (lf 15965644998792) (lf 25005945886) (lf 15965644998792) (lf 15965644998792)) (node (lf 25954180767) (lf 5005819820644360) (lf 25954180767) (lf 25954180767)) (node (lf 118375) (lf 8174891259944998) (lf 118375) (lf 118375))) (node (node (lf 23529856647) (lf 209221) (lf 23529856647) (lf 23529856647)) (node (lf 25682075303) (lf 34140126266) (lf 25682075303) (lf 25682075303)) (node (lf 10890807817) (lf 16373517938696) (lf 10890807817) (lf 10890807817)) (node (lf 34288293551) (lf 17616110383154) (lf 34288293551) (lf 34288293551))) (node (node (lf 41759383) (lf 215423) (lf 41759383) (lf 41759383)) (node (lf 14969395) (lf 13217269055528) (lf 14969395) (lf 14969395)) (node (lf 21274185) (lf 9023435875342348) (lf 21274185) (lf 21274185)) (lf 32943483573)) (node (node (lf 30783396517) (lf 17480969944128) (lf 30783396517) (lf 30783396517)) (node (lf 5622748059043647512) (lf 8950049110786102) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 6237280849675981850) (lf 7330601346556948) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 33880693))) (node (node (node (lf 19157513) (lf 208149) (lf 19157513) (lf 19157513)) (node (lf 25144678027) (lf 28498241576) (lf 25144678027) (lf 25144678027)) (node (lf 8950050334530718) (lf 9776433994760) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 27576905) (lf 8597104265027626) (lf 27576905) (lf 27576905))) (node (node (lf 21241353) (lf 218453) (lf 21241353) (lf 21241353)) (node (lf 6697148857535630) (lf 33341632596) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 29178038921) (lf 8600947992350728) (lf 29178038921) (lf 29178038921)) (node (lf 29151793) (lf 17623358165048) (lf 29151793) (lf 29151793))) (node (node (lf 20574709896) (lf 100012) (lf 20574709896) (lf 20574709896)) (node (lf 24340417173) (lf 8950596987555880) (lf 24340417173) (lf 24340417173)) (node (lf 6128982939130169364) (lf 8174475721856014) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 64874167)) (node (node (lf 23532490375) (lf 23393754136) (lf 23532490375) (lf 23532490375)) (node (lf 25145726619) (lf 8953901428043860) (lf 25145726619) (lf 25145726619)) (node (lf 131280) (lf 8390118246766612) (lf 131280) (lf 131280)) (lf 6886012574028577854))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa87ca45e909e46b927225d90fa3a047cb1f299b143eca623ec90fa460cfc667950fb32a8d9a3548d5a65b50b32578c6e42c464b059991a29899b27d099da2578c860218af27d699e23c7864a448909642cd1aa25e464b66c8456331836e0fa8a221568012192426f79f826d192d91a66c864a24287c279f918209b90b243e4b1f059991a63699da2bc8c863988a620de8b1d7d6ca627d0837a32783d20288a6e2989f4267681666468af23279f7a668837a0f383d202898da00a8c863988b1f6048b1e65c81467d65f874a791352c7cd5a144867e2c795957dfcc8625799b267c8fbe3c68e8249e90aa46d89797dec36e059991a29899b208f8e3e1ca8676455909646a926e7de9f42676895e32180862bc8e7a25d8f123c789b634d99e17ded9b21ca836e38f8166646823e19d9156425917610c84a66788f1e1f2de7e1f2416729899b20de80aa05999e632a83d20f6843212284a61ae86fe1c2995267899a267b836e331872a31b8e3e7df8fb23668d5235699ea65c85821f883ea19c90cf44992a2456416702a8a6266c837a43398da05986ba1bf870a66899ee3f1837638f8c7a7df83d23098c2a32799e23c78e7649b909644891567de99527e186721f587e265c81621445f871c8872610885be6725f7b0dd84561ca9f797dfce3e0dd9f7e66c416743398da02a8a620de83da32d81657e0c2a60a582c62e3830d059cd760648166296524b37999e9433d24a29899b21ae86fe1c299a267b8fc60dd8e3e31e90ce7d09f7f10c848a1299952678872a3c78e7649b909644891567deca227ddc01219d50cf06090cd7d8c4267d4c03a143524b0608d7602a8a620de83da32d8a6d433cd7629b4a630de853614c851a67998da65c8d4a0519f5229899da32d9f620f5848a129864665499b267890ce646924a0a98c6a2bb8b0e67b8fc61b98f1e3a092767dcd0a64908d79492c37208e824a66887e21ca84de44f92821af915e19b50cf6788c6a66c98da01d86e20518d4a0dc818643190ce42590b244d924a1378d7a20895697d8c5366798532636851a65c81463529f626469f5e668870267b8c7a67b8fc664680767dbc1463529f6b35e81864929f6748590cd7d7c07605183727d75f631ae8d4a0dc86fe1c299b266899ee1f88c7a3f18e3e137913644f9096429918649b915e20c8e761e18671298c532636851a65c814614d99e6352837231f807e2989f5a6689f5f1f884de7d5df5644d5f5b01f895e1bf870264699ee2bc818625e90ca7c4d28246c4a6314c98da01f85366798c7e257851a65c9f520518d4a0dc837a29883d630b8cb267b8fc635e923a4909096429913646c84de25e87d61f88af26689f126464a6314c98da01f85361469972051837a10c863a12284a665499e23318a627d5d0964318185298d9e66368c7e25b895e0518d4a0dc912244d921e6e384da1378c2264185821f587e238e99ea66886b200f804a0758a9a2985f530518d4a0dc837a00b806202c83ba02a99da646895e31f818643190ca42590a644d91b2137897a1f587e22bc99a267b9f4f39386b17d1c5b214143c702a991a02898da018802e00a895e0de8c2a30b8c663278caa32c83c667899e667b8af225e91aa46c9096429912248790ca7d199727d2c1460615f47143855a16e85b616b99ea64199523508cc2030836e30883f638f87221ab99a17d0c37a02c8cb60f45f3f05198da04e85327cec0a20645f371ca99b17ccd2427cbd2824445f2b32080820e85f276469f231b899b17c7ce4e1ac802e0f65f1b66c9f171b999ed7c4c24a1ac5f0f38499e57c2d90667a816e359850d7c1c6a61aa802e30b83d97c0cb822fd5b8f0dc80c215f83ed440cc9a34a41df2cd91024a49201076c1da00e81dd65ace4e1c08ecd658d9f224c99b1650c6f61be9b8d157c55e650996215b9969157c55e6538562651455f15e855e6605eff13084b23278d297bec17a2f65ef73938c963b04f177bd99c63c599c17bdcf223c79a195a3c16e356851534ecd3a5898d065a35ef34a591cf49991cd7bbd952661855e65c596f65b858267a89ba677596f65c89ba65b4d3b3428d0258b4d3734e8c2634d5eeb2b78b822d85ee72b39ee32898aa57b7c5de7b55edb27e89de2d85ed73598dd97b4c7ea1ad8c4a1455ecf35a850d7b2deca38a8e1e77c5ecb7538e0e7545ec73588dd17b0c8167afcfaa3e98c617a7de9e0d59ebb0c7805d288ccc60fc4a172888b3e2854d633588d5e2f65eb72e8830d7acd2aa47c51eb0de837e12f50bb42e91e97a9c99e2899ea57abcf967aac4e62045ea72b48aa57a8cfa240b4de33e58fe9377cd66145480b3788c3a37743132e9830d0bfc3122d182fd201c80a2f588057a7c2ca0c683557a6cdba36f81d57a5c5f610b5e933258d2935fcd7e3628c617a3cd823638c617a2c3220d25e8719887357a0cb7e1e48f2d79fd91a0ba99b179ed9ea6798df2661415f05781662f65e770dc858a1f784d579cc24a1ab5e6f0da8399) (ReplayFast.packedGroup 6 0xa5493b059998624e8ec5005d23e65c81665118b1e44e909e449913642591aa1c89f2200599197cfd08e67c401767983ae10c816666186e667b8e123869e7a67899f233384923d299527a4996a0f983ea26d8aee2c380020058c027c7c976676596f467889a3848dfe3fc99e667a8d52375544765c944666154437c8991a1ae9441511deee158873e6725443092837a1a980aa7e0523f7c8991a09286ba0de923e49cdf4e7c6523f0eb87ea20087fe13c84f648f8e4e7c6523f1ae90f948bc6e666c50fb0de9e7209280aa604841a43ac96a2f6441b318805e1068c620178f0a426c2da1da509301284f21ac4e7b3938ec524ecfb23f6883624e99f12c7c3c613598da352853e6794a631248e1267847cb38699f10f1c14613441e335499e5059d9b2059991a1b881e109bd1264a89139078ca620de81e2122922e65c826e67285be2c783d2009841e1cf99a21f88a62078922e65c848a09b99ca16f837a2c783d2009842633999ea353841e1cf99a202898da051872243a8166646864a45790a644f84dd09bc1e243a848a0f187ca09b4b1f059991a32c99ee29881e21229f423278a1643e99b26788f1e3198c2648b997243a99da021895e0de842210980b60369906053909a1f799ca1cf99a208f8e3e0088e7a2c79091426c722059991a32c99ee29881e21229f423278a1643e99b26788f1e31990ea0f1826e672873e426522f122837a16b8c1e0f48c2630a9f6143ac48a0f18a620de83720dd997266885ae30783d23098c2a108867e1f14c1f009802a1098c3a14347cb1228a620de87d61f7997216b87c61418c2a00a83d11f1c5ae14243c72989f42676837a0f383c60f2426f059991a29881e21229f426768c1e67b8af232199b20de826e00a803a04e83d23098c9e32a842667899e615685ae3c7997235284e244d909649b8fc63a0426f0598a62078848a7d099da30799ee66c837a09b80a20f48c9e32a99e26798f1e1f287c5426d9a238f864a39e91562c7d29e49b47c76468af232199b22438fc63a09272427917a79f87c51f2ccaa6798c2630799ee078848a66c837a1c8842a10880da15685ae6419972053890e3f187ca20c426f29881e21229f4266c837a636826e1c8890e29b8caa0f48026107855a16b8a2265c426f0598a62078848a7d099da30799ee09b8b1e29b426f64699ee2bc8086668823e192915642590ea09b4c1f078848a059991a29899b20de8cb20f38702668823e1f68726243866e48b9155192c23e19b459315e859265c41e307899ca19299ee32c8a620de8c1e1f587da66887027c74c1f0de8a6265481e26728c1e65c859266c890e1cb836e42685ba16d99ea6418cca03083f6448922f425918620b509b0de99ca543859315685961649f09307ca6266c81e2672890e654872e19299ee32c836e059991a0de857a1f78a2263680a20f483da10c84a61c099e26688cc608f83ea433866d288c14620b87cb13483437e19185078c7ca48b864a67b87ca67981e265c8d4a32c99520db81666468a6266c837a0f68702668823e1ca87e219b915e429913e7cf84dd078c64a67b87ca32c99520db81666468a6266c837a16c922e0f483da10c84a61c099e2668823e1ca81e204e816e058990663680c201d8a22449909e426915a0088c1e19d41e364699a208f8cc60db981214385063138d6e35987d61fd99ea19b915a42791260fa8a2216680b6641805e0968b5a0d08aa2078522f02880b229b4fd779f82691f2ca62654864a67b87ca6588cb20de981248b997235685b2366850a1438fd61fd9ef948bc64a67b99520598a6266c922e79f82fe5108702668872a1f89446228944948bc64a67b995229899b25c8918a1c09906668857e1ca87e25c6972a23297311f2ccb20db8a6266c837a2528fda3668d3e3548d5a67a99723328582462990605380c2136913a42791266e383f610c872a0f38702668464b65481666468a6266c837a192872e67287ca67884a63279f420f499da0188af27df894a19651b77e190c51f2ca6266c872e672836e33184561f28fb23f18fbe67999f232a894a3668d3e3548d5a67a9972160918a641814e6e39126427913a136518b17286511f2d9b23c78c6e059991a1158cc61f28d1226d90fa3a0927a42a91b63988166646918a676895e0218979462c166604896202c8cb665b50fb2bb8af267690b325880b232d89911f2ca6266c8f1e31b8166646922648a9096427912243b918a48f92723a08e762bc8c1a67687ca35e99e51f2ca56636883e01d99b21158cc60db890a1e0826a00483ee1568651192d952059991a66c864a10c84a66788c6e3c78cc642c8aee2bc99da25880b232d899226d8d1248b90aa45f87c942cd95219284a66788cc666c8f1e31b84323988166646981242c99da25880b232d90fa34489b665bc9922e08b1943ec36e489922a425909e44890ee2888002004827142cc166646808625b895e19284a66788cc666c8f1e31b84320db90b24259122)) (q (ReplayFast.packedGroup 6 0x4e856e0599eee65499720dc83ce10c81ba05c99e61538d4a05684da641913e7de9b8d05cc1ba0f383a61f2813a012856e0599eee65499720dc84320de981214f98da7e983ea6e3872264186a61ab817205a9fe17e9c56e65c83720599986449909e44e8b1e13687de35399ca67a85fa7f241bb1f2813a15b81667bb995265c83726618c0e32f8cca13699ea44e909e66c919e24a9fa6679853e35498da07b990606e85fa37499ca3fc87de1cb88997e9c56e059998635d9fa6153575308698d91f2d9b20f387ca0e9856e0599eee654997200599867f499a21ca974e1f8892a5d4975622888057f4c3ce1f283a60eb813a012856e0599eee65499720dc84320de9fde7fa86a61ac872230f83ea449909e44e9fd21369fef35399e97fac3ce0e9813a012856e0599eee65499720dc84320de98121f5832a134913a42791260fa9b8e1c899061ab81727f8cfa62f65fdf0f387ca0e983ae15b81667bb995232f8cca7f499e97f6de7e1ef5fd3012856e65c801605999860de892a5d59fd25d486a61ac87de31299ca22e8dd57f4c052012832a7af88122289faf22b86ae7c2cc4a375536b1bf9f3666847cb059856e7bb950d15dc202661456f059998666c892a05999867eb856e7f6995115bc56e67287ca66c81660de85761ca99a21fa9fd214185121798a633569e7915dc1666619fae0db856e67299b20f38432059857617985e26419fbe4489096461936a79e457715b99ca1f28166661837a141850e35999ea15d971a228971115bc7ca66c83ce10c8166661837a29890964489fde654836e15b872e7ee83ea0f98cca0309f097f7dfd27f6c3ce12499e21f28166661837a3848dfe67999ea35685de1434a632989fd305999867ebc16205b9fdd298d186059936a7eb83ce29883b21f28166661837a1439e7a17a81927f75f6307b98d94dac3ce29883b61f2837a35685127d88d99298c7ca66c83ce10c8166661837a298936a1248c9e65483da0289fce17a85e2672891e7ee912279e909635691863669fda7d8cfb200587d620c536b29883ce059998667884c21779fb5298c7ca059837a298850e3569fad298df621f2c166661852663687ca05b9fc91f2c166661852a67983ce1f28a6265447cb7f48166661852a67983ce0de83de1309fe23598dde4da856e67287ca49cccce49c536b66c83ce0eb852a0e99fd205983de1309fe23598cce661892a005837a4da97563189fea668872a5d388a23bf875d7fac7ea1a699ca1cb974d7f9c36e1ca86717f8c16679e5fd3059852a7f485ea79e5fdf7f298d97efc55a7ee80c26729fbe0fb5f6300a81627d85fdb00a85117f5ce4e67b5fd31499fcf63681666619fcb07b99057f1d2824635fc30db855a0fa83ee1cc80c267285e26415fbf33285e667a5fbb156836e1cb83ea0f98cca03099ea17a99057edcdfe67a5fb33ec8d997ebcd6679e5fab4a092417e9c15a7e8c2026415f9f2bc8a566765f9b2578c862bc897928fca3e2f651574a79155244c9127e5c7de20b43cf0f399b17e2cbce2995f5b308923a4a7921d0f3c3ce7c9d8da059821a6615f230378b617c6c0e62d852734068dd548fccce34b50ab49492790f3c166661892a028923e14f83ce67b99e63f18c7a1499972352801635e924642a919220f523f05999860de923e0f443cf49c8cb205983ce14a9f897c1c0da10950f3107842200e8c3a1454c1f33699e10f3d27232c801605999860de9f420f383d21c2870200a8062028991a66c99a224a83767c1882e43c918615690963079156654872a1925f070de87d61448d5a29b50f30dd823e20b91864639096429915643c864a09a87261e299ca5ac96ba22996bd49cccb20058166661837a65c837249c9f060f383d21c080a266c99a2636892a1f88a217c1ccb20599f8a65c8cb20de9f061f587e266887027d3802e0f55f0714f98da49c99720dc80160599f06661527365c81666619eee159927203699057c1ca2224a99b149cd97205999860de855a7bb856a1098ce667a524f0de9f05005c0167d650fb42d924d005c0160929f25005d0fa00587d61ae837a49c5f174a7912143ec6ba0de83720dd99726689f1a66c9f160eb86e21b9991a67b824a7d38e4e13c84f61fa88021ff90f97c5d9b21ae837a7c8991a02a83da32c9f157c6c37265c86ba0de9f1a32a852a0f340171ae80160de9f9632a83d602a9f257e5c0167c65f930de80b232d83d57e3cc7a257807e25e8e7235e5f1b7c6816632c9f8b67999863848e1a79e99e267c9f833339f7f3d28d2d7ded0a644a5f630de83da32d8caa29b522330890b648840170059f5b66894431af99b12a7c9660378a9e33889b1005c6ba05999860de9f2264680aa00583da48fcc9e32a9f0e678493b35284d5005c01666c47cf3898dd640699f1005df2264686ba0de801679c8e4e7c54017510923e65c83ae7c8991a09280aa10c86ba05999861c8869a5118b1e44d909645d918600586e624a99ee24e8f121f382e2) (ReplayFast.packedGroup 6 0x65c99a21f88192078c56207899c9064c3ce06483b6059998605c99b224a8492678856e65c837200584d644d9096461883237f8e123ec99ea6798d5236641e305c856e65c8166661856a67a8ce615683ce12499e238481e21f343b30ca83260174193059998605c99b224a856e65c80160de972206499a21f8971e20188a222981ba5c3419305999860f3817266c892a12499e215b99720dc801606499ca15887de1359136425918620c8dfe38499ea6798caa3549fb1064c17215b99720058166661837a064873e06ec56a15999ea6418ce60369e9505cc56e0599eee65499720dc83ce10c801666c81ba05c99a21ca83ea449909e44e915a1f89fe630684d505cc1ba66c856e0599eee65499720dc83ce10c8172672872e0fa9126427913a0ec87de2c743b30f3843215b99720dc99520599eee06e99b205c99ca1cb83ea449909e44e91224259186661891e1308c9e00587de135893a20c8d3e7ec99e5064c7ca5c8417313383ce66c817200586920ec81925c843b3059856e7bb83ce133801605c87ca064c3b20649f25288c37244891360fb894300384d91f2d70e22c88a64934693059892a66144cf13381666619e7a14f9751133c3ce06e816613099b215b9eee65499720dc843233384ce1c883ea449909e44e8b1e1f58692641814e1368d4a679853e7f346931c883ce0e9856e0599eee00599860de85fa28889425d5803e22e9f0a1ac44cf0f38166130856e7bb99720dc8c162c787ca13386911f2c3ce0e9856e0599eee65c837230584c233399b266184da35299e614f98da24a817215b81667bb8016661837a07b87ca6414c170f381661308cce0e981ba66c817215b9eee654997210c8016661837a44e909e4499b8e641892a1f241bb05999b2661892a06e46930f383a615b99720dc80160de8b1e13687d6051814e1aa98da6418c4a393853e17e99ee67992723f18fee5d741bb66c995206e872e672872a66887220f386920e98cca67a8cbe05c856e0599eee00599860de9fa21f2c5fa5d587ca00f81ce23188aa3758c4a1aa47cb7eb86a506ec3ce1a483a66548cca67a8c1205984c266c856e7bb99720dc843200599860de81ba003801a051814e0f998da641912614f909e679913a4568b1e19d87d61f799a238699ca67c85fa288927200f8c4a1ac41bb0f386920e983aa6548cca67a8cbe3058c0e30099b205c856e0599eee65c837210c8016661837a06e84da668913644e9096427917646a91260f9800202d80c26418a22672891e1f287c21ef991a3c482e209282a27bf805e2bb89b62589f1d288c17215b81667bb801666185fa5d389425d588b607347cb097856e0599eee65c83720f3843230384da44d909645d99b200599862479fd91a4d95233299ea32f8c163038c020f381661308c9e66c856e7bb99720dc843200599861a4806202880b202a83b26369fce676991a5c3814617e81ba13699ca6689136247872e425917646a87c23c49efe26d89762bb8af265a99ed1a4c6920f381666548cca67a8c0e66c856e7bb99720dc8432005998624a87ca13584da1f7800e05399ca0f9990617e91225c6971242588b645d9636244c35a1ef47cb059998666c892a1a4837a0f384c232783da654856e7bb99720dc8432005913644e9096427917644987be0f9800e06e99a21bf9e7d1a4c37a0f381661308c9e0f6995233299ea32f99b2604872a66887ca01686920958d6231847cb15b81667bb99b20f384c23278c023038c126548cca67a837a0f6936a646872a668870267b87ca1f5998624a872e672872265c83721ad8c4a244909644d84da053990617e92722569719244c16666c837a0f384c232783da654872a668870267b87224619fd11f2c166661892a15b99720dc801628884d66369136425918649b88327e7918105cdf763049f3666881721f2802a05999520f399860de84c232783da1bf870264699ee7f29136425918648e926e7f79f763008cca67a891264181ee6369f9e6799fe33f18d797e7c0163549f9e7ec8e7d7f4c166661892a005837a20b883e1f58fc61ad99e63129fb1244c56e65c8016059998617e89126725f770f3856e10c9f766549fd265c5fdf0f39f7615b995265c84323039fd36e399060569f257f2df761f2813a15b81667bb995265c83720f3843213484da1f78c0e35399ca6e39fa767a85fa6415f777cd99a205c813a00a856e0599eee65c8372005837a4489126425909e49b913a1368c063068d3e35299e632a83da1bf870264699ee7ec9f267e78e7d7cdc13a15b81667bb99720dc9f36449909e44e87e21345f3704e81ba15b81667bb9f3506ec56e0599eee65499720dc83ce10c80163038c12136913a44f909e42999b2449915e7dd417315b81667bb995265c83720f38432005817266881ba44e913e42790a6449915e7e98c1266c9f771ca9f760f95fa715b81667bb817266881ba44e909e4499f3765499720dc83ce10c9f360fa41bb15b99720dc87e22c74173))) (q (q (ReplayFast.packedGroup 6 0xe5911649490f631283867f387d61ad9fd308e824a3f54a233328a213f5c01664c991a02099b21b78fd57f3c01664c836a66c8c821b7843a0e5910a4a7912244d922e67291124a0918e5d39fca67c99623f088317f2c94a195522f1cb922d7cfd9b200599327dd98da1b7853a6798c8234f8c3a39f99720da9f3e0e89f2a0e58062001991a10c824a7ed99ca24387de13791364a7918620c8fc667b87060a55fb70e185be1cf84217cfcd3e00599320da910a4a791367cf84de1f59f9d7cfd1124a0918e44392a245e910a4a7913666c801664c86de14e99e630e838604e814e64180da170842610b843219187221cf99ca2438f6e1f788321f099ea3ec8fc23c49e9a7cf5f9f34f801664c836a13784da1f7855a7e399c97ddcd3e39f997266c801664c836a01e81467dd99e635499ea1b7856e442929e44d84de1368f6e1f5855a16099ca6549f8f1cf90a515bd9b200599320da83a20e48c7610e99e215b99517ddce7e005818235d855139fd9b20e1801664c836a148851e67998da1b78c8201e83a24429112445929e4a09252448924243d9f767eb8e7e6469f8e7df86b61aa804a08e871e1458dde09c8c2a34f99ea2bb8d7a3ec8fc23798ec267c8f4a6785f8f00599320da8c8201e99b21b783a2444928243283863129f8e1455f7f14798da00599320da85226798c8201e99b21b783a244492824329f7e7e3c13a0615f7f1c8851e63699b200599320da85226798c8201e86de0e8910a4a791227eb911649490f644392a245e83861458dde30a8c3a34f99ea7e38fc63f099ee67c9f9e672890e7ed843211b9f7e6785fb77f699b17e7c722646801664c807a66c836a1cf995210e8cca0fc80123f55f8f00599320da8c8201e99b21b783a27dcdf724444e7f66c801664c836a14899e6320851e636807a1b783a27dd91124a092420e19f8e1c199ee3f19f9e39f527b0e1873e1ad9ed230f803a10b4e7f3f1824a00599320da8c8201e99b21b783a2445925249e91124a092420a68aee39f9fb33068d79165c36a10e85960fa5faf005993216b85b265499ca10e9fb97e7c01664c8c8200a8d7a34f8d4214585ba67a5f8f0928522679851e6369f7600599320da8c8201e99b21b783a2445925249e83861ac9f4e30b8c3e3128e3a67b8fc639f8e762bb8f123c782a2678802a145863a34b5f7700599320da8c8201e99b21b783a2444928246387d61fa99ca243882d7cdd12244d922d7c9c01664c836a3db84d267a814e17499057c7cc0e0fd497b25789797c3c3362255f0b7e1910979dd21646e596f32299ed5d4df16442574f00599320da855a1739fee135571f2918bd95c3c4426545443092936b027829549fca422f6524f03083f548bc57a1f784d61348c0e00383f546acd4a35e51833348c6142dcdda0cc8a7206b50a70e18c3a312842e427c03e1ad509767a99ca3dbcd4e79d45670e1855a159869300e804a10b8c3e1ad456715683863db842e00f80da1ad990631285661a44f6f1568c3a339851667a856a65c4f5f0059932018808a02099da6468b0e09282a5305c01664c808a01e99da29598d9284c36a32286f60e547cb44d912213584d2303800e0fb46931459971064c1460059932672836a06487de134419344f90a64578192654913a4279126442801664c807a672801664c836a1a49e6e30083ea1cb99b11a4c01664c84cf10e99b1064d1aa442801664c807a672837e06499e233684ce668856e1ae869279b8c166768f5e67987ca67684323938a113d4d98611799b1284cc922578d2e34c8f5226d8a1225d89662bb9e8e3b44f5f257801664c910a01e9e6e10c923a46a8d4a7e3897267b89b63258d31305c6ba005993248b99ee66c86ea646824a2c7c0ae2c382a51f2d9ee1bb99b11a4c6ba00599323198c823228c8e67999ee6768e4e2589e8e3b48b0e66c86ea646456f336837e00599320da98120e883923198c8a323843267b99da34b8d323d09eda1d280e210a44cf442801664c807a0da87e651083a230283cf19c83b71c999b1078c6c266c4193442801664c807a31d9e6e11b99b105cc0e610a41673939e71005c37a05999860f3856e65c837205c849266c99e200581e224a819267287de2c7913a4278dfe38499ea6798ce614f98da07b990603685f67a5872265b419305999860f3817200584926788192636853e7c3419305999860f381720058492678856e060854e37f99ea33985f235487cd005c56e65c819235299e632a8d3e3068c060f3817212499e266c8016059998624a83b667287de3898d9a67c8fb23f6883267b91963c78e7642d927d0edc17215b99720648d4e67a8ce634f83ce12499e2059998617c87cd078c56e65c8166078998506ecf5e2d08f6d064c3ce05c8492678816666183b613399ca1cf81ba06487d67ed81721cf83ce12499e205999860de85f2339842e00f86b631287cd06ec17215b997205999860de81b9133c56e65c816666185621f781910edc166661856e) (ReplayFast.packedGroup 6 0x24c8fc220f419366c801664c86de06b82e26048192654843a7f79fea7cf9906442910e172929e4a8917a15b864612f8e7e67a8cce29c99621ef87227f9909634f8dd6376901e2a68bd9425c192005856e12f995266c993210e86de7cf910a4a78e7e67a8a7267c81ae0b8910e4a8917a65887d23c699ee3258e4e1ef872233391124a0924244d84ca0e1836a42598da154814635484de31887d601686b5425c01664c853a6798c823f08d7939fcd4e2884a7315b864666c801664c86de064995210e9f3e44392a245e9fde7fa990617281ae0b8981265b892e1ef87227f98d6115bd9b200599321b78192654843a7cf910e4a8917a7f79fea64185ca06b82e215b858267a8a727f299f129cc01664c86de24c87d23c48f1a3c899ee6788c9648f456f66c801664c86de10e9f3e44392a245e910a4a79fde7fa99061728a7228899ea7f299f2658856e1f4904a5b44a7300599320da99b210e86de7cf910a4a787ca1f5910e4a8917a4489fde7fa99061728d3e3038d4e0fa99ea1c8856e23d8dd6242894a33387d267c8f22678456f66c801664c86de7cf91124a0918e44392a245e901a67c99621f4905620f419366c801664c86de0e1836a29c8e7e11b99e2336909e7ed9906672814e161890e1f784d244f91364a0929e4449186064856e20c98da02280823ec853a676991a6798c9a3f08fc667c99ee3d28e4e1c18ec539fd9b200599321b781ae0b89f3e442910e4a792a244d917a39f90d616f85c642550d70e1801664c836a7f5842200f80da30f8ce61ad990667a87d60538d4e16384e129cd9b200599321b7836a10c863a7cf910a4a7913629c8ce67f490b767a99063c5cd4e163814e1364a7306b82e210c99b200599321b79f3e44392a245e8e7e442929e435913612699e218e86460e1836a10b803e02d80da0399906053975667290b616399ea3c587d61378d3e29c4f1766c801664c86de0e186b623d86a6393901a1c799f23c59ff142dc14e00599320da84d213687d634f8d4e23c90b667a575705388421619ffd39fd9b200599321b787221cf87be24399c9307dfd210b41af0e1975665481ae03685c23078e7e65c99b200599321b79f3e44492824639fd210b873e672890e7e55fd30369fd630799b200599321b79f3e445925243d910a4a7913630f8c421028ce667a8d4e7f4838600599320da86b61f584de04e801a051805e636809e3f55fd730799b200599321b79f3e442929e44d8386109841e339873e425509f1708cda1269f05307d9b20e1801664c843211b8c1e10941af5d599524278e7e65c838664181ae156858616399ca67a873e7b8cce610b80e629cdee237641af39f99720539756654909e66c838600599320da86de7f59ffe16f873e7cf910a4a7913643584da1348d4e1f599ea3398dda7ed842e29c864602d81ae0cc88f17cfc01664c836a7cf5fff00599320da99ca1f784d244f91364a0929e44481920e598da320853a6795fd766c801664c86de5d599524278e7e65c83860da843211b99e23369fb6672890e1f784d244f91364a0929e4449186064856e20c98da022853a67699e62588c9a3f19fd6318575739f997266c801664c843a7f797566419ffb1b79feb030857e0da9fea0fb8c0230383967c29fd97fac36a44891264a792a2442913a0e58c067f65fdf005993210e836a672872e1b79f364a7910a7cfc3960e48c8230599e55b0d6c65b0867e5b2575766c801664c843a0f7909e39f99727f797567fa99ea65b99f2172909e66c801664c836a65886de7cf99e23338dd67fe853a6798c823f0839644391124a8928245e918e20c87d67f35ffb005993266c86de7cf99e2172909e39f8386636855201e8c9215b910e4a8917a1f08f1a67b8e4e3188046014938623a81cd7fad9b2005993210e836a35385823328a220fa929e449910a4a8913a13680061b7856d65bc5ca65b57571729fde0f7909e0059fea5d599ea65bd27212f9fc95d5d9b2005993210e8e7e65c8d4e1608a224a7910a5d5892e519575766c801664c836a1dd878279f83965d5870665b5ff70358b617fad9f27f7872266c801664c843a0e189467fa87761e49e7e7fc87d67fd99ee393870679c5ff72848fbe4458832464d2524645ff3092838600599321ad8e3a39399ee3228a123ef911642a8e757fad9b2251940d7f9c7ee0cf88f17f7c94a2ff5fcf66c83861f087be3c69e7e67b9f7709287067d35f3f0da8c763c883961f0910e4a89179427d9b200599327dd98da14e99e67cf995210e909e1c89fcd7f6c14e15f84d97f3c01664c836a32099b21b7839644392a245e892e1ef9e7e092809e7c08299427ce7e65c8d3e7cf995266c801664c843a0da9f76636853a6798c821b78396442929e28899ea448913648b99ca44492824638c4a0e19fce191863a7a687d61ad88f223d804a095825242783457a6d9b224b801664c86de20b509f3128386237909e7a64a231608a217f3c01664c836a66c8c821b7843a)) (q (ReplayFast.packedGroup 6 0x462464f1bb99e606b864215b9f3e44392a245e910a4a781660e1924a19399ea3538a22654873e0368c1d193c15a190856e06b81660648016354864e194890a25299f27f3872251281ce2318dd6339944f33384bd512c38600f86b630b8e5a3938fe2366524b1bb99e606b864215b9f3e442929e44d81660e1801664c836a641814e7fa99521cf9f9e3c599ea339842e37680e62918aa51a4c3861a4518b00599320da855a17284da05399051bbcd4a005993232081ae190856e7cf91124a09242442929e44d8166064836a35e8fc267c894a462990605384de208951d190c1ae059819266c801664c87d61fa99721b79f3e44291124a7928244d92425d386426798c823528d7a3f099f22528651190c1661fb87f2604971d06bc16666c801664c843a11b995206b99e1059d9b200599321b78165164c55a16b9f2665c4167190816619f81925444167164890a19087d606486ee10c924a05947c77f19111059d51266c8386005816664c46ef164890a19087d606486ee1f1924b1ae8a9a7cf47c766c8386005993205996b51bbc7d666c83860059932604843a11b99526788cda108842a16b803e03980e265c87c644d929e46186ee1ab8c2e3958d3234b8f5f2e78b611bbc90a1f586ba20b4593672819266c8386005993260485921bb890e5ca96be1e2872e1e3846e51399525cf99e22e98cda108842a17180e603899ea2d88f463bb99f23fd97411f1d9b20e1801664c836a10e846e65499e2336909e1089906156814e13446ef19099ca06499b219f859e2439721167d9b200586de64c459319087d6672819266c838600599320da843216799721bb99521cb85921f2929e44287c619f86de00599320da83960e48c8a3d799ed1f1d9b224897291bbc432167997219087d666c838600599320da849a6788c761f1855a0fe85c667a8d4e135913e4a091120e586ba059c6ea1bb991a05999ed1f1c01664c99e231d859e65c8642672819266c87c619f89221b797211f1c7d667299b20e1801664c836a1f1842e33999ea353858a135971a5c4913e1db928244483951f1d9ca66c80da64185862439719167c642672819266c8386005993220086de2439f3e5c8910a19f929e5ca91221cb9fae654971a22297421f199ea40d859e33a9fd51f1cce63599f5210b4643672864215b84320e19f3e444928246399b2243801651284be06487c667996367e599711f1c56e10c9f3e444928246387c665c87de7a647c7005944a12f99e206483861f18d6649256bb064865158dcd5a1f1544b10c849a6548386064859266c872e15b801664c836a7cf910a4a791227cd83ea65c8cca7ee99ea3598509190c642672819266c838600599320da963610e846e5c5995267899724279906161814e24387de51284d21e2913a4a8919e7c35637672819258d99721f796b958dd9ca15b819266c838658d9fae448929e4429f3d58dd6b2141850a164803a30e8426654464315b99ca190963665c9fd25c5c19266c8386005993210e846e65499e2336975558dc38666c890e064801664c836a60487de5ae843a11b99526788cda4279906161814e134913a4a8919e58d87227c356375ae83865c9842a1e3803e03980e25ce86b62e98e562d846435cc838666c99ca24382e215b819210c86427cf910a443929e4a8912244d917a1ef96361c8872e65c99521f78f6e5c599ea1619fdf3399fd76419f7f036842d5ccd9b2672890e15b81925cc87de65c9f7e10c9fd37cf910a443929e4a8912245e96357dfd9b224381920e197321f7997200599325af9f7e10e850a6548c3a5d55f7f243801664c96be5cc843a1f7995216b99717ddcc9265bccda1268d2d5d5c5ae141803a10956370b8856e672819266c83867eb8506142803a00a804a014816e3128d661ad990667a87220b1859e1ef9e9e5c5884e58d456f66c801664c86ea1bb991a42599ed06bc3861cf8cda12685be108419366c801664c836a1b7819265c852214799e66368c8201e83a24449282490856e67a8d4206b9fe267b501f4449282463883906bce4e00599320da99b21b7819265c85226798c8214798da01e83a2445925243d81ae0b8838665b901e24399ca1fa975565bce4e00599320da99b21b7819265c85226798c8214798da01e83a2445925243d81ae0b883861f59757425991a7df826a08e86b5425c3867dd501f66c819265c801664c836a1b785226798c8214798da01e83a22a6d1124a0918e20b4a7332b8ec515bc19265c8d6666c801664c836a1b785226798c8214798da01e83a2442929e4489fae4449282463856e67c8a72672890e2a699ee3f1883d2a6c19265c8522679851e63699b200599320da86de320807a0e891124a0918e2a687d620b4a9b39399b2064997200599320da86de14899e6320851e636807a0e8910a4a791227eb8386145804a42486b61c19f7d29ccd660e187ea4068516375880a05b817a3388aa515bc01664c836a66c86de320807a0e891124a0918e) (ReplayFast.packedGroup 6 0x78c1e219c41af06b99e615a851267a456b05999ca156801e668801664c836a16e85c61749972654990615a8732030913e7de83f5144c1ae6798166672855a00799a2005993214492a2443913a15a997216b995266c801e668801664c86c210e9f3d15ac36a1f98939159c166672855a00799a21c99fae24999721f98899144c1ae679851237a99f1144d12605999ca005993214499e23258f4a66c859665b9951144d12606b99e666c8166672855a00799a200599320da86c27eb846e65c87e624e9f0a0e541af305801e668801664c86ca05999ca1f6855a0da83a2442929e4489136135859265c995216d87324939905064c3f600384e1059c16600599323d48166005993216f84ce654416700799a200599320da819265485d617c85ee65c99ea6418f1644f92824448165064c01e668801664c86ca064997200599327cf9fea44299064a785fa39f99e9064c01e66885e667a8cca7f091224a7910a00799a20059932059c1e27cf401f00599320da99b2059998611781ae442929e448801e654851215999ca06499721789fbe641419315999ca144801e654819215b81ae442929e66c801664c8166661845e39f9fea7e94567144855a007995206b910a4a7913644899b200599320599986117836a1cb9fba0fa83e665c8c0e2504513005801e65481ae442929e44d912266c99320da86ee65c851248b99c9144c01e65481ae442929e66c801664c8166661845e1bb997239f99ea12c9eee4d996b244883860da854635485120fb8cbe3318dd6678901a4088c923188d2e34c8e4e2e78f61144c51264199b200599320599986117801e12c86ee7bb96b206b85420569366445925243d838602d80123f5824a027805d144c01e654819215b81ae442929e44899b20059932059998611783860da85727fa80c265c83ee33299ea37781621d398d9007c19206b910a4a79136059838600599320da801e672873e14490a61a4856a145990665c8f167b899e9144c01e67281ae442929e44d801664c836a17585f217b90b665c401f06481ae442929e44d801664c816666183860da801e1c8856614498da07b990615a85f617699ea65c8d4e05184d915ac0da15a84c6107451314486ee65c81666618192007872215981ae442929e44d838600599320da87de43584d2131814e15a9905144c1ae442929e44d851265c857664185f63db99e915dc16615d451306481660e185de144401f05981920e1874a007997217685de641874e63685131449e791d3c16607b9985144cd5a058852e144401f1d2855a66c8166661891e064856e005993211781ae442910e446929e4a8921644d917a46e87c23c4801e17d9fa1007d98600599320da99ea79e8d4e37f84da678800600781463368c926368d2a26d8a566768c8e25c474b66c8166661891e064856e0059932117836a1bb997215881ae442910e4a792a244d917a1f08f121f3874a67a9e7a3538f1637f84da64199e205180da0758cda32498da34a899e2918aa11d2c7ce66c801664c8166661845e1bb9972158891e064856e06b910e4a8917a1f08f12446921646e910a4a7919a44d83860da981233987ca6798c823848d4a67884da001801e0539906036856a073874a1d383322278ff23758c2a34a89b67b6897267647cb339816666186ee65c856266c891e0059932117819215b81ae44392a245e87be442929e4668d521f247cf05999861bb997215899b2247801664c845e064856e06b910e4a8917a1ef910a4a7919a44d836a04e84da34f8d4e67a8ce61f2cdd63fc835a22746ef05999861bb99061f281627d847cb06481660e18dde29885151bbc192059838605b968e3779e79064d9b2005993205999861f58192672891e1b78a9a06b45971cb8cca165456b3369f7d06bd9b20059932059998611786de7cf41931f599b200599320599986117836a1fa87f21fb99721b79f3e442929e44d819267a856a35384d5064d9b20059932059998611786de65c9f3e442929e0da819215685f21f29951064d9b200599321b78166661997224a845e7cf91124a0918e20c8fb2442929e44d981206b8d4a6798192190d71e15041af059801664c99720e1836a13784d60539eee5119fdd064c1666618d3e35299e63668c2632487ce678416766c801664c86de005993219098da01e81ae059836a06487ea65c839205191124a0864f4328185064c1ae7cf910a443929e4a8912245e819265c86ee67c996219387227f3464f06b83867cf910a4a7912206499721bb99f2445925243d99b21938f1a67b8e4e42586b608e8fd5193c1ae7cf910a4a7910e4a8912206499721bb99f245e9ff2193419306b8166064838600599320da85b2141850a012816e3128d661ad927a64199ea1c8995216680c20f946ef05981ae7cf910a4a791361bb816625296b9251c1762f6464f66c9e7e25187d1190c1660e181921908a221939971288c1627d1464f06b864215b9f3e442929e44d816619386ef1739fee)))) (q (q (q (ReplayFast.packedGroup 6 0x23397195aec8ba5ae509f0df909d7ebc2ba0c05fab2e48bf97e9c9a22d85fa32898a657e7c322235834d7e5d2763cb5f7f3258ec27d8cc3e34b45933c085917d4cf8a0e35f472d7830527bc9ee2d85f3f23382d61d8596f2b48bf54abc63238c51b37ea91b1472d96e47251ff47f92ad7cdd03a2fe5f273278d317c7c2c60c25f0f2b58bf57c2ca267bbcace2965ee30a396b57a6cf923e38c617a1cbd63fa52b74a491c94accf364a192b62f992b23ff515f4a0915d79fcef63a88f6179ecf862f988763b98ffd67bd06a46959eb1e399e73b88f35466cb8e466438f23a838d676d25638c598726689d565cce364a3996f4a4925d2c6cb8a2c659630de8711656cf6a3358b6142bc02248590ad466ceba46659530ca8a2e2f6591b2b6825e2be57333cd8daa5cc929547fd21a47f51a72e68bf9439d1a6439590703781d5636d9fa64e844265651db4ad91d9604ccce374574f2f98ede5d3491b0e089195d5c88a5c9574f36b8e32401974324492552c6cade2c64b2b2ca8b261ce4b132b78b110facade0fa573f3438b7603f899a2af89d55ccce32498d266498572b23785112c6ce9e2c6515346991515c9c3e21ce57234b0914f499914d5c7d2a63cb42830a48282017571b0b597170c883555c4cd0227556bf2898bd947ccbd229a475f2f791f11d6c75a2d7875d47ccf763b78ada2db8e6647c515b4568f255aecf0658d56b70b196b32e3830558dd06e48b544b2b68e662be54472a481d94d9cb8e3f551f32be91f247f92aa486928a4ae92ae3c98ffa3798fcd4a9deb24a2527b3dd87f1459d2b64594dbf36f8ef949dc9124a14efb3be8f02318524f2e48bf1492d2c2479d266479522f3e2902947dcee21de9e85471d0862fe51bb2379e89467d06a2fe519b2b7828e2c6518b2dd8d023cd4a632f9889229851732b98bd945accda34c415f057805d458cf8e3f8515b2cb89d544ec8b644e80c60d4513b22d8a22133831a017513722a9e8944ac05e448c31e0d151134a49169441cef23ba8c61435cf963f850cf4a0927542dc8c640a8bd60d250a73e78f9a3184ff73e888de40d4fd72b78b192c4c97e2c44f532b78b1104dc24a1a9413304c802604d4f1b36f8dc63184eab3a38eaa3184e7f2e590722fe4c1f19f8805305c67e2034a9b2e98305298cdae4004a471dd8735288c8b60b58349250cba615d492740e85e5247d1a645c45ef17b91f1246cd5a14349134ad92b1227c67e1d8489b2f98ee62178ffd225c3227a2880e0b282d61ab47f32f98ee62238ffd1f2cb8a1f247e72678a1d1f3d2aa4a947cb4228bf91d3d08a179474b47c92aa47147332e985951bbd29247d469323382d67a245ef4aa92b9159cb9615945e72e58bf9165c2be0c14593333902515dc2c60c1456f3a18e9a318456b4869105159d07e2fe45130af9e89138cb8a3d844cf0c783490e6c08a0e643eb25f8b150f3ccee33a8b610edcd66375438f3c1902905cc37e33b8171064cc4a31482561ac416713b8c61002c59e064800a6618166672855a00799a2005993266c8726117891e7cf910a443929e4a8919a45e891222541e3455910906bcc9634b419300799a205987da672400b05999ca156801e668801664c836a06b99ee1b68c8a38f81921f9997216d85ae16e990665499ea030873233283f644891264a792a2442915a19d800a133839d064c01e66881ae67b8e3e00599321b68166672855a0da81e265c819265485c20ed990605384e244f928245783cd064c1e265c801e66881ae67b8e3e00599321b68166672855a0da873219c9162494912e450838e64185d267a8d4e33281910e3c14e0309f1e13841e300799a206b99ee38f801664c86da05999ca156836a16d85ae16e990665499ea1cc80c2332867243383f506bc166672855a00799a200599320da81e206b8c663008c82679838e16d85ae1488d5a641995236687320308fb23f683f667c91221f686ca246929e46188310e3c1e206b8166672855a00799a2005993265c87e6144990617099520fa873244f92820e343eb05999ca00799a21f9855a7c9438f3028c020da912a45783ea0e38671144c166672801e66899721f9851267a801664c81e206b8c766788c82679855a0da8196053860e1389f7644f913a3d292824a899b267c912a4678ff6159451307881ae3008166672855a00799a200599320da85ba17185d265c995264187e61cc80c205383f609b84e1078c166672855a00799a200599320da8c0e0ed99521cc81e267a85ba174997264187e603083f644992a244e9f25078c01e668816667287da156801664c836a0ed9952303801e66881666728732353997216d990603083f644992a24568c1a07843b716b85c67fb997106bc166672801e66881ae0ed8166672855a00799a200599320da851267a85ba17185d265c995264187e6030814e138913e4a0912a13383e5144cc1205999ca156801e668801664c836a332995216b85c265c99061f9814e138913e4a0915e) (ReplayFast.packedGroup 6 0x10b43eb2e183e987ac09e0298b15879c3fe17f5ebb87383520d382d27ae61e33be903185dc0a285d502f05681d536fd02a36f902d877cc2e1aa61db2f38a59875c3220d361d33128ecd47dde7a24791f5873c31a0b283491cdcee61cd61cb37089717f9c31a7f961c722a834d870c4e615361bf3658fe586ed0be48c61b71398805788d05678861b32f3902d86bc3261ab61ab39686ad803c2d280361a72db8b76523619f41ea19d85acee285a61a33b88ede568619f2fe8b422d190b5428d0a23cd4b372f8899a2cd619b072834d865df2e43257cb3b88ede5f261932d18bf90b7c2420b7618f30f8ecd862c0aa0f6ccb20f66187340926585ad04a85a4a0749d8f35279ca062798b61860ccd63348b6185fcaa617e8aa1855cc96855617b0e587c71f1883d85dccaa14f83d97e5cf767e58ffd5f1cede3b897c5246c52e246617319185554b2c4f6318491f24792c947dc87647d5e837a0a16f49d9e7985adf9679e42ab04782c67ad429f0aa802e0a76167336842d858cdae401615f1898dae38c615b05b805d855cc923fb5ecf05b9ecd854c162143614f32c8ec180ecf76399a039852c87e81861472d18b42228889d850c3fa12d4d273478d26318613f3548c6184ecfa2203613717d8dd984cc7ba3418f3984bc3a2370d1be4474dbb3708dba318612b0c781b60d16127272a1237bc8f25847c9b22d8611b2e6830583fcdb238b52a74a98f254a6d2b648089d60aba0fd428d0a24a661173259e92844cc3e3b1610f28b8a69842ce4a3b161070b08129840cfa240d60ff03b830d83ec99e2a860f70b1830d83cc10a0b0830183bd20a4ad9fc583ac5ea7b560e72f48a65838c0a6837ccae26460db2648ca629960d706c81be017520f036920d834cd0e67a60cf8228fe97d6df5a35e60cb3bb9025831ca7e07e8e31830cee680160bf3488c61456d2b6482915982ec70e7bd871d82dcb5e0c360b30af830d82bc9124768f7636a8ffa2cb8a7d82ac0ce12d5f5341a9f51829cb562ac60a323a8349827cbce3fa571f5c78af9826c9ae7ba51ff47f8fcd825cbe60ac8ee642892c63fe609329d924a3fe608f2e48bf5822cbce29a60871028f0a33c6083026812581fcf0623a903581ec0c604960774158f76817cede817606b237a06981cc12681bc03e0a5606b3e89029819de9a2f6591b3989919818cdae400605f36a8ff9816ca5a0298991815c91247060532389fd1813ca2a296604b3bf868639760472ed8ff913fc4fe2044b372cd91ce27560432e08bf180fcf763b78ff9200c8022f6603b1fc92767a06037024812580cc04a0a5602f0238a5d80acc967a4a02730f8ec11d2c9da1d28af5808cd7638b59e71e499e5456ce663409159807ca2a2f652830b69281806cb9641f8bf1805ca7e492900142ed0ba49a60132669711803c2ca017600b3b7a0073dd8ffd800c3460c888f57ffccf63d95ff32898aa13b5c99a29f4ecb3b58c2e3b25fef31d9e6d7f9c2ca0965fdf339842d7f6cd623765fd73e18ffd007c01e00587117f2d06a7f25fd30fe8769426c4064265fc77f18f257f3c0b232d83d97f2cf0648b5fc72cb89c97cacf8a4095ed31bf84921d95e9719f87595d5cdae22290055d3c3fa1d652ab28d8bd9298cf7629852a33bd8f654a7c0920268b154a4c0d22d8528f2628f514a0c2ce0175267412974d44ec2d644e52533b997551d7d04a1d752370d6940d487c3867b4439b323839943cc38243c521b0db9fd9485cc7e25e50931739fc9192c04e42443770dd86490f1c3720f1493b0dc8939484c36a7ca43e70db83e5483c37e7a546770dd867519cc37619c467b0dd867919bc37619b43ef0db83ed0fdc36e0fd44db0dc84d9134c37213444df0dc84dd135c3721354973257897125dc95e25d4aff2b68afd0e5c36a0e543a30da83a12becada2be4af72b68af53ffcbe63ff433b2fa8339400cbe64004ffb2f98ff9402cbe64024a7f2f88a7d29dcbe229d4a7b2f88a790e7c36a0e743930da8391428d21a42851d348691d1008d28200851af4a891ad43bd2a243b510f4a8910d438d26643851334999131480d292480520b4a4928d481d2aa48151a3468923546fd1a246f50bf48590bd45fd25245f50f749490f5308d29e4878c212efd2122ef52074838bbd2cdd2062cd52034808b35428d20a2cd402342880217f0ccc60fcc36e0fc4b132e18b117efc2be0d250072f990057a0cee27a041370e181357e6c0867e64f170dc8f157c1c37e7c1568f0e0968d65accb265a5f4f0e19f4d7b7cce67b75ecf0e09ecd377c38237743db0de83d90f5c37a0f549932588991397cae6397425b2ba82590f4c37a0f443cb0de83c910ac37e10a442f0df842d141c38214144270df8425108c37e108441f0df841d2c5cade2c549b325989b1145c382145450b0e08509143c38214359330059931668c01e66846b30e186b11adc3861ad46af0e186ad1a9c3861a946ab0e186a979cc38679c5fbb0b183117c3cb927c3571b)) (q (ReplayFast.packedGroup 5 0x47fcbde47f8af9651d946895a366718847664d63678959c358d8c3fa2328769411cb0e264489b411889982fcd1a82f635f3338d5e318628b05b8d668a2616f2dfa16e679635b23f83fa1d96357336848a32783d20098425246c16224663530e18382205634f35c8c61078c1e219e634b033812188fc0a288f634730a83d18d0cc9e8cfc0a20f4633b35384d58cdccda108633332784aa02583d18c5c49e8c5632f42f91198b6c4ee13aa3228b684298caca0a04a632722c894d8c8cc42105805d8c7c0ce03186058b4e2d25a1631b22097ad8c5ccda03384298c4cd4a136630f33984218c2c0da1076307068977d8c0c09204a62ff03384258bec0ce10762f7033a2f333684258bbc646253561b586963222196e1586c89222296198bac63e25362e73d28ec1166d75216662e33228e3e39d62df21a885e21496618b6c04631862d7223887659c62bf02ea2bd8b4c8725f462cf3398425161c58605384d98b2c0ba0fc62c703181d5166c0c2166a2bd8b0c0ce01756cb5b296d222096158afccca0fb62bb3618c618adc15a07462b305b8ddd5b7c72a5b762af03181d18aacce67c162a701e83918a8cd06186878e753629f2e98f698a6c46611c997d8a5c2f60b7629366299fa37c99f584dcd523398a9284d628f01e9e6d8a2c5ea1435bb78a29bb61bc9c418a2c6ce1b29b818a1cdb640062833b7904a3fe627f39386ad6efdbbe6f39c5e1b59da9712cc3e3a29e916efe27e6ef86ea712627f1b086c66e2600b40fa00989eca02326809a2646277091816a017614b3e1a14989ccb76340a0ed89bc50a1458162155626b77a9d4a3849de5899cd024ca62630f8888a7314f2f3b78f2d897c63e255625b8959c62707845264d6257895843a11a9955895d9b610f9ccd894c9b634a624f3298cae3fb622f34194f5651d946119844e11f9921651e22e11c8442651622f88b9925892c71e891c24a1ad6243009803e0a6623f32a83d188ecace2fc62378558d2d88ccd66142622f1169c0d58dd6362d091c588ac04a0a962273d482a5888c09e0a9520f339920d887cb822fe621b3348f0d7f5cede7f541b707081b6017621702a80b22c562133108c4e376620f30d803231682963b18fd52edcc2a3764a772ed8a75880c3522f48b5a2ac61ff2e0a1fe3939e728805ecf7b3880d882cb8287ecf5287e8fd5881de8e3f962033b18cae2c561ff3f58f52092a1fb02b829587dc40233c61f340f8f763cbcf2e49d8ff987bc3ce) (ReplayFast.packedGroup 4 0x4fa9359636d07a46953eb3748daa6dc4beb2fa93db258896a7bb53d725893d239993394f4cb823d453cf6369ca2120847271a4beb1d38be9456c9623158c322e38b163d4828e3b14beb8e28bea30c9cea3139f0e36689624698b9a40e907a4d68b162fd8ab62b393ce0bf934a00d804603b812a191894e210a00a4af932a4ce93d64564beb73a8c322588c564f6907a2fa8b823d48ec64f1c28e8e24beb0978c323109f0e34a8036313805a2fa829a2e68bf62b38dd24f393c64d6934a34093d14f3cc423138dd2014833201181d230c8d2a4f353df3eb8bd94f6c03601691a688782994f3d3ea4fb93da4f28d028e453c74f093ce1d793c54f5cb6a2dd93dd4f4c0520cc80460748bea8e493d61d793d147fce6647f63a30bd8b618e7c5161506387047a38578ede3675c8df278e639b3758ab18e5c4a20f4639336a81a26d8638f228895173ad086469a389728d9fa73a843e728638b0d692d18e1c9622598ba228647f71fd8bd98e0e26e151637f3e58fe58dbcf068db637b3e58bd98d0c4a68d063772e28b158dccba62b889663bda36f0b18b618dac2d61da63670e986461315c5371486be1b29c69714dc521b79db5895c3a61c451cb2ae99864728e35))) (ReplayFast.packedGroup 1 0x2fac74e73a8c4e0148c4201183322fa81d24d2935241593d64cc81a26de907a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(5,14315832778760),(7,8599304769937416),(8,7154040715702963204),(76,26887663753),(77,12806297577109),(87,2309632869821058452612),(89,2236207379967984883362),(92,26757124263),(100,16174088808091),(107,17075374771368),(109,3735817413582200452),(110,34425137384),(118,27694546063),(119,5174290599591316502),(120,10316862840661522),(150,12252775786643),(155,153383),(160,3843905110712587398),(167,28501422229),(170,27025822361),(183,6414433838246534),(191,40183944),(196,33460399240),(206,10066995192540174),(208,162603),(221,10770410850248213),(227,17626477194911),(228,20073077033476),(229,20079522631717),(230,20075358734882),(231,10280715587439108),(232,20079522630148),(236,6838640511356036),(237,17486885510315),(241,20486200776205),(242,12392635386500),(243,15903245291158),(244,15691170269828),(245,15692244011652),(246,16860476164740),(249,10347922430381574),(250,55939732),(251,10351220965264902),(252,10351222039006726),(253,10351222040579590),(262,586227236880787359408919684),(263,12530342776454),(264,15829952975015),(265,15828877659782),(266,15829951401606),(267,15829952974470),(307,25543126155),(308,20486200776202),(309,20492646374443),(310,20492643227146),(311,20492646372874),(312,17625670871253),(319,8809174867457163),(321,12805221734026),(322,16105367754923),(323,16103756617354),(324,25550470809),(325,16105367754378),(343,3428939870916075016),(345,129785),(346,219935),(347,4566420599288202402),(349,29039080084),(353,20492647683599),(356,17626477220583),(357,29032788628),(358,20149715357199),(359,14311925770760),(377,131321),(379,196437),(400,2310119822496472058010),(402,8527011621721739),(403,53153633284),(411,10770410850248210),(412,10774259678341171),(413,10774259140945426),(414,10774259677816338),(420,49114783),(425,12806297577106),(426,16655125670067),(427,16654588274322),(428,16655125145234),(429,16655125669522),(443,215893),(460,33461973652),(461,5588936221332890646),(466,548755403131451269744648),(467,127681),(470,25549431974),(471,4477021454903828),(497,39358332980),(498,65383105),(499,213885),(505,8177645703238280),(508,13449243308617247),(509,8810551274469035),(512,7402624618682010),(513,25550480554),(514,34154060974),(549,4512127327262557343),(550,13449174320710199),(551,8668437381212822),(580,211839),(582,31855302285),(583,196407),(585,127617),(590,20493049027627),(592,33468265108),(593,17208107947659),(604,22278551144964),(605,11406619797654020),(606,22278554290692),(612,15696547383940),(620,15833181032070),(633,8671395412546198),(635,4439754863674731657),(641,6904026559680655416),(644,39222267941),(645,15970888681608),(648,25952075418),(655,17211733936794),(657,2861373215666866762262),(664,13449243309399583),(668,8883537143499444),(669,11760047558270534),(670,11759150178276366),(671,11759150178274318),(678,33460399252),(679,32130567823),(701,11970670340647492),(702,11970670340647444),(703,11970669802981396),(708,64072393),(709,29046966420),(710,34022468244),(711,16862759955090),(714,10913279717174822),(717,558200063828146558086152),(749,16454885153966),(751,7570346339377648666),(762,32800342559),(773,8809174869568154),(775,13081847360170),(776,7011619336587609122),(841,4367733621030212258),(845,33347178664),(846,8739490763428382),(856,32139748506),(863,8918308121838754),(878,4602202692574348450),(879,2365785724841891552930),(880,166693),(887,16448965138058),(888,34021169339),(919,17212950832818),(926,8883537139820723),(927,130809),(938,4494221511301360290),(946,17350658468020),(949,11759150178275854),(958,8989020060222626),(965,40026002959),(966,4602202692570930850),(971,1182883750152165175352),(980,32805857988),(983,8777841879911574),(987,40026013227),(1013,32805857940),(1021,17556546614943),(1022,13449243308649582),(1023,13449243308649534),(1024,13449243308645438),(1025,13449243307596862),(1026,13449173917031486),(1031,39358329908),(1035,14179603651206),(1041,8635866097724036),(1060,17693033718440),(1061,32932193941),(1062,16930540704391),(1063,31319215759),(1064,310057506400483478959845398),(1065,8989294401258658),(1066,204661),(1067,7298155903778819076),(1068,28506688165),(1069,9024755789545110),(1070,189263),(1071,207625),(1075,203637),(1077,34426185915),(1080,217873),(1081,221969),(1082,33609582234),(1083,201493),(1084,6556823552086183),(1085,204565),(1086,208749),(1088,17073763356869),(1089,8777913827689634),(1091,201509),(1092,215863),(1096,21380013195),(1098,1792258112351079304324),(1100,217897),(1101,25953123990),(1102,3501596492101915268),(1107,217903),(1108,221999),(1109,199475),(1110,17350650070681),(1111,203571),(1112,34426185971),(1113,211767),(1114,16042292236455),(1116,33618236570),(1119,204601),(1120,4458087161577702562),(1122,13238136269738552),(1124,204605),(1126,34013014681),(1127,66976472),(1128,208745),(1129,131225),(1130,25030561155115),(1131,201541),(1132,187205),(1133,153357),(1134,34274623126),(1135,208709),(1137,66433217),(1138,1182540840989068910600),(1139,217929),(1140,219977),(1142,211791),(1145,217935),(1146,31182898824),(1148,31726843532),(1149,2310319747458951702),(1151,1182847721354066700820),(1152,7588219999861902358),(1153,7516303143849202714),(1154,215929),(1155,32125832847),(1156,20080730589717),(1157,22279762250244),(1158,20492642438671),(1159,3447165995216348298),(1160,7335878509758284834),(1163,17626478013630),(1165,25809682463),(1167,17074569463976),(1170,196431),(1171,67215561),(1172,5588935808879710742),(1176,217969),(1177,2292093077306236975),(1180,9058839049895598),(1181,196473),(1182,13449243309403679),(1183,17208106628237),(1184,6838365632402564),(1187,32809267413),(1188,8670227165942407),(1190,521695736105525205774888899142),(1191,29046936197),(1192,17143959761079),(1193,6147421822285566040),(1194,17211733942938),(1195,12956659812966441),(1196,605636480078045203430456),(1197,215881),(1202,2236207379969595496098),(1241,32805040788),(1242,12389946041485),(1265,14663468526111),(1267,4295601049061874729),(1268,64072388),(1270,61972163),(1271,2347284656512144340122),(1296,12393570708109),(1297,16452052139151),(1298,6129301867162806804),(1299,8424961854752904),(1414,4582072343223623208),(1421,34291942078),(1443,16311526184591),(1452,28628561044),(1453,28636426900),(1454,34291942071),(1455,33609588378),(1456,1654124014905156721704),(1458,2346093309130715192360),(1463,2327574293319519064103),(1475,1921456566119264700936),(1476,5912986078203382792),(1477,13081841052814),(1478,25146769038),(1479,605581067610519321735188),(1480,196399),(1481,2861373215735853896214),(1482,34274623129),(1484,310085868522050229983014960),(1487,22556249461289),(1488,196465),(1491,13081309175465),(1492,151333),(1493,13449243307568687),(1521,8951423499038292),(1522,8954172278895223),(1540,17486886589134),(1590,66945689),(1601,14182967221898),(1606,11979542804607061),(1612,14311925762056),(1616,8174064213741621),(1617,8174891275718697),(1620,33609578123),(1622,4620463863129810070),(1624,32796664995),(1626,17075369240229),(1627,56729289),(1628,13273318893330480),(1633,5912387943879447048),(1640,14311925769224),(1654,14504772184875056),(1657,6777925768231022105),(1658,6777925768231022121),(1659,66976409),(1763,10351220562611727),(1773,12254117392437),(1775,7330603511881781),(1810,16868947897032),(1812,16379169266741),(1850,34008302111),(1928,4620284078726637630),(1934,4295746327951757392),(1947,20079519484420),(1948,16654588274325),(1949,207685),(1950,26268053304887),(1951,9024618759286453),(1952,2310319755110411801),(1953,34021169307),(1954,25550470806),(1955,4566173758381447842),(1956,17075374771400),(1957,13081847360166),(1958,8918925657080994),(1959,1792762621681473227908),(1960,17626474052795),(1961,54366862),(1962,8809174867466906),(1963,8914727983733402),(1964,213845),(1965,27017948296),(1966,6838846670838916),(1967,8847113526539938),(1968,2125489689979423114394),(1969,8953285390736538),(1970,16248981201464),(1971,1755815654322231653519),(1972,2273153327120027823253),(1973,16454879108267),(1974,8671395410446998),(1975,32132126375),(1976,28636441241),(1977,54365326),(1978,33073499286),(1980,193353),(1981,8883537141147827),(1982,17208099812491),(1983,4475677003494018184),(1984,109264),(1985,15828877659791),(1986,61972164),(1987,201),(1988,203589),(1989,199463),(1990,8670227170405511),(1991,14868009003144),(1992,8670227165945479),(1993,16042560671909),(1994,17626478013678),(1995,203557),(1996,187173),(1997,110721),(1998,23128775306),(1999,16930138055839),(2000,26486067365),(2001,33208480404),(2002,35981629956),(2003,16861283575442),(2004,34291936927),(2005,40134513668),(2006,1145755616394611819554),(2007,7291120921101),(2008,17075106334888),(2009,207629),(2010,2237627809423168516),(2011,4370365995031044),(2012,20151478309988),(2013,17074301002407),(2014,203559),(2015,8883537141147816),(2016,9059252037863592),(2017,199467),(2018,33750622348),(2019,8281477872442535),(2020,26488164517),(2021,605636534121242342489144),(2022,43517250069),(2023,25144671886),(2024,31730015884),(2025,8671258779161238),(2026,131273),(2027,14863981160072),(2028,25030562732644),(2029,8105555071946919),(2030,33468265096),(2031,25543128217),(2032,10351428197436934),(2033,910662335332033865887814212),(2034,34291940535),(2035,26488166565),(2036,8668436842238614),(2037,13449243308358715),(2038,8424898648693914),(2039,16448428265094),(2040,25029621634148),(2041,23932512403),(2042,1832547665070607),(2043,20080190573060),(2044,31998451398),(2045,8670227178528391),(2046,2008469525514767),(2047,17144231342185),(2048,2346201994620342971534),(2049,13449243309435966),(2050,26267918594622),(2051,6836922120737924),(2052,5912986078204957192),(2053,605636479688402410175502),(2054,66450128),(2055,33616143514),(2056,12964152653422640),(2057,8883537140631764),(2058,8883537141147848),(2059,14320814592645),(2060,12389946037892),(2061,13764335571590),(2062,1182883855701106245145),(2063,13449243309437550),(2064,67218128),(2065,13449243307596875),(2066,17212682104501),(2067,31737094340),(2068,8667954730581654),(2069,196425),(2070,4259434681573413005),(2071,13449243308651087),(2072,13449243308620847),(2073,2337664473476528424090),(2074,17626476148383),(2075,12389946035844),(2076,7049264363803268),(2077,26267918594639),(2078,13764333998724),(2079,17557083483807),(2080,13770376155782),(2081,8389854532038313),(2082,33750616204),(2083,106697),(2084,605636479971939107771462),(2085,605636479688952568639001),(2086,16936051485831),(2087,34021169355),(2088,17548070171798),(2089,17005708940430),(2090,8174891678372487),(2091,7444458928215203342),(2092,29032788616),(2093,33208480392),(2094,4548370188807260308),(2095,4494115958587740834),(2096,13449243309407287),(2097,1740913781676786660969481),(2098,17626477228782),(2099,17418838706316),(2100,6777925766079606313),(2101,3500961729889246852),(2102,3826384741634218116),(2103,16864778488452),(2104,16864778488461),(2105,31729989260),(2106,16454879106703),(2107,1989299064739603513643588),(2108,14866129954951),(2109,29039080072),(2110,16383207118025),(2111,6633809683578380335),(2112,17556546616507),(2113,7048439864824452),(2114,8883743705385140),(2115,31726835851),(2116,8883537140631732),(2117,8883537141141684),(2118,40184980),(2119,2273100447006618365062),(2120,5931249040171782232),(2121,310057506617008104526875716),(2122,27824827531),(2123,22347265362436),(2124,6777925769841627673),(2125,16455819415183),(2126,17549017048218),(2127,4367909821669803170),(2128,8175373657133732),(2129,14938079588021),(2130,26268053304879),(2131,8883537143507109),(2132,16103756617357),(2133,34426180325),(2134,3500820990655270020),(2135,12956662094667823),(2136,13449243307572271),(2137,16036111404678),(2138,2292093903012917303),(2139,2310319753499799065),(2140,8316797936027788),(2141,31856872077),(2142,4369742690275365),(2143,7332601490144943),(2144,16042699105430),(2145,2292091427099271215),(2146,16860476164757),(2147,8742591614003380),(2148,131223),(2149,150285),(2150,14250479009434),(2151,66945695),(2152,34139075191),(2153,7472851211039256),(2154,17273063564946),(2155,8527493062551195),(2156,17626474059454),(2157,13081846046381),(2158,185097),(2159,34426188973),(2160,8316386023398028),(2161,13287999485070),(2162,20148247366148),(2163,49888915),(2164,8742592150874292),(2165,25550470798),(2166,33750622404),(2167,15761772472499),(2168,2365785303046307806370),(2169,3428940215059029127),(2170,29046938245),(2171,3898511326529268870),(2172,1173624313927760916536),(2173,4439931887864602281),(2174,8599858832289938),(2175,4548368810390939288),(2176,8388131031955086),(2177,2365749697011778149026),(2178,16796187963538),(2179,2328764938603576766610),(2180,32132138670),(2181,29046950533),(2182,8953906156130998),(2183,131285),(2184,14592727393421),(2185,4403126553900557444),(2186,14592727389828),(2187,13766475698760),(2188,16448965138603),(2189,9024618629549224),(2190,67219663),(2191,16309645560461),(2192,28494080647),(2193,16655125669525),(2194,4404040660656940708),(2195,34426178245),(2196,17073763371081),(2197,16791892482729),(2198,8174203805159465),(2199,17618139963053),(2200,3428585057472503337),(2201,26894725737),(2202,8319482695032888),(2203,4259643996797228708),(2204,7588573702766236228),(2205,3500503850672786564),(2206,31328406153),(2207,16860746704530),(2208,26267917808238),(2209,6886012574018337839),(2210,32123213455),(2211,20079519484429),(2212,4295746323646304264),(2213,6414433703498374),(2214,6201809444033061),(2215,17625670865049),(2216,8174885207301673),(2217,20073077033485),(2218,16447352950415),(2219,14177456166025),(2220,16448965138063),(2221,14177456167558),(2222,4367838971611929250),(2223,10351839440555529),(2224,3500680253165605508),(2225,14179603649673),(2226,10351222039006729),(2227,16447352950406),(2228,2346201817042747686455),(2229,3465319681768848951),(2230,300133620768718805191365305476),(2231,6556821393015359),(2232,6705727369720653349),(2233,4638583747516942548),(2234,25953918637),(2235,25953917609),(2236,16035036089990),(2237,16035036089993),(2238,12530342776457),(2239,15828877659785),(2240,13766483055238),(2241,3717733458185305615),(2242,12530342776463),(2243,16448428265639),(2244,20493045880330),(2245,31320526473),(2246,1774244521490580794399),(2247,8385998717784711),(2248,4167494818740114564),(2249,25952084143),(2250,8212343651896452),(2251,150281),(2252,31317904009),(2253,16036111405223),(2254,20493317463083),(2255,15691170269837),(2256,16035439790733),(2257,16172206606980),(2258,11567326368388),(2259,605607921918219961953244322),(2260,33603536538),(2261,8210145443139237),(2262,615297792853755637709225110),(2263,4530145099213014178),(2264,8668230683808406),(2265,8176061522465416),(2266,16930540702879),(2267,8986886527348377),(2268,33471426201),(2269,33476151444),(2270,17414266386074),(2271,34426181819),(2272,4259643996797229732),(2273,15969947570841),(2275,34410428087),(2277,8034223312409220),(2278,2346959973270007929998),(2279,2161625939176720504970),(2280,4439156315409164937)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35034,get4 s35034 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35034 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x971c862187819e16a65c31268655840c8da84065bf32c8ed196ecef23da65b703f8d0a680645382f84c55bdc0fa5bd469b1a6a4516c4c9a67fc5a3768d82126c465b32ba8ae61ab5ca34018b2e72865af3dd900196ac78a4944fd72e28fd5675c1e667565a721e97ad94de5363a58c623ada53543acae243a614f853870d968cce2376659f30c8c563b3659b0429f1d965cae63b365931a582598f8c3868f8658f3658fe9962ca6e2998b0e82765872ba8ae61ad658336c9d7995fc98e2c5656b0fa90962c4522b10084b546bd1ae48a60232898aca95a8a66367a0212cccb3229f657b18c80fe662657718c8d066c565733998f2595bc0fe275656b2898aca83e51733189ebe45c65676789c8e10f9cdd4a9d2a62be415f2d482c2057656313a854d957c61a499655b3e192b113fc3b213f805d955cd0667a655336a95c5953c032015829547ae4a247a654b2e3a0f22c5898e017439732083957a4c5923f7e4be7a48fdd411c0ae41165472ad9f015d9c7861ed9405216c85a5d965432cf8aa582dcb4282d5ed31309ed212c653f0b188f994ec84e21a95bd4accede4ac65378128d7e3fa63c709ea3c559dc86a59d650319fa50194cd19e2d0922d18bcd0618b8e3194bc3860e0880594aceba3fa65272729ef246257270ad88865c9652336c90b9947c09e0a650a32df87923b890a1946c3a61398545512d2be4828f2517be00a17b94497fdc0de7fd6517031805d834cb76834651334094118f1c3268f160db8368a5d943c1160a182fd8d1c0a205885268d1850d8d6e35a1d857672189765942cc760e8650732383a1940c8ca86d64ff03681cd93ec3fa3c188e61da544b2f7944993dd08e469626b2b3a26a7fc64f32b38bf593bcace93acb9a2fd64e726293d1140ca2a1408d7142ece3242e8a7d29ccb1629c8fd5938ca9e2d8643b340a4398c6c88e8c664df3418d025ba5fa73c29fa5234cf06234a1012bdcb762bd64db3ad8e963185fc75c885a547ecb922b48bf12bdcaf647e9eb2473928a7f164d73418f29934d2b627264cf34099e5932cb823f564c73c188e640d64c333d84bd92fcc9234a64bb1c78ca26de64b730d8c5a3b164b3028a409844cc2684464af1bc9c6d92ac3ce10a64a73108c563c3a3d1928cc363118d29927cc323108d29926e18234a639b3108966313896a8e6649730d8c4634b649330d8c460df837a34a84b55c7cb6e5c7648f17584b5922c76a1d68efe1ac648703f943d920cd063b78f8622092b188dc59288d647f30a8c3a34b647b02a83d591dca0a34d568f178968d91cc3a61c7624b892871191bc24a1ac5c6b3b7a46e71a411382a8112131646f3418a0590fcd0290f646b3918ec63098f0d919c41e10880e20f3646377683366cb645f37c9ded916c17a14564570de83821504d271318d265b664530e18696106644f41b8fe5912c3a6150644741ba40176fc6ce76f64431b39d315b6c4c612c8cda7a4547f51f87ba1e496d98fbd07a8fb643f189926590ecd065bd643749d9189780c3a685c544b2db944977add527808e0677a64332a18bd990bccaa0f5642b19189598c9c63e8c964273f19e5951fd43e1e3947d908cc2a3128ec5842ce4a3eb8c2a84256e33b88ede5b8641f30a8c4a3b0633f32c85328cf42cf1d6876a0b386b177cdd5277c8dfe780641b1d187422d86417393a3e50b9dbda0b999c52efcd5a14246ef1bb8bbd904c4f2204640f10284c1902ccb20f564073288ec1900cf8a3f963ff1518f9289b63fb139860182ae0aa13163f70ee85558fce3660e9a0ab82a81258fbc8ae25463eb03381298f9ccb23b161d330aa1d18f8c37a1c362df23096355edd29e0c05677216884e5ed566f8b7966e59d63df2e48ad21f9597365c8f357f2c8e67f2522f41a922d8f6cbf62cf8aad742dd0a1f89db162ad88262a8dfe62e63d70e984b18f4c9662b88b617ebcb8e09f9fad8f3c5c616f90358f2c5b216b87698f1c68a096c2ba096622f2ce8b520c15f472d09f4503ac2c203a5d470e1837e1d9493724b891624d9d45778de066f68af2778566f213966d4cdd3364ce805d4c4d3124c2805d5cccd0288b4f3b3b797313cacf2a2c98f3947fcb6e47f63c32398f060b19fd18efc71e1c38e4e1ad63bb0b0810e0c063b72359e89864e1920d463b33b78f8636aa09165bcb9265b63af214884656863ab0b588e20d4626b2cf8bf559bc846214966d7b2deca89a61f33b7a1f182bd04282b61332dfa1318c8c37e8c862d7217a2d57e0cc967e0629b11ba2995d5cee65d542cb0b28345298d04229859e72df99e548dc36248d5eef4139eed411ccae411489b3dd88998a5c0ca8a561a72dfa1a5828c2d6828439b0da8399485c07e485475f2f9875d8e9c2be44d63932e08b158e2cb9a471618b1c2a1897bbcf862149c6973ac2c68465ca336a8a764005c6b3b78ffd6dec71e1c38e4e3b053eb0c8a3794f5c3220d153c7421a21d2fadcea2588c5630c874e2fa8ec23b18b824f18b15) (ReplayFast.packedGroup 6 0xc56727108a30e3c09f299c8c4228c2841e31080267ae671f014805a0cb90e99c6d05654c574741790625d165fb40e91a50cfc33e05aa5fa07662cf171a2cd9c5c7d61ad67132e38f5149bdf1649b43771c9837545ac49a45a50c346f90c20416397025a3959c3cc4a3b461bb344a1ba041670b26d81259c1e0d67a763630b1a3619c0c63a15064ff170a4fd370cdc20e666ff26691ed9bee0a22f5a07d9bde00e2d866f33c187699bbc99a805cabe29f51ef36da015454d15247b66eb4448b297e5ce663b79f9562bcdf238498ad622cfc662245972e6859586cc8d6144604b3e3a049200cd968df47ff1ff880140ce1b240c4fd73ab8fd5297cace29766e74218bfd9b8c1160c266df20188120c9a27d9b6e18234c66d70ae8a9997dc87e36d8f8640260cf365a0cd8f7ca9220256e78f78809587d61e21e887e58c561f58788925b9647b32ca47a20187023939f9297d59070af99059b4ccb291e66cf1bf81359b2c3860df875997ad4ee54294e2224888a52a869253a4c7331ca5e96e3c3223e888de204400f006800e1ca86766a8cc120fc43ef3328d4e16083ed692da4a72485326a85a4b14e85366924c0f7c59f866e38c0e48666c79b19c1a116a5659b1c38a11ca5659b0db626d489c26445e336859e622709e319afd04e3b790059aec8ee07290362f38bd62ac8b5a0d566b70479eb597fc61697f66b30ae827a2a652af34192ad9abcac23ce66ab010804e07566a7352814606191b613666a32b986b19a7cd3612b82fd9a6c2c61da830e0c1a303033a301948def25cf5a6f0af8345598c1a6948564b69b820e664485b216a69a598884a592669b2118856593669707d81ea633669369a820e66265a30b09291216c84e21649eb27a80d226c64af63e820e68a48735de965221c9769358cb62358a5a1057c2ba05764330cfa4313d7cac63409d7134bcd3234b8ef63d764279099e6584bc08a84b897188dcf8a88d5b836e086fa92b5c431bd9c419a3c6d271b5e730929e7222886b158dc8ae58d641301783b290462cb22e8f062d88bc640a507341c91a546bc06a31b89c22bc897646b8d115d4c06e8b2975279b5e27320a28d720de267248c7e7205e273238c82789668b0af93d59a1cef61d86683228867e2019e9616b894d99fc9427eea67b02482a599dced23d966731e49189913cf8a365a44d99bc8be253661b986835199ac13264766677c38991818cf76818665b0c8a659998c3a682f84b5997e01e318665b2359ead956c62286159072e6907741d8c69451cb9a0b58f0623aa0a231a84ce2f28bf62d88a8e641489f3bd889d109c0e61094f633f881ba3d88cd27a650af42b9145921cc9206e4c1b3dd90423fe44d7062818e01744d321fa559078c4d213580060068c0630681e20e8634f40685fa20256f72b88ae62f08bc68d3548f52380f65bd548f921948d995cc9a2644587352858526fc9be25c49e72798d35994caee3b3664f051a64b35284dd800ccda05c842a0388b61166c59a0e75c5780089016f0dc561bc86f61b29bc1715e64a1b386fa715664b6df86d26e4664732083a24429f8635292191c6ce463958719990cc760e7663f10e839d0fbc3ee00384d9866c8be866663b231963529ec9124768daa29e83367286637031902d841c30684182fd98cc23e09a5cc310f8462730662f1c19e71884c03e01281d5483c5f64838ce6076a2122028dda0e38c2a429662b37f8e1279a6627091832d229c8a68ba662336a8a79987c37a0df84b190bc5463fa8de23e4851589dc16e14550b713184b6033842d0f2e42e15383c941de2760d24eef0af90763bb90b5986cba689dc30e0c180c6024a275985c096984cc9e0f5450705b8505790caea2b782a5760de427648dfa7605e433818dfe790660f0af80c60c357b72e3828a5ed433b39386a90c5c3160ad88720ce647b1c2a4790a0c2829325dbb00a81d53ccce663cc5c6f71b9c561b79db971bc6be1b29c6d982cef68d84a7b476891229e660722d8951980d07a88765ff0f885a997ecaa22aa89aa07365f73b4a3763b1457303085720fb444f70a9c621139c11847c3ce84765f33e2906a3f865ef0918295811cade2b98ed13ffc8668584bbb0afa00231a4bb33b8878e5c94a7b29f8a7a2cba045077c1de3ff92be4b1920215a8bb20ce41df2ee8bae077833931ac2be0d4458b353858a13540670198c6a97ac9c225c65e705384d1978c6a61aa803e30f842d6e0dbd61bd9b81977c3665474d6f35b850d976c75a975c7623c2a5d5853e14e1c565d70c3894e033849610965d341e8951973c28e93265cb824a5932ea92995f4c2c63bd9d4559dcdaa5f4528f010804e0734ea73a98b8a4a3566f59d966d916c32696463bb2e8a3b90b2c31a0b262db35ba4594a6cb764a6620f0dfa2d9831cac283160ef015a20d829cb7683b474b2da8749225e52e2255033829903135cca2a35c59973f19995784c702783ce4e3b4578f068819e5e35e0b7849e0e3799e09)) (q (ReplayFast.packedGroup 6 0x428c052011a68a86c81d53cbd7924d290a23cb87d6415904a4d497764d64f2f42897924cc803601680520118f2e4d792d22df933695ca6024d489624f48e622e0935a3b7a0764af920a2fd8f262b5a2654d7e38a45693e24d793e636aa0764af92c24ad91e64989f0e5d193c14d7e19e4d74f2f4d892d22bb8c565e48c325e58fb23b08e663de803601693620a68b6e428933262d978641e935a36a82ea3cb58b7399875e702907a4d657974d890a25e4935242197874b480360119faa927932a899a4354d8d0a28e293325e193624fb979636aa05e4af92c24ad91e64989f0e5d193c94d8e38a8678bea4d8578742898da4d6875e0978bea84682be4bb577798ea231428d77642893224cc88224d4a3d22b0863641899ee4d688527288daa49592ae38c92f633da3855ddd7924d253134149775428d7924c893327bba5325e1934a418a49e1f58be200d805a01480463e2906a9c7838e4caa2664b4931226698b60ac90a195cc96200d805a8e493d2956ceba0a5653320899ee4d45eef5e4934a4c893327bb935990dc12603e9a017bbdeee4b0926247992be4ad8daa41897464ca63d30d992d1897ce664eb62333e2a71d5d1cac22dd8d022669745877c5f60755e131f89d41736c8c28975c6f736872a7775c4371b9c421b99c6d4d7cbea4d757935e497e71d393215e5cf863de93ed5e4c5665e1c8224d4577721490033e18daa400576f3bd976d5dccb8e2c550eb0c890e95dbcb968f4575f12aa61551dcbc62d8546f5f98db25e1546332c9e11420d082256543750d88be7c3954950dc8be231955e50d88be410904a5e5943615988be412955550dd46e87788b622f884250d94625dd94761d3977151de00a3b7927683154632b18b6a26d85668e290865dc94622ff9fd634080fa4af920a4ad99862b3976d50de1de79e92be4828ee650da6725d754732b38bfd50de1de79e92be4ad920a51b8b6a22fa23251c8d0283494368e28b9a82c80ee2b1998693c979150dd47650d908690a950d51ce43651c856651d64378e297971d3979588ce1de79e92be4828ee651ba0c65d7c8be5d760c72da8d0295c575f1d395555d1e0c6661546f51b88be554546f22f88c6557a21e40e8b8247187ca87788b622f88423e1946e5dd97963b99e7a2dd8d024af92b2482877a1e48f265d7974651d546f8778f861f288b622f884251b88be555546f887903a7c08ab62e0a00a2dd8ede34092be4ac920a4ad8f2639893d225b89ca276899a03ba0b251b80fa518546f1e48ace51b61df22a88be550578b0a9802676e56cf40f87927e5546b51a943603e96cd51ac0f603f94695acc28e5ac576f5dba4ce5e2619340f9f95488c36e3329221859e1de0f560532e6830d186c61a72f5fcb12ca1661315f9f10b9efd7a4c69221f951973cc8763b98a4679e57374718b4644d52ff237a5312cdcd024ac450754c92fe1418b36159906a73c953658e90865478fde217952e1e18b7634097364aca68a3e195195cdd63a2dd8fde18d8d025cea6ae4ac950e3e1a1b2072973573cd0865d2e7425474b3754c92fe141856673c951e2ff8ab64718b66887963a867974a4698ace54b93fa54a95260ac80fa2b68d022cd5cf3469a7415d2cee63b89749141c50654552ff54c92fe8e2951e0d894ad4bfe74e52b450754c85064bf9cf254d96ba41a951e3c4950e3f7862258e89b63409e921949d917a4cf8a7a452ff7f29535141d5324bf850579fd07e2e59e7d29dc99a2ae8daa29da2814bfd2fe7e78366547a04b421a6057e7c57a4bfd2fe4fe5f5b10e9d4d787ce9681252ff8e2951e0d892fe4be94ae741c8e2641450754c850678793fa543a38a5478b9a58e8bf62ad9d05787d53273cc56654b573b2b19d05141d532141857b0d694ad158c1a69bf45075438fde36b850615e951e219963a159856254b457b42188b686445633b787b690da6bd141d50e36b8ff23f7963a1a485661418366547908622d8bfe8f79e1e74b887e158857a5ce9da273c8d024279e61741c8669564a4724782b21988a453f5e67e1a5a6853e0c28e3f54f7f3df8f827d65ca324491da36a8ac27285ccf0af811e0c45747398a5cd590c1ca7e7563b7c395213f7d63a3f7904a54d563b249952d516c2d63bda0513f7c9263f7945a5d1951d516e19e249963a5909f362e6835a516563b9c68fdf3f7a73a547a7468b7950e86796363e2903a741963a2fe8b427caa2323f98d522b381da3768ce6733563b40e9faa9ce951e8e2a19e249963a9d3c35a4fe674b980951d0f6e2160f64fdf249903a3e285927ea8fdd741c9269ce951e8e296ba74193f99d1d03a2ff5d0754b8792545563b5908d0258e5ccf7339b2e15f9d059d0c3664fe673b249a7399cfc37e0de84b59ced06254b611f7c6a11d2becbde2be662f393a62d9cdc2c20c3673322ca2fd96ac2b296a6073024a07131cc07231c672f2e28f69163d9be659858e63f4467733846672e4afb2da8af99cac5f28c3516f45b856a) (ReplayFast.packedGroup 6 0x2ce894a2fe553336791ba2f28bc62d48842204834a54c887e58f8daa595563f46e800e6108bc22d28ab2427986211b9616191950d54ccdae59351bb003984216f85c2615982a0cd800e6108bca16f91ba18f8b5217083562d28bc21718ab258f91ba18f8b5200398421708bca16f83562d38bc68f3964600398421718daa61a51bb003984216f98562438bca2f18b52170835660a8b4a2f085c62ac986a2d3a3ce0cd967e36a9685468d8562438b4e2d4984e1d887da1c997ad44bc20e608512761b8b4e2ce98623d98f1e5404e230869821271ca96080982920cc9c2271985a293985d19cc00e6108dfe07e986a17d9829166c9c25be406307d9829004cbc229a400f1b78ade0038c8e3208c7661698666188a5689e872e608400f018911a42f9116464917e10e838a2b98aea2d48b3a19c985a022800e6088e221c8872a61383861ad86ae1f580122a5980202e830e24b82f204187d22708f126188ade2ba88323eca51e82e401310e806219c985a022982a166986a0048e221c891260809849449cb522ce8bfa173894a4069c55443c2266004e230039822018911645f843a2b78aea24b8e221ef98320b8a51d003c06219c985a022911a7d9911645f910a4559f1610e872e003984e44387222b7892e38887be60c82e20249de1443c43a018910a7c591564469f6619c985a0229116003984e4648ae62ba86b61f5892e20b4e2324b91b9248cade2ba80921c182a5003c00e061467344791a210e838a19c9822248872e2b98ade89e9862331910e617912626d8d123888e0e3c48f1e61c986661b8fda90151272f08ade836510f2f18ade27da0de292986e61985523fa8c033f19531248c09a1cbc20e600467344690be10e8ade0298a4e6178672618a27a995980226d806e02e82f204146732958e0e61940632ce806298f808a01e985a6088a4e2fd406310e872d004c43a0f78b4e2d4876a19c8012449910e018872f3238c826169866295a2a66084063004912e45f91264438b4e2d483de1da8672615872e10e8ade2baa63e018808260c89221ef82e20a640132d38b520f7876a19c98561cb843a2b78012455910a80f9fc20fc9862300a63e022806e616a27a600603f10e8ade00080ba98fa6426008c8e6a8d86289e985919cc6ba1b0a5b26134013615872e2d38b520f7876a10e8bca2f18ae62ba86de20486b661387da19b86720049aa12a5c08e2b88aea056a5150cfcaa20cf8a95805cc2630a8dd57d8c04601481cd2a5cb4a2a58bd97d6c2c61d95c439a39c416e4cc963b35b836e086e21b786e66e45eef30184dd09bcd4e16081468af826e13647f71fe87f54ccc4964cc51833bf9181778c24a0a65cbf72f9d8a3829d9572fcdea37d9d854ddc32284e52d71ed9cbe2b38bfe2fd907a2e693760d992d572fc7b6259896a3138c423758ace2a85c1f18d86264dd47c71f183a1704c7c220c87229c55c0f0568a92036a1dd21cc85a21c592701d8271483c37e4834f332db8f314cec08a4ce57e7412a05d5f2c2c69bc49bf31f89bd1b6c6da8b856cf32091a93ffd0523ff53ef389a6294e2cc8e4e252131bc92114f8d03e80f53db8e687b54f2c5328d04d6f14fa23d05ec17a35b53bf4f687b5349e45234953af191a3f1106e6ca1064f3b4128f394a9cb6e4a9411300981114e4d04a8ec462f418862d4e3c86a8c6538b02289793fecffa492d24a9bb53870389f194dfccda127a7328c5535b3bc8cda8a750d305191be43481854cecc8e87283994ccc0ce8b3532b23d943624145f717da2a94bbd23a4909f867cba31200183a1119dc621169c11113c4664bb844e111845670d44674ca8466117846e72f532b7049c0e11e9c1d4bbc4361109f594b9d9c666e8dea66f52df2f68b520d252db30aa70d480c5ea8ac51bb0ba87bd43acc2e7d850a34178866818504f18ea5193cbcdce9ae4beb2e9a0b12d9c3a682e47b72d993220d887b52f8cb427ca4b672fa87b73cb931a4bb86924cc90a24bb8b662d183225f987b6867a1c606593527c38bfa40e935a4ca8daa48047b74c890a264987b64bb83225f9904e2f8890a3c4908e2588036315805a30ca21e0a6933a3b09de1413d2ee3e890e92f8d05a41393ed2d9d2ee46e8b651edc7b61e192d92d9d2ee0c897e664990a23c4a4a62d98b822f891367a292de4ed93864eb93be21096cd480c99a80f92c2479a0152f8d0a23c492ee9298b822e48b660c897e664993328ed9e8a2108be241692024e292da4e487b67e55203210935a1e1905a00d805a01480467e593352f8cbe24b993e24e3937e5f293ca4fb8ada0ac8db626692024afa6bd649d2ee4288f120af9eee81d8b9a64960774bb972a7bbcf2e4c65c0b47892be29d59271a4a4a5401cdb6219900562dcff65e1cb5e46e50a342892ee0d897855f9c96a2b8a3795e5cdaa4149005428d7863cb931a428a3d15e4dca267657875f993495ddc47a11b99254f9cdaa3b98ff94f0cd0a66153630c8a1c54d7cdb62229b45))) (q (q (ReplayFast.packedGroup 6 0x12383c9166c00e60d8b4e2d480a21d9866a124a61102dc0b6608806a612859a443466b01a984a003983685d83d2619464f2d28b3a2868a4e287459b01a984a003983685d98665d783d3384986102dcae62ba86b2613806a003983606080b660080960f2848e61098521ca86be55840b72b98aea1ac984e02d82ef03b800e60d8b522ce98520f498320c282ee50043d32b78aea2d48b3a0dbc0aa0c382a102dc6be614406b003983601a853260880b61cb406b02d980200398362d48b3a01aa18a60c98520c282ee4fe406b02d800e60d8bc62b78b4a2d38b3a61b806a048843212284a661098526188f6631b8f1e0db90b22878a4a193436f6188cc660080ba00398362d28b3a6168a1a01c89c2344922648c9f1642f83f204187761ca979a1bf984d048c00e60d80aa61b98022d28b4e2ce9f420f4985a6148c9e6188f662868f1e120859901ad85202d980260c806a00398362b78b522ce82ee0c2812210c848a129984261880ba3318c6e3c791ae61690b226da1b9048c0b660082ee00398362f18bc22b78b4a2d39f426168af250f84521209842618a35642785c68f3986a2ac94a236a949502dc0b6031800e60d8096128812288b800e60d809602d80c6128812a0de8a9660898529b4986e0db853661986e63f1892e7908c7a20f86fe463821e61390ce6178e3e282866a39d436f003983612880b60de8a962f0a3967d08caa29a40b700398361288bc602da6d261b836e8e58caa193cfea30098650dbc00e60d8bc22b7853214d86da00440b760a9852003983602584a20de8bca2f08ae22ba8b4e2d498321f4853214d982205f813e01d805e02d80ce610836e1f9a40a1c08766613872a08f930e008864d1f9d8662f18ade61b8fea3f1950658084562bc9aa11f4d832614800e60d80961288ade2d38b3a8e5a3327d08cb2618985a61b8f662bc8f1e5c18456610a22e8d246db42c89f62994573331857119cc9b604c406733386d9003c00e61440632089519003c00e610806219c80651b6cae62b88c9284f4673612837e0e7982a089821a6008a96608439f07b81fa0829822600985e02380ce127a329019c062612800e610837e019980227180620dace2261240676188062612838a03b84c619c40631b7800e610837e2b98ae20da986a3399332600806e11a8cc224280623548c623198c92328839e618986e4458f1e45f82f21f44063330890a00398420da986a4cc980211a806e46e86de0e4911645f80621268c228cd406300398420da986a4cc980201b846a33086de0e4912e44590aa464917e619890a24c8ae62ba9862018985a019986e3c78fc61b69c1261340672b78b3a0298a4e1f9a0dd018c00e610836a61a9332600806e1b7846a0e4911a79d986601989be608985e7038061330c92e00398420da986a4cc9802339837e2b98ae22d28b4e2ce8cc23548c623248ca2329986261b8f666168a1a3c789c25f64cc346e838a547855200398420da986a4cc980211aa5c2618806e1b783924469e766198e0e6178c72293985924cc00e610836a61a8ce646e8cc261c89323698fde3688b4a2d48b3a191a30e8b28809369cd523764da361c8bc66198fe63f097825f881a64839829330c00e610836a61a9332600846a01b91ba1b78bca2f18ae62ba880a4069856204890e0e4911645f907a46886b6308c72254c466b3c798610dad1ba0da86560da91ba0039842125849a60098623798da2619436b19a836a0cc8d9e46e86de00398422f28bc62d3894a6159036204833660a909e618846e3088496600a4fe056912d308c3322d38b528c2961e1c887625b488825b0466b58f98710dacd9e00398422f08b4a0da8ab24279862330800e6108b4a2f08d9e0da8ab2427986211b946646e8bc62d3866a1259802379986630890362528da1308c00e61091ba2d28bc22ac909e618846e19a84966008c22368c65214e912d308d8022f28bc62f08b522ce894a0c392de0bc943119acbca2f18b4e8c286562528a2240d96310dad46646e8c223c8980211a8da23c8980211a94663088da636791ba00398422f18b4e40d894a0da98628cda07e5858db258a436b3c8980211a806e51991ba1b7836a31da642442892e19a4f235198c223698d9e46e800e6108bc62d3a2fe8be8cda618846e368903681f894a24b9621369cd9e46e800e6108bc62d38b3a61c9026369a2fe33698623da846e3c89709369cd9e2f18b4e40991ba600846a368d70236c96d1308c00e610849a6188c22330cdf661c4c230039842126986210c86de125980201ba6424428c765198d9e46e836a2f28bc62f08b4e2d48b3a0c3892e0bc866a25290364b7943119accc23678bc62b98aea2d3946e40d8da65df93725948da230888ea6e3976a1ad866a5de4da73678b4e2f190362b98aea3698db24ea967e30888ea6e397ba1ad97ce19ac66a61355330bc87bd519d53246e800e6108b522ce865624b8496600830e0bc8dae519563f40e8b3a2fe553354c9856) (ReplayFast.packedGroup 6 0x3c7ce765388b9a5429f0e1d38bf653d8f1e54049c7191907a43348c719189c625288c6433d1a639d50bf2f5a1bd231c9c625291a623150ab024900b0318a472b48129231c9c622a864653b864627188b623190aa50d88424fd94ea5428ee636b8f86291900942ac64653949c719189c65394d8b4958e2d271cd8a254863e19186122718e762e6908a8fb9502420c7d6538a5ea5429f0e2fd8f1e53d49c7362863e87385120c8869244d8b460b4908242a851a2719b8142ac80686a8811420c692875a1ce89f880693c8c093e7cf969634f9b2f483262c78a693c8c0aa91b8c2e0f54d8b19194e625486464218d893c7cab68614e8358796c939dce8239d94293a0c35a4fd43cb58683ca5b14e770d694a92e2c68e39744772e28f51118c46211a847670d446375384627184e3f06991ed388cbf62ff8b964234da30afa61a7ef4d8b541882653b4d6f8849789353cb9a82c4d3349d93e1344cb96422a239331cd022b18e31330cc7e25c8cab46c8d7921cc2be4f593ea28ba60e075450f55e881e56d450b0a79de21c4417b143817a142832a2f6485b216887232a886e221967132ae5a65994c8753a87b25664c6f3628a69308c8de4dd4c131c0a40925ccc7e01f8971302c16e0754c0331d847279b4af34ff8db25054ae335385821364ab33a18e5d29ccc9a7b68b6234a8a1b2e2899127dc49217d49c787e829d26fcf9a3e78f1a87848336e0a46e71047e70df838218047d3009a06d1d8c40a1da467700aa0310b3c67641e91a60b394021d88fa2209940919dc67655a87d21d842cf39f876219d8f9a3e28fa21f9956655a957a41ea19e52d89be3c188ba20c87ba0b394e60fe953a21ea21e3b295763999e2120cc6761f9956a41e87623e2a60220c957926fc7e619d956a41e957a1d88f8a5588792980883355d8e663b2905678147e71f9a19e3e288323b282e20a789320d687be53349330d694d120ce6021f9c76219d87d33e887c320995a51efc7aa0998e6e6f547633e287625088676574a19e1ddc35a53547634698f8a19d907a574472f3268c963d446eb1ba9c451c9c02e04a467719d87263e2957d1c9cfa219d864d1c5c36252d46db2e08a7119dc82a3e88f8a19ac81e56e464f2089565166caea9a845732b38a268169fa111ec912217a0c1111c36210ba1b252b442f01885050fcc8ca22743d32d38b521d843cb5b4888e585436f2b98ade0db439f2b98ade8b9436f3f68ec10dae4ba3f6871d09dd51654d888e52b412312d844e53740871cf808502dcc8a0e8408733985f210b406b26d8d31003c00e60d8ade2ba8b522ce836a028808609d836a048800e60d80b602198520e9806a612892a2f1870a14f8fea61b98663f1839e1bf872e2f288161c9937e618847a44941230039836021836a0288ade2ba8b522ce812209dc30e0a64123048800e60d80b6021a3321238599048c00e60d80b602198521c286da048408701a984a0f28086003983602d82760e9951d09dc2763ec808600398360da80b601a984a2b98ade35b98663f18fc2547986e61c83be3b098523d2986211e94f109dc0860da80b601a984a00398360de8bc609d9866614892a54783a60ef839e3fa8fe61c0836e0f49f8233696f50e7c06a612800e60d837a5bc847a111847661898426008a960e7982909dc00e60d80860da853e01a984a614892a547408760c800e60d836a02d8ade2d48b3a61483f21c0986e021864e09d985a2bc8c8619a853e35b85720c2945515cc4320da80b61ae806a612800e60d837a2a5a332123982a61898423c7857249b8e8119ad832003983602d83f21c0986e021864e09d985a2bc8bc62b78fea88b949d09dc36a01a984a2958a4e6198e1e617408761b98520ba836a3f19866295985a2bc808602d86ba09d90fe46f9f990fcd8320fc864f0ba98510fcc66a10c9832613823e614890a02d86ba19398421ca87be45d917a7c5915643b867698c8c1200083f1193c66a0da800e60d8b522ce848e12498020c2864e6188832504466b60c985201a871688b82ea4fd9422420866a1e3941d19ad832613890a02d86ba00398360da871620f919643e8d6e619823e19a915619d8c0a7ec471702d800e60d87160da8d6e619806a6128ae62b78fb23f0a14e61c8f4a0f4466b003983602d87160da8d6e619985224286ba01a984a2b98ade45d918620f8fb23f0a14e61c8f123d2866a1f0472f613985201a984a2d38b52610876611196dd1c9d84e6148b4e2d498561d887261f697b11b6c06a612800e60da332537866b11e9861166d862610985200398362d38b522ce870a1bf986e3d9984e1d98f1e1ca972d0f2c92a614436f614984e01a984a2d38b526108766111872a5b5436b01a836902dc00e60d8ade2ba8b522ce80b60db8ade2ba80960a940b72ba8ae62f18bca02d88161ab8812228806a612985224a98321b895690bbcb522ce830d02dcae62ba86b202d859a614984e01a800e60d8b4e2d486be1d982ee6008096)) (q (ReplayFast.packedGroup 6 0x2e2cfa62e24ab33ba8ab10dbcca20db439f325839d5fec70290555cb34c95c95dbcb8e5db54471749445349e61e34957f7412a6ad13fe52e13f41df2f981dd5fcd05683157e30dfa7215f6c0ee9b157cb7c3a4f284751733c2a0990cac32a28b917126fc8ee26f578f5e3965e06996955f1c6363624ebf3afa4e55f0cbda28c93d15eec72e34a42930a4a57d5ecc27e91657af19f9f3d4ddc2c6238937548bcdb648b4dbf429903526fc9be36f578b7a3a5295e0d07e887577b895a58e0e19e995dbc28a95f576b201a1ae20443db35c96560f648e7239a4c69b28f195cdcf1a840572f0af976e5f49d05587cdb65874ea72b78ea65c2debe99757073bc91067afa01d5bec05e09f82595bccd868e7512b242a4f5070c2be44a82be07056df03f8009070d64e0e9a0b20708d96042902e30285515b1c2be84a81c25b1805d5b5d8769199cb95b2d88e919a26144ac10a44a56c754ca5a15b0cef68d84d8b2b08daa7288d895a8c3a6895991a1c3569f2b39ff15a6c63a91243f30b183f1109cb620f384255a4c3a6139a7015a2dffe38d56730c888d67aa56638159985596c40a12d5657364a2b9593c2869b856473c188ea8da563f23b8f2e87387b645f4f2f23b8f2e0728b5e0d4562b7ca8d823be56232379ea1206c8de0c88819587c1a697f561b28e8bd946ec54646e854d56cc54692c854d528cc3e5284f1b37387b63c65577429a0c936ecdba07655537cc96cd54ccbca0d154a33128dd9070e12a070805d527cb3a5af549b36c922f069a6ed2cac3e22caa5553c0c32241a88de48b9ea22d08b4e3c0a23a7f654970729ea551fcac670292b650ccb7e03ea0112a7c99a515438f23a82d63c18ad6828a6fa0d48bca2f58a9e0e38bee2d8541b341a55d0dac36a1514da38dc8da14dfcb7e1ee9c69492cc463148dd934ccd3240e91a634c874e492960257f904a581a63a50c524b34c874e41595fd47be5f645dcdb6069924934cd1768fb9f0e4df8d322e6a38a8e98bf652696a25a2969e2b18ace3408be63b78f7647b969134cd37e45d8d325cd94cd34cd37e7c391768fb949a52595965f1941a5809606577a67251f8d31526df0e1d3a3ee5fe97fe5a697f23dd869244d93625f08b460658ee62fd8ace4e497f5525d37e45d8692533548f85797424f8537f523a38a4df548f7c3874e45da3ee4df8b9a2fd8ace58095fe58195de57b947e3dd8ede0688ff93a0e6823a0547f3678daa89a95ed45dd17656c4e832288e81519c8b6253513b22da6ca44e517745d95294e4cdaa3fe517745d8b9a46998da2fd908a7c38ab62b39391515c626598539358195fe57795ee2f98ede3409c0a266a5924e4517745d907a7ea874e5199456526a42a51f545745d907a7ea874e519a42a2568132523947e0bc9456671547f51f8d3690e9dfd519d0ce45dd60645d874e7c3941a57f95965778d0285b54571e297c145dc74e7c396064df917621088b622c945545dc94e8ba861257f95de5548ac645d54575a6968a596943f2b1a43d50cd41a0d694cd4ead08a256537f0d694194dde1ce83583513f5c18e8fd489f23282c62278fd54dccd8613b854d4ccc1ca1ed4baf29385552eacbae2ea530f0b1a3c944ecb9a83d913a0249ce94bdcdaa29e99d94b7c44265247531d4875684751ef7028daa266a5c92eacbaa82441ab22481aa47b526f8248baa825523322a894d370cdc24e252274c5934e208931d483e392293a04146fc64e55a51bb028a61119ac82a19a464f193957d1b5dbca71686d676950234088e463c34e5f1af86e26f14b3f2cf8b4233c471b3e588151a3cf961a38e961c68e5d46cc032015829a8f8449332c83d6124837a967a1d265a9282460876546bd1b246b9ba146ce44246bc6e21af9b9d468cade2f642fb0be9e428e8519700f80260a9517f8359eb944bcb8e44b517b922876a0929f4545dc87e861512f7f383da3d4512722495411bac02a88a46c31b086ea6ee46c31b086c66e1510f412958143fc61208b81fa68d50ef309a025371cdc63c0a1012ffccda8bf8bfd42ac8ba5f24be32f88bf9420c3060aea3bd3c7c0fa5894e8385182c67a5867e9754bff0b19fba7ad8d35271cf060b5876a9be85f60d448c70a382fd1e4c3ce8bf42f327188c618f86460bc87922e6a0b20afa11a4698bf62528c6a29190aa9aa479386786121e488422528bfe1d395012ffd4e27ea8bfe2ad950a5cc92651e4e19e254903a422908654095064fd950a2df94e23dd94ea1e4888a36b92b2777973265b88090bcc8b6981a6ca4218a4654194e222d874e540a60640e82d60d4869286794ee3a09f028f78f1e4fd88b69b2950a4bd8dae21f9bde77782920bc913a6744f1f097a4ca39893f62df82ea5428dae87c4e833a093f62df82ea54294fe21f9f953a0d50a1d794fd291d9062e6804600d87b682c8a462fd49c718f864618489c64338e762e690ee254908a5408f1e4208e8143bc8423c750cf22ea5d1271c63e19189c618483ca) (ReplayFast.packedGroup 6 0x7c9c38630d837a3168ec21c45ecf30f90ee8925ea71e880f66455dc32b796bd71bcdae2229c6e770571b2339719237c8de7a9571b0c88c1e5c6867e7b34dbf10085de36f5ea762da07e6e3580321998017a3c5ea7c9583341298314bbcc824bb57071259ea544bc5c27a34eeb466912d138ceea1384ab33e38ab10f6cc3a0f6487386c8871420cb4e5c1432b01383292aac576420433f0cf8aa90bec0920be4bff2ffa335877cef2656561f222961d2a7cac62a754332b19431835c1ca1eda0d5027c3ba1c7809e1505723365a3fe86f4c032228c015c5d72297f42d38c2841e0b49715872c7865455153943963d169c5a64548a7d41dc2be41d61c756d86925345207341a16d206c3860e0881a4e54adb2b68bde48161bb8a8a33672e503323b8dce07290311efc2e22bb87bd863cc2686361af7f695cd86ace6e5724c87321877e1e19501866c35a5095b9f8649b9e03f9411865c82a55b61930b880f66e7618b3dd8f8656e47bf0a78eca1ef51035b69101861d0565845f5b3bd9f5959be1765a9538f59b938d85dd0425aa49d741289d540fd03e3dd89d547bcede47b6083415982180be08280b61630349ee5751dd468b09c35854d29e0faa14f84e8125851cee64e4613f6218b6184ec0ca0349ee984adf0e04c611f7c3956d5a1d1765d5567b59e9685828d58282894255c4cb765c460eb0d694d9077cee607751ff47f8f7a56f60df1718da5836d57e582877a567493324c941d832d60e56d888253460c705a975182ecd0276357535d4a69692b5753089820208698bd51bd75251b60b382c821a08998d507dc1f663581ea64041f708381f668c60b3697820e66057bf82c821a08998d1599cfae28f538f4e3a2d25ef538f4e3966582cd97e0839a59828c29e1ef609b93c95c5825df0e84560932b095c581fe28a8754b372dd8b3581dc4b210297b9440d3d213184b227c8cda440517f873917d81bd3e23679375599e2d659960632e6a0f5817cdaa505605b0d894c9815c362536603f24490a180ccac298857ef7c397ed809d832553601f0d99421804c20a08898bd7ffc21668a486b21a94b17f9cf763fe5fdb0d894d17f4c3665075fcf07c98fd6a9c0f603f9491694da5269082166d65a5307f81e66a95a277f39a5207f9a257f3c1e60859af97f1e3e23aa5da70e09eba7159da623d5fb309486a57e6cdae6235f972d68cf17d0c02e1a9562b328a485363cd8e58a4d2f34ba3357cfce468f95f3b33985de0ed4d2f336a2f20398d2d7ccc97e440452705885267ce50274098d723be5f2b3e2a1bd7c9ccce2a49ed54a4c0ca4a45f23025a4097b6e08a3f95eb73339ed534bc0e234b5eab1aea6517a9c08e8fa5e9789286a97a3c0da40b5e2307d820600250af03090ae4865ddf541955a0f8959d138ce8a1385da713ca00d71ae21e3b35c633338cde3da4acb2b28d295a0d68213147fb39287fa35a5c374a08765704d9d252c40a302880b229a4bbf0748bbe7c85c0b2e58f692efc0d607443ef7e183ed05ecd5214885ba2ef817a3e58fa28058d996f2c5ba3599bc96f7dbd6865a28d6f5c07a7d25bcb147a1516f1c0c604a5ba32829ba16eecc0e44283996e8ccce12a9f256e7d3f603e94f56e1ca9283a5aa395495d5676d9da8eb95be2179585676d5a65758876562485706995c5211d9da2159542211953d676d5a6551886e5625867619967f59f884a21995bd59fd542214955d215c84a2159585522c62618d954550ec3664ff542f6238daa36b954d50ad48a03f94393c7cf1e50b80fe50a4f1f03d8f1d594d652067a305594d67e0699651674c19e068954d65be512507591b36a95f1623d55e36c95f961cd43e504586f22c8951251cd5a8b6894614541930648bd961ae53a5698882575586755195a621f95d548dd23653083664fc5863535835a508585f93c87b5616d3d22929f0135acd6a3eb58572e0a4f15a0c08e82a444b1129c2159ed68259f8baa59e58531fd854d613c2c62e688a6228a5d9612c89250657cf7028d0293456eb03e80f65ba575336b8daa5df567759d97cd4a6debe5d452534af9112494526f2ae8b7a3b98daa266926d2f9c8a22534b2b18fa66d29dc78e2ca49d73408b762b18ede4e49c0a2668a764ad81fa2754bab3b78daa2f9899a2ea4be73b78be63409c0a266929960dcd024a9537722fa19a072a201368c8b69b28da11d8cf0a1d852773b887863cd4c033b7a16249da555041c06e041a32e30052b30af88e27f48b42593a6ca1a09375343cd0e4ac53774dd9835610c7b24ac468309e86827f95837966a7054ddc2864dd582b00a982915ce01615c5797217979560ccaba29dcd0229d533331a9332641582b28ba0d9608cac23408a9d29dcdaa38c9256476891229d58031888ffe36b9fc55e2de9a5e257534b28811515c43e5d44fab2b09455140cfaa140502333790214c3cef64c3464f19a864d271c8ea27157ff2dba191206cfa22064be341a8be13c8c6fe3c84c0301b8c01)))) (q (q (q (ReplayFast.packedGroup 6 0x15a82f2256907a25388420c594aa22f88ad15acb9a0c5856a534934a4d0a19e41da0c250d87f37c3a4f2578916e57c456b2e683ca1fc85960af8d4e867825e024a0c2929856a561959e4c28632568907687c8d0670f85ee50d8d32951926515ac2be2e6a19e929878e21e88be50d863254c83e215a487b1e399064c59356925887642a47f30c583ca52f94d652e878e34190561fc882652d887a18f88c649e8d3121ed4ba1a594b225283e277f8bfe73447f352e8b9a974894e536863e7eb96ca52c473b5f89cc515ae1e25b543170c582f20f28332256903a1a5894e230950254194ea54294ee5b8882679e94e64af88c64828d325fc88850c5e5fa1ce83ca56d959a2e687f218f894e230960e79e92c615a8316068a4f257c47f363687f11cec87a18f895a40e894e23088420f2873a56795a25bf8d3223197a91cec87a18f894e230a1a2256903a21082b61e38f32523872e2318e820f7873a44492be7f59376584548f34c8b6e49ea482584527b39986323419d5a7df9d4d3ccc63e256903a25388c221083ca56e927a6e488c634c487b0cc83ca523958654f887a6368f325688d32585e546506548f0cc878e63689063cc886e34c872e42acd067764697253895a41e89050f2c7d6229a3a61a58ade2e383ca22882c67b897b25ad8be683d90aa254828a0bc903a7c0872e2ad9a861868792523a1c63b1d4b25358ec6536548f402935f5839556224819e6b3500b4d7984a40295394d7d582402cd061e9a461186d00a07643cb8e983ca52aa3a68fb83ca59b86962e388a618696aa59a9616597461b8e9a3ee0f286962299f022ad86193b1cd0636b948d3a0cb8e231a28a113461b52c94ba536888a50643cb8fba3a6229861a0f288ae54048c72e3828e0a483ea84148af538950a50f88877c394f5186e3ee229861a1fc472f7c08b8e1cb47f3583959a555960a8a78dae298819e5c5472f43a8d3691d89f21cb88c63b18f51186c8a61a5a3ee1868b8e2b79f02887a4662ad894a22b87f254f984a56847f31e38886557a29e3419cc67169dda10fa47666a461b2e38ade253895a40e9f0291987f25669f0e34d86191fccab621087f254f941a56847f318c878e5b59dde8618f767c387f122be262973a28d1a5c8ae3a0a0626139cea1a5a67922be3a6229935e22b962e59a965e5a9a3ee2e6a1765aa96175d592c2453961e93c969522bd35e34ca3a62298b6e22b82f28fb966e52c94ba30094d922bd35e229895a40e894e22b88428e996d258c961650f9f0e58956d32e696d234c4f332dba0c23cca29e5bf959e30095595bfcb6e5bf56d32db86323cc96d21e3959e5bfcd0651256d381b96d53cccf32584535f8e988a65b496fe8fb91a62e6894a93c880a076935d5bfc94e25688ae40e9f0e2e6960e93c959a58295f2578991a6748ee67f956d334ca3a622996d28fb91a67c38b9a2528d365cca4f220281da6749b626d0a29e62348871e383e22219cc55b4cb6e8e9894e256884222b903a7c38b9a93c9b2654196d25cc94495b4d6fe5b498225c05b270768d365cc99d28ac4f333cc878e5685af33e883b22045ae76ce9af210e9add6b3db266b9843a6b3535f674960e56695f24d79555512cede399944a80262b318c9b1545bcd0a2a74bb32ec819e45b62ab7c38d35859d2065845f437d0a165186d55657883e23428619481d04a4814d0f4fc94122208d0d0a4cb820a462a720994018a8d042509618755783e256860c3830960a410960d830d04a861606f5ff9ddd5c9d5b650295ba56f95425c995857ebc88221d94b9730d5b650295ba56f95865f98b7e18c8d0695597f64a195ae244a06d70fc86e21f953d6e4d5b656e97fe56f57e7502835a52f5377209958149ed5b656f95865598d068628e6a3ca928624493e249e97e636794be4dd95ad134cb7e1345a0b3f09a096b0d612567957e73c94215ead59e5618826558486f5ea886e22295bd5ead54221d955d5e9d0ea6e4579f540904a542444b412942510dc4365e79cc211251671c99fad3ccd60e55794da5688bb245992863cc495722b907a25544375e7993e10d995d5e7d99a7309c3d3cce1a23418f312ebca4a2eb4423618841f0d694da52e94b2410891d05cc422107817233aa2420389ee9443d10e55e57635e997aa5d898225e75abf6af8fc66b0491f96a888a247a0c1494c2b649492798a7c892223953d5c9e5aa22291124afa009343cb7634347f31fc8ee64af920a4449726555a0d2552628f2e3a28b8a3a2895abe0ea509566f59b905641296ad8a3df929b48b158a2df929c453db7d893d942ac2c63c1842642a6263146a47988fe52e904623b4259f4e1c9830988ccd523744167155854e0ef81651c9c03e1c9622b02580921c76227341878e77f62131c1a3b94f0c0fe4f062035c5975587ec4ce8b18351658c38665849ef3d189ed87cc8be45f61e32529cd181fcde675e5ab730aa38154ce30a54ca4656a1e6d27e480aa88958eb63a9a861209ab5) (ReplayFast.packedGroup 6 0x221a366044968280da4ba78048870e98b6680aa242186a03694796927f2480f7af83b2017880e1a892991fcc776036864625588a6253895a21088aa40e87f222283aa7c38886231cade2e088c6844a46a247a13a4e184c1247c1267e748c72e08ade882a4ca00f824281ca1ee13048871e88d323b28886220887a099996d222c0da191894e21088a625584b642da11233a8cee22b829e6e09f0e1e847f30368646256903a25388aa21087762558cf61fc803e7c3a11688288891fcccf60368646256903a255894e22a88a621087761fc84aa7c39f9e8458cd2335888a22be20a93282427ba488b34c888722089328699449220e0a258347f37f29f0e80da1161fc477703686462e6887e255a3a622993da21b8775158e4f22fd97622ad8f7617b97a25d685625e6486f0e9a3c69439fca047a49201784f213585411ddc0da2e6887e19189568e988a64f6876a1dda73e8448eca42d83ae0ea97fa21b487f042a73521bc3b27b084f25be477703686461daa73e255a3a622993da253884221b83aa7c3888621f82c20ae805e13c88820bf82a61358775220c0da19189568e988a64f6876a9cf894e210886e0ea9f0e221887e0b082ba01784f20ec8b5a2208b9a0bea4ca22284f214fa4f260a8a36076817d222c4d6153487f191895a40e894e2108b9a255a11a0c3825e790810a21f887b21e85ee3b99599221d5a2560960e57a877a39a8d0277e4883191895a40e894e21089562d78b4e3b69f4682da6b6097810a21e887f34c9f024f4827e135985a28c985121ec87a80185ee4ae957a5789eb239c8af921ecbde5689582583877a39c971d21bc4b642d84c633a8cee04782fa1fc476b036a09619189568e988a64f68b9a1da837a0ea84aa0bf830e0b082ba01782a613c9f024f48a4e1ddd85a153476b2e6876a191894e21087760b09fca047a2961fcdb821e8d58255e953a50f956d1ddcb9a846a6b60c3810a0be8cd693c89b11dacb5e2d3a21a9ad8c2e926473b03683a61c7871288aa0362c49de11cbe2ee036461b1c7824a1c444d303686462f944cf0a38aa9109d07a736441f10e993d0c5c882449417372a9dfe11a9a01036c17203682f20c5894e22d8e75036c0da10781720c5903a25488b6109877641096ad109e2a250842d336ba15e5d08c19036c41e05c83168c984d21a488b60b58a2225484ce0d48bca2f480da2d08bf62ad874e1cb8eda06586321ce80f61ee8b7e10986323418f3a3cd9296438926208da15e06082d2808954d109cb7e1ee8d0618640db1da85f60369f0610981d62698bee2a8461b5578b423b68bf63cd8ab64a5926238ca4f27e644d361884d21ce874e186473b50993fe502887e1d39f0e61c941d134c8a2254908a1348776186e0ea24c8ede2df87ba0d694b23418dae1fc44d350993fe4fc941e224943e5069412108cab6823441f43381710b9c7ba1e8957905cc1720bc894e210895a41e93aa0c5950222b88be39d419f1e3819d0b4c13251a8d3666d419f0f897562228c029ba92bd05cc2e60c5819e0b48172568959e3dd9042107863e4ea894e56688424df441f568959e410958654f874e7c3959a5cc87ba13441730c582e606782d21e2817218f93aa253a0c222f9cc20d6893248194d905cc63210881721d3a0c105cc86e05c908a5c9841e859960905cc78a25481720f89329107c78a18683e21078171186d55e4819555107c78a0f8891e1ce960e252a1b90b4d40a508940650988763e1a2a279e92be48291120b4863e4ea894e50788be1e39f0e34342d34ff8a76186419f0b98316229819e0b495a2567953e4108dae10788aa254908a566a1a21ee8b7e34187f328193e10b4c19e10888aa0b491362548b46422878a18c87f255795562df8d065fda4f255347f303d878a0f8a12a652419f508940650993fe8a8856a065819e4d893f10b9c31641e9cda8fba19e1e482e60d694b90b9e3ee41e8792867878a0b983e205ca19e61890561d3893105cc17273442e70d694b105cc1728be82e51e4e19e50294064fc93fe2ec861b1d3941d15ac88a36ba2010c5c74e0c543cb27ba6d90c5c3ca54083ca0bc8316253884222e88b222b43cb0c583ca2e6a32615a861a22e872f555a0c21fc461b73a8b9a974894e2548886184903a56d960e555a0ca534819e8528dae4b0914e16a83de1d6a4f23c881da4d7456b0c5a3260f2856a1cb8d3215a88ba22d884273a861a584887a556461b210825e17b861a536472f0c5a3268188b9a0b18ade887872e1e4894a3a0461b2e6955e0679f0e93c91a634d81da252a57515ac886974861a15a48879b28a45186e5d218694d6584955a220887b50f9f0e579461b254903a9749cea097861a3b194da2ad875e21e461b974a06273a8092097888622085ee34c9f021cb828e2ad861a4024887254903a9749cea0978b9a34188265609ee234c8bde3999f0e4a98eda9a6487b7c08d3115adcea09795be55095ba4c6913a1d794be34c8892585431715a9502)) (q (ReplayFast.packedGroup 6 0x4c8d3634e8f1e68043338e2809d0c5c6be74d42df1b49d3105cc09e159817202783328e2893105cc3ea02781728c982de8e2835a4ff42df027a3260b784ce0c58425133e38a86643eb02783ea05c44279b990862ad941a04443eb421a38d05cc2de0cc809e8e290867ea895a044895290a8d3604c863e241a37e14d81720dacd060bccd0a57842df0cc809e5ae906e8b7895a04486469c9a6e68e285662f89faa911a236511813214e85366b981ea63a42af4a39f6236e42ab07a9909040c4321e281020f8813266a994a43ca72a8c2858d044c2f225640db734995e11a9c21027c0da19193aa02780da191960a044946661886460b1a6b6253a326579884222e955a50f9611044c0da191895a02782de508959e58282ae56e80da0aa83a6191903a41e961285b9e8233d8e628d981121ce42df0ab809e4d4934e03682aa0e98646133895a9439ece21ea1f20da42af03686464ea809e0ab80da191923261842af02793520aa80da1918b9a2f988a621f886d0aac0da19193aa02780da0b795ba0aa86460ab946661842af55f942258287aa56e959e1ef866234ca1fe74c862655684268309ac10aac6464ea894e256960a210903a41e96127f592be48282ae0aaa326579943e55642af5828ede55f959e83691f646282ae9ad95e50b7c0da19193aa036864648c8be6027959e03686462559612535888e618809e836960a036864625596121da88a6556943e36b86265799d5604796e50a4cc3e3468ef299d409f134a21e03682de0e9864602794661348b822b7907a42282923afa2ee22888b213393da7c09f0e158a49282a928292642df134a21e036864602794668c9908a41e84d22e08ade02780da19193da0b785ee83b872e0fa867619083ae0ea92827c3a4f281ca49a1a543eb1b68c3e3bfa3922e08ade0faa4f27cca1521a5c75213046432e0864281ca07613145ef0b7908a41e84d22e0809e03686468189cea0b1887e0a2827e0aa894e7c0a492017856212385ee4259f3e1d945ef7c08b822b793d22928a3293c818a15381762f68d6a30f8efe26c82f9158d07a1348ade03686460628bae150a1724f487fa25144d3036864625680da191809e519a326422856203684d20e982de027864625385ee907a38292ea2427c3a0365b645ef1c7871214287461d0873e0249ed1158c4d203683a60b7809e19185ee15884b517bc94e0b18b9a42287561cf8712907a3820db97c9158c0da191894e210809e73a825e0aa84d209e8b9a21f82c641e93da4229f2640e82de34ca4f2135880a0769e0235d8d92926856217b991a5e3982d158d1fe58344d30368646256908a3b2907a40e8d3202780da191a326253884222d84d222089322db875e51297fe0ba9f0e65b44d34228eca41e903a34c8bde2e6a06273a82c60aa811609782a6158824a39c9c4212387663b684d280185ee4ae95e27ac8af9134d60e60d95e90b7c4d2027c09e90a80d9027c7760b780da0e9809e1338b822b7864642282923af86967c09f0e44093ae92680ca80d46972b783a61c3a3be0fa825292693ad133cb82133409f036864625680da0b783a61dd86464229ece027894e22f836b7c38949027c2de1dd887a03683a64229ece1918696253836a8909f0e80d9efe5b685d602785090dac3a60da8b66923487b4229f2603683a61918b9a9438aaa1a5887e09ea4f21ed805e13584ea5a642df03686460b789591a9d4b60d694010b7c776036864640e907a42286a6156887a222855a036864625394367c08b822b79f0e93c88ae19d87d280d82de98981d222a97528448a4e4f448af2e086da932a392712a46a2928a4e854854e17584c1222ceca34c894e50d888a220893252d940280e9561222cd3224c97e61efa2a521ec6a6422907a1dd80da21e915a2b78b9a21f86467c3a4f25dba492222827e01784d613a8a2e153985a844a10a91a89b22f682fa831488b7c08646846a3920ae8a4a293a562952487b2e6908a41e903a7c3a4f22fd8ab621e958255e956e2ea957121edf0e42280da191894e210907a40e8776222825e21e488b7c387764228eca34c8e722e6a4f21ed80da191a492253884221f907a40ea11a0ae9fb213591ae21e821a1b39a7504ddc4204d9b8121ecd32209887a56f46a7422907a1dd80da191888a1a9a1fe2539f0e21087a224783ae0ea88c68458d2a3348cd622b491f252a11271046432b783ea2c48676908a10a9898516190a3811a9c0da1918776222908a41e86962539f0e21094361a98c3e1aa89ed1a9c0da191908a1dd888a1a59f0e2539436210907a25283aa247803e1a989ef1e8829e18991ad252d0b634aa4be6ad488b422907a2e686967c38bf693c887e1658d4e0afa4921ed8116790888a09f805e0c788aa28b8c3a30f93dd22ac9b22d8a46a3c38e525f0488b35b82ca0a9477703686464ea8775221cd1a96e47f376f9bd91ddc7761fc80da0e986467c388862e082924eb97ba3348cda85384b1221c0da0e98646) (ReplayFast.packedGroup 6 0x4069b8e00d948a4b59d622129319011c65a011809e4ed4047011809f02780533138c321968051011c046141a25e4ec4047011805b19687b63138c324ef8ace366809e3884047315850630c865a3b087b631389660ab93be15e969e7b98046072a19e366891a406844614e9b8e7589cfe1f79399011cc561418c321968ec21ed8c4e31082ae4ef857a7ea90328678d9a92f93a2011844614ea0b9014cd9a4ef4047141934900dc65a1418036016805201193524d28e664cd465b0188d964ef42af1ed8c56317896630c969e7b98f1a0ab450714192d219683664c8465b34487b5153c54e018457b1ed896225a8a5d154cea23e745072e9985d111dc1e10bc09e01842d315480610adcdca5a741df3988fc65a24063018850607795363dd82b654b82d23b7963a5fc928689a8912367a281077c062077951e41e9471077c5060d894ae077953620888de54641df077842d0adcb9693c8061077c0620d894ae07782772e5a4f1077c50654b82d2077964254341df20a951215688665c6a1ca5ff40630778062543951e111a741077c50654981de867953658e8f76275874e54b41df018950e54981de230a5d1077d63a26694ae068850654d8f7607789d654b41df54d963a52b890a3f7908a1f2986e196951609d8b6a0ad81dd018c0624fe872e54d857a867a5dd018c72e54d8506018872e54d94ae0d898da547472f549872e2af96391cbc5063dd963a1ce93fa36d81a63f7899a3fe81aa3b794ae1cb952d1cecdb60698fde1ce963a2af8ffa3f7835a52b873a2cb8ee638f9e92545473b3dd85051cbc1a63f7872e547a3a63bb8da254695365458f8636d8ee679e8ffa4b095224539cce58794dd1cbcfde141963a2af899a41c95361a5c8663dd8e3d0b4d52a1a594ae1cb85060b48063636972a018951d0b4c72e7c08ab60af97b61418fb23c4915a1ce951e44e963a1418fde4be9536868a1f234082d2543473b1418fb23c491291cbd63a1cba6025d2472f141873a615872d1cecb8293c952651f95351cbd45e40f94511a5cb82141869658e95363dd89d693c95251a5c3629d2465b34c951d194c6121a586a5190c3624ba45ef53d94fa5409832542458f0d894c50f8c3824b241230488ade2e382c67e9412330f919a16383e2194865a17b858e04886420b18b8e2b797b21cb88ca195472f3e58f0a310a23e26b8b61196c5ee163865a048465345986b10f8cf0a0b18b8e2b783e117bc58e3c28c3e19082c62e3919a1cb865283d85ee841472f1638b8e3c2a699194de72841458f3c28c3e0b1919a10287621d9858e79c96b5163c12216384a2818458f30982c616381223658f0a7ba89ae338863a10287661d88c463108c3e30e919a194a46e1ac859601288fe1458f8a41a9025194cf0a0b1840a1d987623118c425ec87ea1358551163cf0a0b1840a1d98c3e2e3919a163a36291b8575163c65204841637609da27988e2a79441230b18b8e2b781623ba83ce8608121058cf0a30f82c62e3919a2b78d960588de24d9a46e0f8c3ce1d941631908ade2e382c63c28b6226b83ce8608d963118c4230e919a0f88556151816201797b289b82c62e38766850858d0f8cade2e382c63c28b6226b83ce3118c42466a28e1d9872e0f8873a09f84d51cec2c62b78b8e3c28b6226b8c463108b1629084d60958bda3f4a0410f8c18a1358a4e0f88b151cbcb8e0b18ade0f38f0a1d98762365854e1fa909615d46db1b69d727618dee76246db1b68e0e37e9d951b6e07e75d46a778e8e063879e551a5cdfe38a9e45198ce023869e55191d7da959970e64c46430b197b518fd546575889253045ef8c08765163e56a88e45630b1917a1d644d33429662400444b3ab84750f8c02e016824a70d42675bc855505ccd1a90341130ce91621aa40f76ed86de1b886be6df409f027856603d410370499d206994c903dc09e8e2844a163826603d903a134a63a4718b3a2d08b462e08b922568112254a6e69818b2a90a89e646c81326a9884250d81723a58eb60f8959a04095e10f8d48252992e252483e20cc8dae34299fa3399955134c09e8e28932112c0f640ea42a027a38a13480f640e91c62ce8b422d18b92044a6e6279844905cc1723fb444b04c844a86497321ee99b5134e44e02742e766786ca64a426703d809e13486460b9a38a40e910e5e785624f19faa34c829e04c82667a9458f02780f640e8801158c44a50742e7134863e027a38a15880f640ea63a58d96ba911833a14d81124f1829e1e482e66ed86a5158c09e03d903a3f88f8e435a5f23fb84d214d883244344d303d903a256417314d8171133e15645a44272f1a1827a643eb39787f10ccde9a88142f354ea14a5594173458a24903dc09e159833203d809e4219faa044a42a04c9aa634d82f268040f70278172812817202780f69b990862ad895a04489521848d06210926650d40f70cc809e05ca63a4219faa044a42a04c8d36341a22668080f6521417305c809e0cc90867eaa42a))) (q (q (ReplayFast.packedGroup 3 0xe085460e193067108fda19647570de838603d47434c187421d4c42e4c747430de8386710876e6eda54e1d0874f20a934d1d0c37a0e085463f691a51cee456018454715180611cbcc5a30d8ed21598ecd196cc5a30d856671a457b7249c9a3f69c9d141cf9e01844473098bb50abc0360e0a159027d09691b8e5a3fa405b367860d014c0363fb962a2e58f61011d59a56d9e7a583403700d98561ed40370148046315850630c865a3b08c4200d934a418805a34aa266799405b01491fa1ed40534ef8052011890a315850630c865a3b087b6259805a15e969e0ab852e14e8dce) (ReplayFast.packedGroup 2 0x40e872e93c932d1cbc3820de8d8a35d82d220a881e28e934e4fa9315015c37a01580320e182a61cb9bc11d0d35600d83820e18842201842e3168c5201580320138c361d0939621d841a4e047430e0838621088062149315196d3061d5865a0e1837a710a4b61d0a54e5f49309196c37a)) (q (ReplayFast.packedGroup 1 0x15d3061d48642015906a1d340570159305196d0be018464310b86424c740578878055190d3561d0865a190930618480562b78b827c0a21e) (ReplayFast.packedGroup 0 0x41f339a0dd036c0da1cb8452107472f671843e71c46431268d2d)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(3,55399466),(4,31730796684),(13,195),(17,6890454128575185016),(20,17626208528546),(21,92323),(22,6697079465909359),(24,172),(25,16455825729186),(26,16042568011849),(33,16449637535366),(39,8917888946759317),(40,31728421509),(45,20081804331524),(54,9018628735303721),(58,6977933679333511),(61,23933823029),(64,27694545935),(65,1894047872037425670),(68,9024610294655155),(72,17417087839897),(77,8597793087244341),(87,4510436548685929092),(88,9023585683333248),(89,586236700060180033775682700),(92,8776807457313416),(94,16455819682475),(100,4511882413062318259),(103,4512343255703081),(106,1182883747329690066463),(112,82240340939228669177295066320409220),(119,1740131924483876882522160),(120,5370335029676758565),(125,13075796267070),(150,12252776573075),(153,3356882552702965898),(155,3908425618299401),(157,127695),(160,4403020863482958982),(164,2328783481803304429737),(170,8172550771186184),(171,11770663865476),(173,31058660527),(178,41756302),(179,66975412),(180,31720032396),(183,6274928577899056),(185,6274106494315016),(187,55390856),(188,6888056916723957300),(190,8668986189621897),(197,3753269813584357936),(202,8248979201029771),(204,2365749414711899282082),(206,16861284100275),(207,4511987829414919854),(218,33338479145),(219,17694255864531),(221,5514626552736802325),(227,34280402591),(229,20080730591269),(230,39209685029),(231,17694792733395),(242,1215949011126436841467017),(244,28369841842),(246,158760206584344900804300262427298),(248,4367592539003116203),(250,17616115662901),(251,13706939178176551),(252,8773783801650841),(262,1144975072032787807147140),(263,16455818633895),(264,102993),(265,2338042953005917619350),(267,193),(269,4617889897395585065),(273,32138173614),(274,33476151477),(275,15966584522793),(280,8174890991505929),(281,4185192337487710217),(285,33484286660),(286,14539958844162615),(292,1173410818727240891962500),(307,9024616607605415),(308,310085563465345227899556360),(309,6837678436326022),(312,34425136853),(319,2309344500429298928772),(320,16386972546735),(321,66447547),(322,8599577370372740),(323,17067441975361),(329,44911245),(337,31721608356),(339,31721608332),(340,17419496942253),(344,6697837128666265),(346,4512334395232782),(348,4584082532642689198),(350,2337265899262943731748),(353,20493050336783),(354,20493318779947),(355,26885001281),(357,41759380),(358,28368791731),(361,520199608483264713217038),(379,4584397128786272296),(381,32122162831),(390,32796657811),(395,12956178770330153),(399,8950048045432895),(400,8213654969605287),(401,4186670233074835497),(403,33871718465),(404,8390129546745905),(406,67238555),(408,8390129526034481),(410,33871659573),(412,22588494409),(413,24199113355),(416,12599999410835),(419,8918370117568660),(421,1182883852882806342191),(422,1107140187307116556260484),(425,4295746327951757361),(432,3429009824908079669),(437,3429009824908079157),(438,8390129546780720),(442,28501420683),(443,6147208857128571930),(453,24200643124),(454,17411173078170),(457,26887661193),(462,46220940),(466,1071787896534284404744),(468,83520),(488,4584396713786637364),(496,13219136831541),(497,4369742690273796),(500,24199113351),(505,16380783058595),(509,14458252261035),(511,14458251208363),(512,34426156717),(515,557184369344325953931250820),(518,8985230941388858),(524,8601641914812469),(529,13219151830079),(533,14181998812687),(534,6768205737049151),(538,6132955483504174),(540,4565257106058198681),(543,29035410055),(545,17625666924713),(549,8812748686059679),(550,26267918565943),(551,8775502325964441),(564,34288006839),(569,8989227292389039),(584,16864638741129),(589,49897537),(604,22279759104525),(623,4620673727434933407),(625,34273579167),(629,8743779868233),(634,15833585258121),(637,16455271533199),(646,8776605868591748),(664,26267918556703),(668,2273154982782281526404),(670,14539958832373279),(677,14521590422153),(679,8810072412719),(682,7612630530339476),(684,34022483634),(690,8741766846063311),(694,7516410621380039706),(696,20493313527306),(700,14179605995032),(701,605581031159509433750084),(702,11971292036370964),(716,11759150178250254),(717,2310319824504650808),(719,16386434642598),(738,16937804199605),(746,1995009075275844591177),(747,14388857756324),(750,4582425151189889678),(751,4439156316484214410),(762,33461973640),(770,14179610992262),(771,26737658318351),(772,16860340898436),(774,26267918593134),(776,34274632863),(794,25543127694),(795,17416816527500),(796,43514104329),(801,17066901930553),(810,22350501565540),(816,4370366807968269),(817,12956661290930736),(841,2264093879967028693128),(851,41759368),(856,2273262576593196889238),(860,17211874989738),(866,4512341517171760),(867,2365785831087974996642),(873,16455824940206),(879,617715976588561605152034466),(880,11292397605),(881,34286171823),(904,34157469888),(911,1182883747329690074159),(937,2300987228685050135706),(943,60140213),(960,17557472763039),(966,8988677133917858),(970,13238136269230136),(971,34279874207),(983,8177091629847088),(991,1173606369277638640674),(992,33476143769),(998,4421844021378099852),(1002,8810072411183),(1013,16242136144517),(1022,1182883749945193304590),(1023,26267916730927),(1024,13449243297348667),(1025,6886012573481468463),(1032,8742730934877878),(1041,32935873173),(1043,8316386694486697),(1053,7613181493591705),(1056,4494291462894994586),(1064,26267918565935),(1067,501180365732280109110276),(1070,1182576869236331274254),(1072,5857215542374697988),(1076,43632040452),(1082,33349817000),(1083,17350658477780),(1087,14312746803721),(1099,14180012596877),(1105,17548074106521),(1108,4600052039899758233),(1116,15902835551367),(1117,26336625988143),(1119,6838848416464516),(1120,4457805617201508002),(1125,28501420679),(1128,33610372250),(1131,12255728003632),(1132,28501690008),(1134,4259608400108016808),(1135,17343126792244),(1146,17069318162056),(1147,4476740934333999),(1150,67215049),(1152,32126883471),(1155,34415650957),(1156,39220169237),(1157,22279762250253),(1160,7335878853892539431),(1161,33873294499),(1162,8178672192017060),(1163,22969371628079),(1165,50412696),(1170,32132127907),(1172,1182883851230311633439),(1179,2310319818867502617),(1181,6777925768231027255),(1188,16934037426823),(1195,12956661290934313),(1196,3501244512689536665),(1206,17350253193396),(1207,2995182450250107400),(1209,9023586201268232),(1211,12849793226790437),(1213,2310318582052708383),(1215,34291938975),(1219,8773508116862617),(1220,26267906507323),(1228,13080231231129),(1230,9681784869),(1238,17625666899609),(1244,16172745317004),(1250,43508599333),(1251,8950049662385215),(1252,2310319824103576078),(1264,11546532117254697),(1266,31319214733),(1269,25140472974),(1273,13449243308629559),(1274,17414266386079),(1275,17624191783473),(1290,3609646666627428361),(1291,34145393775),(1292,22556249461273),(1294,23393763886),(1295,8743633058863),(1297,16452052925583),(1301,3595685158734345),(1302,17135757513375),(1304,17350247147173),(1307,8951012538244672),(1309,17281662946454),(1311,8743634637337),(1314,50420785),(1317,27835850399),(1318,44849467951),(1319,33611423386),(1320,32677665966),(1356,3897525613549665942),(1364,20151478277669),(1373,2365785690349556040866),(1388,4421843539809621160),(1394,55617600),(1414,17208109773965),(1416,17626474051231),(1423,17546997218948),(1425,34273578143),(1426,8385994011237424),(1427,7612285319457925),(1428,7261198185168911),(1429,8530935482505890),(1430,8178673131803300),(1433,1201809744241421362492570),(1436,17205013863071),(1437,4582918421191884858),(1438,161299158589337616030753523531806),(1439,17479757234751),(1441,4512337623281199),(1443,16312200418959),(1444,6591939339440780),(1446,6380420520825484),(1447,62496454),(1448,3139213373390248259669),(1452,28635902614),(1456,8773783800074905),(1457,595813447149213152348541572),(1459,25030561125925),(1463,7330393577525801),(1466,7050091122668041),(1469,4295746193206367394),(1473,13767695735433),(1474,2236207381070050313370),(1476,11548799858412552),(1480,4620600470056557220),(1483,17135757508249),(1484,26887647849),(1485,4602343636215881378),(1486,8743633060399),(1489,3400229267951131860553),(1492,23659616392),(1493,26268053302831),(1495,31320001161),(1497,12527377613369),(1498,4512127327263090858),(1500,28639834772),(1501,3176313734648058376),(1502,2337916746660278786729),(1504,66450133),(1505,34290366111),(1506,1196994927547296446241442),(1508,1182883326766629026864),(1509,13449173369913911),(1513,8742591878228136),(1515,16930138057375),(1519,23659089976),(1521,4512341517173310),(1523,1173551092633128176708),(1524,33468270233),(1531,17344989535304),(1534,17350658451109),(1535,4477021452532792),(1536,4476532890031118),(1544,8812354114095),(1546,14596498856075),(1548,8743634637360),(1552,605636480077080977243177),(1561,17480565742655),(1562,17480565685791),(1570,8599510254410288),(1578,8390129547567212),(1579,16386429344305),(1581,34288006815),(1601,13357122403993),(1606,17070112436335),(1609,9716666117399565),(1624,64055971),(1628,605581067329868977434672),(1637,4401715048455888904),(1653,4618380412169231885),(1654,17480565746751),(1657,13238136266059289),(1666,4403826111322318856),(1673,7330050801161225),(1677,3753197116437044233),(1682,3753234426817955852),(1684,8388193303976969),(1691,21381067406),(1697,7612216468908690),(1704,17482446331456),(1711,4620287241837672972),(1724,2355461360612905913476),(1732,32004481231),(1758,4548369845209876628),(1760,32792193077),(1761,16454879893135),(1763,34274628767),(1767,26887663625),(1768,16455282543241),(1774,2430681990580751),(1777,13766481482372),(1778,32124524173),(1781,35981642253),(1783,6877729540621),(1794,34425138408),(1795,16452050296461),(1805,2272450765371596149892),(1808,32795871285),(1813,4582425770742852750),(1816,17625669029592),(1819,4294124130333912623),(1824,8317831813843536),(1832,28398357093950),(1839,8390129538368048),(1852,4512334934207001),(1857,6838367380127385),(1858,8315766725178936),(1873,1163494791869155569635972),(1897,615052229634093928970787972),(1902,14179603647621),(1904,33610374810),(1914,8390126317131832),(1916,8390129538357304),(1922,4295746327955415102),(1923,8883328695494835),(1924,4293701772895871019),(1927,34020880053),(1928,27963232271),(1929,20080727443981),(1932,2365478844541708590153),(1936,28367202948),(1951,34022452917),(1955,16455282546319),(1957,8601641915344548),(1962,8742593090333237),(1965,16455281761451),(1970,16248989638712),(1974,17626205096076),(1979,20491975284234),(1992,16860475116169),(1993,17350649801379),(1994,34426714797),(1996,17073763363525),(1998,34154043047),(2000,6556824359489701),(2001,64828052),(2006,17135758298265),(2016,17693851636392),(2021,8671741968469143),(2028,12806297577111),(2033,4494221511301360276),(2035,5005537571772936),(2036,33325903937),(2038,33327476801),(2045,16934037429895),(2047,3175539950116412425),(2048,4439754863669760167),(2052,5005819838226952),(2053,34154072750),(2055,33862776897),(2057,1903153657275994103854),(2059,3754115897466621061),(2060,28398357093902),(2063,28398222344751),(2065,17350251357876),(2068,40184968),(2069,34132786241),(2070,27690310721),(2071,14176646651416),(2072,48050824),(2080,8606195683887),(2084,27699225152),(2086,29041400896),(2089,3885349735819536011844),(2091,14539889844461070),(2092,13080359669822),(2093,64828040),(2099,17418828208780),(2100,13238136257932841),(2101,6168419049741956),(2112,17556546614959),(2113,7613590855297156),(2116,17350658477748),(2119,47222836),(2122,44118153),(2123,6881629464613),(2124,13238136269197849),(2126,33073468039),(2127,2273244561366020840496),(2129,2310319818867502606),(2136,27820364423),(2146,33871691387),(2147,17075374237876),(2149,13768087343169),(2154,14584800116789),(2155,33336409208),(2156,25144671897),(2161,17067023561758),(2164,17075375286452),(2167,9024341465474198),(2174,7261060746521737),(2179,586198478063903916389377156),(2180,8634008116998791),(2185,9023159384960553),(2187,55390868),(2188,17486887374030),(2189,9024756743525032),(2194,8601641915345572),(2202,122063),(2205,16105367754383),(2214,12112909062693),(2218,65131176),(2230,27295046827),(2248,8139638313653380),(2255,16860072462989),(2257,11980184308365),(2259,17693037657743),(2262,1201753501491362787572886),(2276,55937172),(2282,24607800974),(2287,6556824489765010),(2288,17548074373785),(2289,25146241683),(2293,6380489240038536),(2294,31998451342),(2295,17486880005263),(2296,47531668),(2302,4294124750164023974),(2304,34426714860),(2306,16860475116164),(2310,7614282086575795),(2311,17350658479828),(2313,4620287254185704040),(2315,2337916954190412073098),(2316,4511002735713009295),(2327,8388188859035697),(2331,16655125145237),(2332,16791891169940),(2333,17073757835401),(2334,4548261677395169445),(2335,33347719848),(2338,3429292609877126290),(2342,4475784486135107734),(2344,33347178659),(2346,3898511325723962502),(2348,16860475116173),(2352,11635914772585),(2354,64072340),(2355,13238136257932825),(2357,13238136269205545),(2358,4566279105339288226),(2359,7050091137651264),(2360,4439965969907002511),(2362,106649),(2363,106137),(2364,110799),(2365,17488635068569),(2366,17548074373782),(2368,12875151531693),(2369,20075361880580),(2370,20080193718788),(2371,24337789573),(2375,14588969297037),(2376,25923503821353),(2377,310057506400271821763545144),(2378,17419644021429),(2379,49903267),(2381,2338024973926263515810),(2383,4582425771275530903),(2384,14940098106510),(2386,1968078994472919180426),(2389,13238136261865001),(2390,4566277651749479556),(2395,5912387943877872681),(2398,8174887233425961),(2399,29046941829),(2400,4294757300037247023),(2401,28368792755),(2402,8917892577962636),(2403,34022746285),(2405,8742591207155380),(2410,10915890115400217),(2411,13449243309431870),(2413,9023160460546601),(2415,8883330574543013),(2417,10633248249760799),(2424,6556824359492775),(2425,20486200776207),(2427,12390349482628),(2428,66976500),(2434,8773783800074902),(2441,12803069782666),(2443,32931145365),(2444,9714466960714244),(2445,14179603651209),(2449,1965401985063853572),(2450,20493049026058),(2451,20493049026061),(2454,17411172293279),(2456,603190032627170207242472610),(2457,30657317508),(2458,2364792042576488179720),(2461,1192337413392952388069556),(2463,8775501788295826),(2466,25140474510),(2468,8174887778701360),(2471,8741762806133396),(2473,7496608258564),(2474,27694548623),(2476,33467740819),(2477,27022144150),(2479,13449173780693566),(2480,2199348791139014054414),(2483,12806297307797),(2484,32927468181),(2485,33460398227),(2487,4512232880379357354),(2491,22967089926670),(2493,1163698193149439382459524),(2494,34288004767),(2498,10463783487561),(2500,32805062809),(2507,17625670865109)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5dd4e031ae9c425109b8115ccace89a9f0215c4da36c09afe37e9af931cde1e1064a7787381b61fe49ab2708c7201c90c11e8c6fe91b47172b08ac65fb45ab7c38ac62b095d9071c9aa0718aa50d4c1ca55a42f34198d7d072c1ca1c542773b99795072ce0209d953a07295622e682f256099ee55f905e0d4a4f255c43537c38e7e55b982255e42f354e90525d592c2479a4f255c949a847427709da4ee55c427718d827656082f2159957a60ca11d0bce1b219342770158a75072c2760b586920d4956606582f207295722b085aa5609052214900236a92c24798ed684745ab1a49f5219342f30bc95824518e010bcc692559953a21282d609d8352065a1ce18d90520bc8dae4b0914e16a83de922427784788ea56088ce55988e254e884226d9052368957209d87a1368d5823e191768a141371868135288cc2a36846a740286a5218d00a288405341f805120cc6ba20c463f218863d41bcaba4f04b374128b35413e26e151476f1e7876d3bacab63ba503f3469659082c1fe082419f412819d40cc08a94144270e08425409d1b2015500b65880553f8e3e20154fdf0e18e4e1dc41c394381c10f6cc520f6496310b89612ead04a2ea4fd72198e3d215c8565514e770638e753e7c442653492b24a8f9e1eed40e1ee95cd3e7c92a53c412728981253d8cb768494f3b6e09c420a7824a8824f337c98055307d6ea50a48cb2328c1d3c8cf226829a193c8cfbe3f19a0d3c7c0c60ab486b1ec87ae5074863218886a5574e770ea8555218c86221994d9373c69e002820a3ba98f91a7cdce39d413720c81361a79c413bfc42e48d47572e687553becb1229b4eef0ec88151dbc76e5664eeb43fa011109ccce1094eab19f80611e6c79e1e6941d049ceaa80b81253aac0c685846d76258b611b0c6c21b54dff89fa62e9b546c737f8eaa7549d3e1b19bad3aaceaa3b186c66ec8de66ea4ec77538de67554eab7508de674e4dff37f8df23849bf277386c677d4dff77c8eaa1b19bee37f9bfd3aaddca37f9dd53a9c73e978412f26d812d3a0c7b640d445f11799890a8c03e0098b0a3b28ba60a8420b08281f26334dcf07f8dcd39dda3608b9ffd11fc46211f847270a4c077559cf61609cb9136c07a0519bd643290c67cb9f8679b8c061364acb3338aca374447f11f846139cc7be8404e5f09f805d0a4cc260a44e030d99401373d0fe68d81e66994dbf2418a6936edd9a75f8e0e7634db731f91a9290c71a20488ce89f46db57a8daa57646a72ce8ae629046531b6865238486a5368cc3a28a886d366d58a575940e55a9cf25694d9733c8771364d49e93c4d8f4af91121cd4a072388969018ca06018455315480610f8c3e201842670998061203c80e01844d71358061361cfd60184baf2eb8061360d7220184963258806135fdf2a0184d6f91c806135ad692018493324c8061247c91e01841c3070806134cd69a0184907241806134be2560184d2b59c806122fc8be0184d2746e8061344d5b20184d0f86f8061318d3720184c5f8708061315da4a0184c4f8338061200c80201848a72298061310e65a0184c378fe806130ce42e0184c0386d80612ffd04e0184be794080612f8e3d60184bb78838061192c64a0184bb37ab80612dfcd860184b67360806114fc53e018453714d80610eac3aa01843bb0ee806114cc532018453b14e806114bc52e018418f063806114ac52a018451b1468061148c522018451f147806113bc4ee01844f713d806113ac4ea01844fb13e8061062c18a01843a70e98061155c556018454b15280612d1cd9201843af0eb80610f0c3c201843bf0ef8061150c542018463b18e8061139c4e601844f313c80612d0d6a20184b2b96380612c4cd9601843330cc8061059c1660184aa305783051cdc85e1cd49e729788f62794a7723b9331297c2be593830621f827a8358a47448805d290c876288c8ba3d943ef7c583ed281c3a61c34427359877100dc036109433300d83310f8c0360f8480f00d880d059c03605944d700d84d506dc03606d49ef00d8dbd279c03641d49bf00d9d4525ac03645f496700d9fc5258c036769495b00d9c35255c0369bd495300d9575253c0364ac494b00d9709251c03626f43db00d83d90cac0360ca493300d9789247c0365de490b00d96c5070c036070490700d9655237c03674148c700d9081230c0363a948bf00d8d8d22ec03644148b700d918122cc03664148af00da4d922ac036803415f00d815d229c03699844ff00d84fd0a0c0360a048a300da535224c036952469b00d8699222c036349488300d928121ec0368d7487700da0bd21bc03681943b300d83b11fec0367ae47f300d9e991f2c0363aa456f00d856d1efc0363be47b700d90a5106c036106479700d9ebd1e4c0367a7478b00d9ec11ddc03635f477300d8c61017c036017476b87195991d8d54a80995551d7c0366bc47570ae830d1d3cc9a87647431d094f21dc95891d0c7961db94e91cbcba63d941931668191) (ReplayFast.packedGroup 6 0x21f80be6a887250f4cb120b4856229d8a3a2ad9f0a06382ee141862e200907e40e8f9610b8546466835246880560ec83d2042a13a1b5812235c8d9e1c9df0e2e6842e2c490e218480be34e967a38c95d64958a7a57146d72c482d20bb8506200907e40e8f96438854610ba6de98b9022106c0be6a89c510f4cb120b4818e15882ee141862e3e5919a015815e81442ef1588b120b4818e29d8a4e0bb862e4f482990bbcb120b4856229d8a4e15183d218e85667c38d36063818a2e682ee0bd812a01080d21b590aa2ca871232e92823e494767a5874610646d70bb8b120b4818e15183d218e9f0e04a80d20bd91a62e6856634d856229d818a98990e210b90963f4961a2d389be23e938e34e86d50bbd1a62e68b120b4856229d8a3a062a6260c382ee0b08bda1358fd240243d30f48f8e3e48b12438842e23f82d21518656158818e0628a7629387260e1909689184d610693d232e909a94784ae82d47272c482d21588a7629383d23e485461c981da063876228180560a9936a04890a929ddf0293aa51d281cb12438842e159904a7c382d21518656063818a4b78d2d0f4cb120b48546158872607690e210b88fe062a6260638b2a18b909693a961a0f487611c9cb124388105158cb1215190e20418b12091824a1c6824200f82d2151842e7c386da8ad85621c987632c490e210b938e23e856641282d2151880a02f946e5949b45158cb120b485461b690e210b9f0e091824a1c6876223f9236090827a814970615847631b6842e7c382421c9c63a1c9a05248d46db00f82ca40b82ca172a1cd18be55a0a64573151842e93a8572195880a51b84327919d2272596ce4909f2e4848a120e69bea793904678a457310b863a04c41077c38ace289a26a93c8572174a54102fdf0e10b818e3ec810602f923693b92e9041df0e18495e24d09fd24d1960e7f6933e2b18b9a93c991a57c899a04187622198a9e3f58d8a33e8cfe3df410710b861218ea1b228185ee676836a5e440bf7c386120638b120d981062e680be93c95ea57e93563408b76608955e18e8a0617b95a294899e9041df0e18492e24b3a26a15c85ce29d40bf7c3861206381822c48b9a0afa4ea93c8ab629380be60c973a2dd932e553863a86c831e28195ae7a18c865648e6285a40bf4c980be21088522199e8a25a954102fd5da1b686129af9ca24b090da49591e618b8e3253d863a20287620698a7e08d80be04189aa72152eb48d9fda8168b9a93a8ab68158baa16352e35049103505983250950272028042311a4a2409a6aa26c8f0e2e69c562ee8b62201938e44052df3ae840a0b19026220440b1848ea2195840a1d98f0a22b93421d688424d5932650f8761102c37e10288ad4b5c5161ef8ff5308c4f63658c21422e3c642252d310b908d4b2c07a7fb52c7174a3dd4accce67039b860b452a77c39bc546fc2ba0c151b326d9045365cc963f74d3b34e836293795cd193dc321b29d3511fcb4e365446746f864e1f0430b0b092920c24457115846511cc47e46c446789684664b79929119c47211950ab0a5a7120a94e27023815a42a466372f8e26198529b4a69e627968df2764529b4fb9d9e3798e12768528f7009c063799bf9167cac603f859d1f0c7c2574528330f8c2e449c7f22ca46871f286861c450cf41f90ce855912549ecd2232e52670958bd9221c88615b4b8b2e287711e3d4f21e39589223d5d6562888e53052333258879481d8aa62b987e379988547fce923ac877147dd01a20250b37c390b1471c28a2e3887d365cb4a2b98d95115e25a11b845546ed01693851b366da29a64a51ab46a8e0e37e9cad46adc923799c951e4dfde23a82d61e451833408b769494e5f2b7a5950a2c28a397517f10c865545ec3060b19fb145dc24688847ab1ef90351e6c2be94f477b1e695ce1ea940d1dbc76e573877a562516f01f8c7e7da516b2b38e7e20251674368235152c16e0568549458c2d2153863a9b4417705d9ef9048ceb23a481221dc515b2e9888544ece6235b4927249904944dc566412512b3438b1282251272e588860148e860cc504b4129126414960d449d04a57351237ea9f0a2b3a042838504b4129062575510f4439c7a1b49c45443c6f61b29dc5441cf862cd5103625989e37998990b7c6e60b74de3378809d307c37a0e08545116cc1e11650ff2b08ac65f5502b7a8902a35487bd279cb9a27950f33d29f31438d06a90050d70488ecd3ebcfd23eb50cf3bd9c090c7c2be0d185ca7ef41b30c781b20d140eb26b80e93e7db7a3b24c1f3079cd610f99cd307c4723e7445b71d9c16116992d120c5ae33c413304c8c1e002445711584826484f6b12b8f69430d98e3f09999417d4f2417950542fcd66354854542dcace38850ab031805d429c8ba1cb508b042805d421c48a1718655420cade7c390b2004507b0d0883941dcb4a2d38cf25bd507305f805d1abcbca2f18ae62ba881220588ce1ab43b716e83b5419e05e50950030a397713b5c482)) (q (ReplayFast.packedGroup 6 0x50487fa5ca885f20895a9216e6fa2f291b91fecf123ec87ef4b491a5195cd0a2b1a56d17bc65617b950a1ccd06a35f45ef10b94f21fb93f618d8b9a3fc87327c3a4f217b47ef10b836653c4733159865710b94f21958e7e54087fa0d889c652a4623188a0fd195c73210b865653c86360d894aa1a4842e53c950a53e836252a94ee4c483664b09f0e4fd91e653d85ee5cb922e538473310b90b5195c42e53c83664fd892e10b87fa54094f218d905e541882a0728b964bc87ee0d8a3c652a82be1cc88b2353a68a86c95320a180c6538865606d8c0a757a34e30147fb10b94ea54194f23c487861fe908e542885e5ffa21e53f47fb1fb842e1fe94aa53c972a0d993f51fec42e0d894f11fbc42e53b94f220895051eed19220e408f0238096155476310ba0911d1c9ae1058cf11c9cfde1e246db177854511dc71e11d8509198c2c27c640eb86380ea0a245970a780f515cc65283e8d35158c876429440b36e9e3e3849e490d5cfa240a434b19892990c9c7ae1df94790bbc2ba017429b0d9941102fc5422948545018c06241a8325018c42e0a680621c780bd041c42e19540bf6e08351018c29a2c482d20628546165863a10280622e6810683c81d5018cb12151859618e83263f480620bb829a0b4818e062842e02f9236041a1ce2028d720d5870d02fc0561028b12151859618e832640e80620b4818e062842e3ec907e48d80be0419f0e22aa1fa44b90fe0d284be15c8bca3258bee926440b0a6842e1b6840a03d8351102c5622c48546165863a0c9903a01882ee0b4842e3a892360638b1210b81061fe9f0e10293424ee936e4e5939e47b93a51b6c5622c480620b4842e0e1923606387f9158cb120b4818e0c98fd20a686da0e185611b6c70e3f4818e01585610d5ce4e0d5468f21a87b9165c29a3f8842e2c482d21518656018818e25a829a3f8842e0c98b120b48fd20639236158cb9a2a844cf3098c3e435432710b8d7e24983250d5c6b67d38eb631c43272c48fee0b491223ec8b120a680621338fe63fb865a35f82ee0b4818e151920e7eaa0e287691a63bf85620d5a07a4b18326165868e59f863a6e7991e683855264f468f10b87de59d456310b82d667644cf6f89c7e7448552786406301891a62c4806235f82d23fb91227ea829a483a0e210b913615185620b48fb20c985961b6868e3ec9c024a396ce133923a6e583ee10f843299a46db10b8fb27229cb236d8de648e9caa7e184ce3c59c226b783ee172917d1a3c6f21549e2e40c910a7e18f166db912e172a63673b80da0fb459772d9e6a1549c050c9c32674b456317388090c9dc266e69d1674a921231f831b3509f71018c2ee0a68b120b4854615885960188f8a23a870e8efa5860c696be1b64063165856240e82ee0a68b120b4854610b8fb241f81067c380be1b586da43f85722938bee1a387220b588e2195946e0188fe21c7873e1d184d63f48eb60c98d72228a18212b8cbe628983e61198ba6068c7e515468f0b485461b6a3bd165c2ee0a68b1210b92362e690e215d88f9158c2ee0a68b1215182d21588b1210b90e223f842e7c3863a06392362e6a105158c42e0d48b120b485460a682ee41a81061b6859603d9f4e3ce432735c804222890762cf87250bbc2ee3e5829a2c482d210b8fe21c3868a13583262048bca0c892367d18b9a0c2455355492110c9c29a0bb870e3e587ee3648b1215182d20a6850620082ee1a385523ad870e3f8868a13583261ae86d61588b3a200903a2c4842e3ec92364388bf631080be293865651b843262898ba60f8c7e85e472726b8b620388cf11b5c5ce47d45630bb829a1c387ee3e58b120b4961a7c38b1215188020bb855240e82d210b8fb243880be43f85710c9c7ee3f882c288b83060bfa212252810a03390929a78b3d0bbcf960a68b120b4818e01582ee00f8eee094a11a3e582ee0c98b120b48aea5af854610b86da48d42ef141842e0bb92362c482d201584d60a68b9a0b08305106c6f21b89c5d0bbcf960c88a410a6c2ee0a68b120b4854615880560639e424da82a60628b1210b90e25e0835293a91a641281062938a3a42a93ea42588b24719092106429b0bb85622c482d215186d6135818a06388aa0a685661c9429b18b829a14187124a08ebe24c91727a547272c490e210b904a1358b9a353a4ea0a388b221f9f0e04180ee3898ab6210a68a02f904a1c995e256d95fe5bb97de5fa8b6a134472741295ca53c95a657595c65708b6e13446d72c490e20bb85620b4818e151842e01083863148c5a402862e3ae8ea20af8d4e7c3810604a863a2819025102cb1243880bd0f4c84220188590bbc5622c482d206382ee141862e0f48a4e93a43d32c49f0a0b4818e15882ee141862e2e6880241f903a43885467c38a762ad83d288887061c68bca1b584d60dfa4a210291ea11592f1102cb120b485621358c4626c8c521c18e96063862e151842e0bd812a2d8863a1028f0d1b5cb9a200907e40e842e2c490e2) (ReplayFast.packedGroup 6 0x42b493b9029ab23f19a5624e9142464883a2ccc6e669f472b352855a24e921a1f79a3a1729a8d19bcd4a025914a43e823e7c883d66ac8c667f8423f44f915e1ae8b323f19ab21c0870a69c9a7e691823e1f8872a19b4b331ae9142464914a43e8d4a35e883a31e87e26ac870269c42df0b79d592b5c53629b499f267819d2afe6b60674aa309d8bf529edf0e266819d072c82a0724a772e4819d298d24e067469b13d84f21a64a432c492d1286ce7e0114a171b986be1b89e5e77390966fc4a0715fa31110edde610e9cdd1a3c7d6413442f10b868d0f4c42e0f447c310b87c11e6c42e1e6477b10b8779223c42e223476f10b876d1e3c42e1e349e710b9085249c42e24949c710b89e526fc42e412485710b88550d4c42e0d4492b10b892926cc42e366474310b874118fc42e18f49af10b9aa1269c42e4e3484710b8845253c42e676493310b9869240c42e61948ff10b9225119c42e11948fb10ba35923dc42e71548f310b8bb923ac42e57148e310b977d233c42e56248a310b940d227c42e574487310b95d521ac42e23d485f10b9545216c42e530481b10b89011fec42e23c478710b88f912ed94612e85ed1e0cb9e286476b2b790b11cdce7e41580450e4d10a0e4450f285819d070cbce3f9411f047819d011c0467f4850d011c04693b95f1011c50e0d880465558db2070850e93a9fd119fdf0e06741c3011955607081a69bb82772b5819d070c42e47992c214394d201195562b581c2412960e85282761da41bf06f833d0c8c3222338c15143c42e573436b10ba4f606fdf0e049404710b95ce0119fda7c381c1011c42e4d095ce19f87367f4850e237842e17b81be583904a01192c24989f0e10b95ce18d836a38c8d9e89a9919143c42e2e695ce06f9342297850d1cdcac22b195f2525819d19fc42e86b433f10b8e210b5c44e17b41bf10b95ce7f6a1b27f441332dda0d27bc906d049c42e067873239f81c257495ce4158132551812660895c5049c42e07082d650381321cc95d239f95ce41581be0678ac603e8a262b3812619f99f240690120cf42d710b81c204c95461cc95d239f95ce0678b9a820a09904cc42e070931e23b88b210b81c25038f2e57187325748e7e573905606794324739296933958a0e3842e07087325748e7e5739056067940e3cb95c650c91ce4a5a4ce56282d62aea4fa04c467f67287da66841c3070906206f88221cd8732567a01e23a82d619f473710b87321cd81c23b8878606f819e2dd87d61198d02462929647383665088b9a1df934e2668faa41b955a45485ed1dfe4f257d473720881bd1abd1da47392625d1462367387de65d435774987e277441bf06f92fe18841bf188835606f972a80746230d581be56e906a46986210d5c42e20681be163842e57483563c0458f10b95a506fc42e16395a616381be0b588ea0d9940a19fcb9a4699fbe2168c69188c36650241bf1638e7e56d819e56181be55083665028b9a4169822187e4f256b41bf1638e7e56d87863b89316416819e2dd88ee3cb95ae2af899a0d9940a7ef8c6a8738bd206f863634099724608d7625b84d629a458f1a49b8e139858e5ca943a62d858e187819e0708b76416972a3678d02331925e482836649d9405163c42e39f95ce10b97863fd8d9e81a903a5ca819e163855a503948a2b18d0238c925e1a4920a6799589163c42e6e384e6551456b03f85ed0d7c45617b429b84d92b1070ce7e070829a20895b50acc63a17b429b5ca9fd1070ce7e582906a4699fd1067c19e1e095ea0d983625048e7e67b95e21fe95e5067c35e10b87820a6819e56a95de3e188522db881e0d4836650482b2070858d0acd05217b973261041c310b82b22e6819e4c98ff22798d4e2538682070429b0ac878215a919a0a6456b06795aa1e0881e072435f0ac8566578419f15a842e06787820d482b215995e21e78ede3e5a4ea2ad835e53186920c8a1b21449a6e563954a0658dae3ff98024af92c21329112479871a1ab865e90c87362cc95d9067c7820a6878223fa1b25528692563832269ba3c64c982b23fc85662e6a4ea578a3de1e1819e36b85ee94381b662488710acc42e238878257982b221a94123e0882a0d4456b21a94110acc8e21e095e621782b2504856a227869255294c62988dae20a92c2072914e19f9f5a0f7a5c515ac42e1e082b250495e62288ff25638932552862217b856a1df81964948bba53146231e0893255288a2579958e22692c249888e20ac9412865885e8f18b964c9a50e21f83a601784f293c818a60a95da0b48ab635d862124cc2b2504885e86c88ff531835f0d887810acc78257795e6217882a072835e531869256382b219788fe55288d72358c0123fc89a4af91124ae9eb20ac865e2dc8bde96a8b4217b48e3579878257883621fe48a34148781217c78221795e521ac3661e042b726982b5014cea240280510d7c35e1e0c42e5704357236906a438a5f232883550acc89a1e082b236347fb5318366))) (q (q (ReplayFast.packedGroup 6 0xe9a47d0ddc7be0dd420308083661634203163940a08095be39f893a0d8836a52f42035028b9a080861d1fbc0ce04a4203502893a04990423fc931636a820296b884222c8b41080c2023b995862c98aa22668daa2b187ee01192be4b092b6479906e29f922e17b81a2550945a52f420336a940a2a88ac61fb804624e81264108f763fc93163068ffa4b0820206881a649894be5508e325cb8d0a16385ee20a89c51fbd40a24e8ff23c487ed24ed40a2e68bf609d940a2e6919e56f85660118bf624e8ace56b4aa35028b9a2a849c72719565278d2922d8812a2784abb2668aba2dd97cd2d0c93252f417f13a817d2cfccae2644aaf2688a0d267c99e2ab49ef27b897e2c54aa72678aa51a6c7ea1a64b3b0e092d51e4c37e1e4486f0a1886d11ccd5a11c456340285612cccc226e34ad31ae8f392a6c80236040bb16b80b9133c4ce8444a8f0a1833129ece4a3eb4a233148a211d7e52e1d747c32c4a58919ac66a1f04a5f392923126dcb12299412b26d8129264c9b62644a1f26d8d35067ca1e0674a0f283819d27cc9f2067497f25f819d261c98606749fb27e819d278c9e206749df277819d291cd1e0674983260819d282cd160674a03280819d27fc9fe067410f043819d046c11a06749ef2e1819d268c9a206749e72e7819d257c0561dc41df3ef81dd0f6cc4a0f64167307816524ecaba2ea43770df8375230cace6c488c122fc8be900490b139881523bd0ce79f8055237ce62399a5f2049489f6a499d66d243130c498d607c99010c4c1fe0859a31098db3e6a281e667242132d78b5a0c441fb098889e07e821268c489f63581ee64047771fc87751eec7ba59247771dd8fe908bd99e08b9da909bd9327329d0277b826e69e48533878dee755480f77c8ec637c8e1277d47cb6a0820e66f42af15382ae5d4421b089821a63747bb089821a639441b10687ba1b79b891eec41a6f3477f1bd9e3d1c5d1aa1109ce23799ce51bec43a72346832f0876a296446b36c94c9114c46a7068452717446b11a843e73244d334285ed120d07e0f944231088ac6067431316e84810a1c37a0e0806106de1226614127227a01e04984662e683121df4127049955a2278362535934e0a1972a144a68a58488420c495f606d86f90c4c89e0d894d61a4959e5ca96123b99052049955a40192c24799f0e48b819d0a1c126556889e0d894d62e6934e0c491461a0857683d96120a1a18a41484d23bd890a1c595f629e8fd5134c89e0d8836a5354313049889e0d894d64d3836a39f886a22c412722783625358b9a4d3a1b256e831217b9f0e067812603f961221490521ee88de5679e7a4af920a83480463e096022da8bf693c8ab613495f51eec89e0d894d686c84650c4c89e0d894d686c934e2e68a5e11941b70afa6b20c48a9a02481b51cad06228646870fe863a0e9857e229903e1a146fb01192d250f91fa067466f2b4819d199c63a317457f13b857d152c63a307808e12a8a0a81e8556151854a3898a9613b84e6178896a8ab8a8e199a626092827a586974e0be82ce394887688646670aea119197cba2067460f1f288ba2e245f794b880d15fcb7e15144733558c4a5da8471131cef64b444733128c5230e8776119446313b8545117c4c617b83f711c8ed6118845e64d42d712d82d50f9cd0201143bb04590890ddc5d627b437323b860d0b2cd0601142636609a5e0799b0908fc09225040c3155968e15040bb176975102dc2be0b28a4502ac6f602d40737c090b1008c51a14c9a5602e9a3a05385366aa83ba7e49a9631f895e35283720dd9a4e08f857e030921a44f9f7a7c483f6637893a01c802e02a802269182621be86ce25d9ab269c80fe89f87220f943f714c8376693823e0ee9f2219740bb14c85366aa851a695837669381061ca80ba19b98dd02ec5f614c83ba7e481061749aae1469a5614d9aaa35283766939a962578c7e1ca914a4888e3a332913e7de855a08f893a02e802e0fd86b21999a7117dc5320ee9f92041851a69585366aa8d4a0dd9a4e6a58c7e1ca914a43e85ca35e8fb23f18b310eec5320ee8376693458b1f587b90eec6ba08fc10614c83ba1469a5614d9aaa08f87290eec53214d9aaa1469a56041872a450858a464883a3f183ba6ac458b146853269585366aa872a44f9f7a15687d61f787e26a39a727d0872217285ce68e9aae0308cca0fd43bb14c9f222ce98dd0ddc5321469a5614d9aaa2cf9a8e1f7858a45091920dd9a7217d89e620e83ba3ec8fc65598b3391e9ab117dc5f6197cb326ac45f79b49a461b89a7d0dddaaa6959a8e1f7865e0dd880655986be69f43771f886ba162913e450915e464883a3f19ab21c29a7e0dd9a45162c58a1619aae17d9a39279c5321469a5614d9aaa3049ab23f18b3e6a387de20e91867e1858a2799aad2cfc5be0414b3b69f845217b493b04185327e49a9601c895e0f58c2e1469a560dc85366aa8d4a156893a1f587de1f89a8e69c85ca16f86b268e9a4e08e814e) (ReplayFast.packedGroup 6 0x146812244a8b1229a8a2a84383aa04480ea32c80561cc8bee5d4821a2b28aa5086c21a9a441230ea803614980ea32c851a0d48e620278ab62c4896e0b782762648b1a2c080462dd87322b389be34081220c0877a3ca929647389da27280fa26694150c0cb120c041232c6851a0d480565d786c60d58d661de81221db430383c83020ae82ad0b7c0ea46c82750a2c65e2e3899103acb123fb8b2a3dc8506080a5f209d8ace41f80460d480a3207829500dc09e2c4806209d803603aa09e028828a0eb899231385320d48b2a3dc8b123fba5f22b3907e011829618d879e0b7429721c89d623a428b2c480ea8278b2a3e48506080a5f20278ace0d740eb09d806202780ea9b4a4b27c89f9244a811b17b8d0a0d4907e0bf8a1e10b835503ac06232c803609d809e2c480560ea89921598e5e874a18e1fc8d0e1cc8ace8948dd20d4848203a8532046961903ac7320188b121538a6a18e84a22f4942e1c680e9046d1761b140372e082760188b1200d850697c8fee3d48a4e7e4854e18e84a21298ace2028352120942e03aca161f240372c4811a2b78276018809e0158cb23a4a40a3a782960d483d20628a4e14c8b160a2810a0b0803603a834a860a25103acfd2015828a2c4811a3a780629028e922b7840e10191fe03a86610d2c0620a5805602782762c4811a90283520f4818a14c8a4e2c5828a04284c103acf0e40583d900dc2c22c480563438a8e00d83ce03a834a3379ff50f4ce9e0188b12153863a12884a60f48d7e7b689be46c83e90f4ce9e0118d022c4811a3f4830e0b082be0b18eee0f487fa1db9dd90a5c0622c4811a9028e9e09d809e0d480461de82962c58a4e15384a634083576f486ce76b42972c4811a97b829609083523a7877a19d87d20118276018a40a15b8b0e2b78d020d5a08a153916277084a60759b2e66d81e669f435709d809e015871a08080460188cb23408732288961a26f8a7a00d835515bc7d29c2443709082a50d7c3522c4806202885ee0f59f9218c8c2631b8dd214c881e26b9e1273e433b35f8b12070865a3b3a18e325a24e31b9ec61478349064c056094888289f41132c49081027cb12015873209d8ace02792821418b2a3788fee1aca4ca41f8bee120802e0d48192313899242c8c9a04441930d486b2094802e00f8f921aa859a0808de20648c26374917a20c877a14c8c9e20341930d480561dd80363c28b62338811214c85769c2881e8a480fa22841136509bf61bc9ca5027c732015809e40e89be2008d0e0448b963a6859a7d387f23bd8252656409f09d87322c480560648ade2e097823ac835e080809e0ce9f4e95fa39200f82560948a3228891a20d480460488a7a00d8d029c29a0203e881e228435f06497822e08ade3988ace1cc8f9665480460d7a392092a62e1a4843601884e61fa880a50b810218f81da6d14437015a21690291c618b435f20082761208ace1cc8ab62c4896e2938a3282987fe49780621539f92184863a50b8e31064ce4e09d819232b89923b3802e41f88027d341932c4819265a907e20081127b688ee92c4193018835e28a8f9213d81910d7c0623938ace09d87322c484368638d96374856e44a855682284820d784e61fa942e225863e785435f3658e4e1929f4e145803e00b863a16b812a0d7456f2c48a3a14792060d287fe3f492667d3443739380621928b120158b9641f856e20081127b688867d38516063851e17b803e104812a10d469f2368c01164c592894411b885a1ea0b4410f046810d136c51e14c80610c4c312049439318e83a615f8d6e3a3896621d92290c4c73624941673098c2e2d1816508ae352183421f236875d082c97e4f4410f043805d081c692080417f2ba8bc22f2817e01741ff2ff820107ccbe6080406f01b81fe14e820607c821608a8b2664441ff0818ac22ad8ac6267820a01b81f26c781fe08a98f9082c63618988e107fce0637b9b1a2469af607fa2f66b8858255341ff2809b0e10c84aa08241f301b81f23818dee37e9b1614e9b5d07cc06e6d88e2a3839b1e14e9b6901bc2062ad806e07c81fe69082226c78106128843212b9ada6d88e0e31d9b6a6f7852236841ff01b81f23818dee37e81fe6d79b1a085c4ae04141ff37e8e062ad8ac601b81f207f81060879a2907fc43207f9b1628084aa6c3820b4ce9ac907fc43212584a214884ae3689ad668e84da6bb406f2ad821607f869e694810637b8dfa10c9a3e68e852214d849a6899a1e68b9a2201b86de0fb839107ccb4237b8dfa2d781f208298e26378106148853612684320c498c26349ffa6314b5f37e8dee3ba98fa62f990e6428106148853612684320c498ee63c84db16084d92d0d8e607c99112c9cdee643431363281f263d42630c48261107c63a369841e5134aaf74387e276d419f268819d13fc0a613f4aa789a82768948cd633489562ef4aa3333806929fc5462958541271ca762fd427b09e91bd24ece8a2c38dbd22cca0a2ab461f2898aa5163c57e)) (q (ReplayFast.packedGroup 6 0x41425b670817a66e8e166718fc633382d20ed900e3fa812505ed80a05e996614e8536634992a01e80aa4469f666f5420b63f99663c599bd071c4a604141931f79a25048c3ae04140d703581cd03ac0ea69e411329d8b8226440a3309818e0f585ee18c80a215181123338ce61134113044809e04983521948a0a335846620a8ac67fc84e6217a58223a411302781260d4a1120118e6a36e9d7e3358cce20a8121028c352309818e0f58c3e027810602881124b4a1123718831044c18e02885ee0d48c260f58ef20448a0a3358f4a6e0859e0be8e01044cef2063810617b809e049835230983d630f811227988b225fa675044cd0a2b180fe78d9c8e629800a3f186f204a9e3e6f982a24a440a304185ee0278c2630f80a23bc81120648ed22e58f59064cef29cb41132828ac603f800a19c8ba62fc40a317b81260d4a112011905639a87a6781409f00d809e0d48046028822e04481923d7820a09681c5082cb12011850636e820239b881e08295c9096cb1200d81120648652338809e01180a208b8f5e863897e27b8b0a28341c72c48036044819219480a201581c6095d28297ca0161dd41c700d809e0118112028822e0648f5e2c4805607191fe25fa04d071cb1200d81120648652028809e8748732375419304480a202780460d480362c4805604184da10c8efa26d9fa28398a2a28ba09e32b81920e280b2146848a12881c68638ece65a8dda1c98e4625682021db8aae7428dee09b41c73be897e1f08d022b19de61b89be5064cb1200d84da26da09e3be811202780460d48192863897e1f08d022b19c8e1bc9be5064c0361368efa2c489b68278cae28a83523f781922b191b26ef41932c4803613689b68278a2a01591fe0288efa32b8fde041835203d8b1e0a782422af4113028835200d8b12015811206484da1298efa26da0e60188c9a2f08a2a28ba09e14581c6291897e26189de3f7894a03d8e4610d8a71071cac646c8419064c112028822e0d480362c482560648a463338ac60c58119064c3520448192028822e09591ae0eb80362c4868239d809e01591261fc81c687482a61ba824612496be1db8dda046425704481920eb809e00d80560958ac629191260719969095c192028822e0d4809e00d8056752877a1db86e675f996a13381c5064cb120448e76028822e0d4809e00d855619f818a2b18c3261e864e70c8c9639381921bca2523b3a1822c29ba508bc636189885d071cb1247f9f328134113028809e011835200d8b1217b8106349a47e1e98112062a3461458c322009f82046411300d8b123be9f9215540a302780362c480a218e84da3be89b682781122c4803602884da02780460d4863a17b8efa7e48062139820216b9fa2341881e1d886f9028c09e011835200d8b1201581c62caa1da02882b6449898232d8c9a3408ac61df9c8d028c0362c48b2a027a5f28768f7214182020159282011835208b80a220787620a5840a082a1a9028cc9a1dd80a2291422f0d49f9220c41c702780460d480362c481c617b8d1218c87a634184e6080822e0958c9648f8119095dd72207876108bca2615c8dca17a81ae3d7861d071c09e011835200d8b120158e7608b877a1db879e8f084ce0b183fa0968a267e881c6296818a1358cae2ba886e095895a1d68b5685f425b21c809e01180362c4805623a825a28aa1d2296897e25b8ab9096cdd21948c9622d8d961d9422f2c4809e011803608b8a5a2898a2a096811a1cc9811096cb128768d0e40e8a5a2898e621948d9e19f8d023d78f2a18d92864a586ae23a422f2c480367b28b1239d8cf60278cae397896e39880460d480362c480560468a5e3338d0e8949f3240e89fa28089de8748ece3ca8fde391928a2d89eb210d91ae18d822e5728b6e1b38afd046ddea2148119048d69e1d8411b9179d49044d7a6287897d03ad9b20799b29027e01a00dc03603a811204885267e4912a7c8a6d2027811a09d412304485ee0d480ea39880362c4825a011812240e8ace0b7855604184e60808ab61e9a4d64a592624ab87320af42df03a811217b825a01183521e98e62048903a935929644c8d0618c8036027851e09d80fe28784861b29d390afc81e26b425b0c080ea0278b120bc8e9e2ac8e9a41f88023438a8e2f18ace0a78ba646586ea0d4935a0d29c628779f5a71482be090879a0bd894e37a81d2888889d044c25a04481232b38d0e3e38bc603a80368878339044c1120d4809e0b7863a048434b0d29c4e1af9c650d2c6de1b29db1048c7322b381210c0c35202780f50b7c0ea044809e2c4855639d818a28e8fd20d4805603d9e422f69176471a5ed096d07e03a8e9a0278ab23a781120d48a8e4568595048d42e2029c51044c036149812244a907e03a81125d78b1200d85260488a6a2898bd244aa10e0ea8cb20d4809e096877a09d84829c287d20d5425b015810a017825a09fa18e3b389ea39182f9044c27600d8526048912a41f8036149812244a848200d8526) (ReplayFast.packedGroup 6 0x19f4157066817666ea64a001801a055419b0228cae07b992a00d86ba1bc9e0e2c39915055d19243d808a132817607b82d220b836609a991609287062c3a221054c08a05d99ba07b992a320999e0b987e299280060e8911643d919220b836698c991646c867d022c17666e84ca07b82d206099ae06b992a0228c8205e8612603999e0b987e240ca12e44291164468ac67e1919279d81e2992883a25e815206681563ee8ada437823506bc1ee64a99ae022817666e8c8200d82221ae870640ca12e645910a4468ac61549f8679d99b23f0897a6718aee0af99b60a88de612f99be0a698fe05381ae99242bf3d29ef5088ce4e66b817666e81ee64a8c8235280360888c9639e8ed23d28aee671938a3f08ca9088d9ae05d81ee66e99b608882a366d992a05e810637999be17185d265284566ee98fd088c1ee64a817666e803605e843218e8dc22bb8de67838eca39fa01666f41ef05d99ba05e803607b99ae02c82225fe8c1251884a618e897e66d8ac637999b245a99bd088c1ee66b817666e817a14c98d232c837a35284ca00d999e1f89f5e08099161c28b0e96f8f9a30f878907bc17666e817a14c98d2051803601f90d27d292164318aee7e19462088a64905dc17a14d817a05d8522659417764a817a14e98d201e814605d999e0b987e26f590ca4319f2e7e19eee0e8417764a8ca205d8fde07b992a66d8c7605e853a63484ca6f59bde43184321159f860418ce6170820905dce4e0e1817a14e98d205184ca328803630e8d3e35499be05d994a0a899b637e99b20af910a7e184de0828f6e1f585c27e399a90afcd5630e812601e92ca942843234286ba20a81067ed8472239866e26b42a3328817a0a89f7505dcd5266f817a14e98d205181750a8cf4a254892667141ef05e992a14e98d205184ca32880aa3f799be336994a05ddbd646d8ae100dc17a3ec803666d817614885363288fda2d9853a659992a67198d237d807a66f81ee3f78ce6652845612f92ca041910a1748c0e63f41ef64a999e0b987e2407a50905dc17a66e817614c851a6349966352809e1c0870a6679f5e645417705d806106bc17a60287d61f787e266a999e1b5901a173886a2a28bee906417766e803666d817638299c505dd80a3f481760e0803666d817a3798e0e66f99b235985ba145810612f9ede3398a8222b87fe0b9835100dcc9605e81ee06b80360a8852229485362d9996663480aa05199be0af91867e18ae2082909e65242bf64a8fb220d883e1f582e61bc909664542a367190e23f992e626f8d5e3e38cce014895d00dc1ae07b8f4a3f6906a66e80362879f8219b89ae66f403706b81ee3ec817a10c84a664a8c8285e86ba00d41af07b8c9605e980a06b82320a88f4a3f68fd28948a1e30e8cce3368432129863a24599be65299aa0af8176147851663481ea1fd942e2a198fd0afd92a65982d20fb8a4e442839a66b42a324f99c508ccf8a41a8e7e16441af07b817a19b81ae438906a39fa23614885367dd841e67188be18e996665299be41885824de41af07b89f2325823206b99c626f80523a18a0a015833106bc17a04181ee27c99ae3258fb23d28fda7e081ae43a99ba66f8cda3508c7e245994a33099aa63485b2172a33e65998fe082992a44f808a7c4a6467aa897508cd9ae05e8432129933a64a41ef66c8ac6271417b65f817a07b99be08c8df266e423308c99b229497bd08cc23265f429f66c99b666b89ba143417b117817a14f97bd05ed9b605e997d09bc3362458859096c7d61f787e266a999e17c8ea505ece1266e40ab64a9966333829e07b82a236599c205e825a09b98fe15685ce66a87de979913e7cb903202a99ae01e8a4e634417b05e81ed0add11a4479f6643e9bd6634853a66e8fc65b342a365981ee66787e20808806173927209b99b22b18a61073d92a66e8c8207b8cce6029bca0ed8d6616e9ed6634807a0a783a2445911a4649e760a898fe2a4920205b99b21f58e1620e99c63f190162b199c225c8b3266b81ce27e9ff50a8c1ee6f298d201e99ba32083a24469f6604f81850a7d92a1bd82e636599c109bc25a63f992a07b8cce60299660a782d23248d52190994a0a8826e7fa42a364a86ba1bd82e62578e4e670429f07b8a4e66b810610c849a6ee9949096c1ee333944642785d22a49e8e4b196466e38da652899660b4820240b87e200f86b666742231f8999d07bc22207b997e29499ba38699c618c822e17b825a32783a602784660498fc66708f4a39e869e4b4425b02f85de12c422307b997e66c8e1e66e853e64a8a5618c8ac64ce99ad07bd97e634822266e854e07b8e1e66c41ef3339b8607b98fd088d8d23338d52088829e63f8a927a38dda65980be29285fa05199ae096807e7d5429f65f81ee634422365f98d208899b1096d9aa27d852a659855e1f783c505ed9b2670825a64a86f605e425b4f281c663485d27f3417b670817a66e8fc664a825a6f299665b392424bb9f2e1568a1209bc432)))) (q (q (q (ReplayFast.packedGroup 6 0x2191c24ad91ce476925e4a58e32367942e39f80462dd8f2a3c98ee2051814a080882204e414b0e084f223483ba5d988cd051c35211988d21db4143049896e02c83122928a4e28c8ace01c82d20438fc63408de60118e7e202814646c8b3e0508ade0d484661ff80f5051ce7e2e59b724a8896204041433ab8b3d043c10e3428d0217b804618e8e7e50b880a6ae81ea0839b6a681813f05ba2c5043c6122ad8e36495926a47691d202180ee03f80fa17b863a043813b217949a23a410f1328ab602a8d4e076810224b9b3102cc0722eb40ab18d8af250593fe266982206980461698e7e219942501cc96e0059f9202780aa01c8ab602c8a4a2938ace037c1260d4846620a88a223a8b7a03e899a27391c2476949a199885d02cc27601c40ab19fa4ea32d80b2264801602a9f920d4828a2928a4e0378b0e2b38e7e0de8bfa15da6d622482fe3d28dfe12886c615384ea20240df0de936609f91c621f80de12884aa15384fa21840df82d82ae129872d02ac0160278cb602c828a7e4876a93a8a322fe92d20b38bda21f837a0ec8465022c8721eb9425006c32623a401719f8cb600683a625b801633d806a2878cd63338e7e5a7892617b8ac618c80fe02192b64978e32419836626b401732d80b2264808a3ab8702006801608083a619c80aa134856a000892a66240ab19c851a17b8d0a03f99a61f89975022ccb602c8992006801608083a693286fe17b8d0a18c867203f99a666287e21469975021c9d22c889d9006c01a32d80b20e9867e264812a0b096b1020dd8601ecfc6763401b0e985ee32d80b20a2801a7c7867e26480fe3e0800201180371ec878d006c28e42c4017005a3c6006876a6548cb602c828a0de805e0b0830e04396b2264401701e803600683a619f85ee18c80b232d89922b180fe34280166628a4a287998e94a8eae665812501ec03600683a617b810634a867e03f800224b803b216835a22840370e9a129007c8ba1ef92d1006c67e00683a617b801e03f8001007c37a3e98cb602c8992006803a21e83a62878bd63e58fa23ab88c224985ee342803604980fe2b186320078a4a01d8106235892e21c885a4bd88e901dd996663403b0e98f963e88bd624985ee342837a00e92d22e588c63ab8f6500ec3a617b80fe68040371c086fe932401b0e98cb602c899217b837a1e58f963e8876a2498d0a19c812a3e08b8e28780464b492928899dfe3c28c86233400305e8006670801a14d851a14c99ba65998d231e8fc6352814645b99ae00e999e00d800201d991635e86fe48e9f927c59f8610c84a6122a64e66d994a1f59fc21c8a6cd00ecfc61b487e220e8342993403705e801a14c98d214d99ba146996600199c23f18c7a7db401b00199c264a86f6322817a00699ba3f1803666f8d4200e996614798d201e9f720e8403b00699ba00d99be37b99b200199c264a86f605e84ca0b48a4e66b82b640c403700199c264a817a00d99aa173810610c8a1200e82b6659403b05e803666a85ce041801a66e81ce66d84be3829f3a40699c500dc006670801a66e8fc664a86f6322817a00d810610c8a1285e9116464883a1f587de213884a65981ce377920212f803a00a9f3a1e494b100dc0066708fc605e85ba174996663f87de41e8585006c17a148996664a800667086f6322853a634807a0ad83a1001c08a1f58006659817a146992a02199161bc80824469f6644590f614798d201e817666e8036061801a04f992663f8aee16d920289d99be4b68dea379870e67182be66d408b02091164648006659817a146992a02199161bc882e4469f6643d851e634807a061801a0d98269021c0824469f664429156001996605e851a64a851e634807a0e08036602808632b80ae2c391b2022999e0b9818604e801a04f98fe02a87d613d867a38e8ec20f889e622e89a2282819e7fd895619b81d102ac006659817a14798d2146992a01e80824469f66021818604f98fe16d813a00d8b0e05d80de66e408709780824469e767d99116464910a4558006659817a146992a14798d201e817666e8036398980660399ae25c92160618aee04e801a052814204f98fe16d8086022999e0b980aa1f580df480851666fa41e37a8de66718f4a66d40ab19e883a3908fca1bb8af9022c7067834087001996605e851e634851a64a807a020911a7d98176061813e63f99ba3098c9666d829e3799b8666f4083001996605e851a64a851e634807a05d99ba320921278983a264584320b990961398105001c17666e803613281ee64a82d2022800644f9f2e48499162c38a4e66c8dee3858e0e66f99c666d8f4a90780a9001c15207b817666e84ca001911602081960538a06161820a992994a66a808609687d61cf803e1c1a3bd001c19a05d99ba07b992a32092120e8991600190961f5a649020c4ca05d81ee0b498fe056819a393838602280a664a980a43d81561f587de42599aa645808206b8aee2c0827208e86b601780de90641af0298b3e) (ReplayFast.packedGroup 6 0x2ec0ba12e412f155854e0e9812d06ac92e75341a781186a5061c21e236a1e5058c69a25640f73d583c901cc0722b540eb208882a080835213d8229039ccce36940e30438ad20248352033a13a0a040cf142810d029ca6e01c855501ad2929c2400b029863a03d806a002867e02b80722b182122648c9a17b8646028c0c604a400b029842218e80ae01c80a2033800a6b480463419c8e2878a02788400b108806a029863a02b80e22878a02002843e7889ae9038c2ca01a80ae1088439033c0a618e80f602b842201c806a114800a2e58bf203380e27239c966b48de607a8c55038c0ae029863a03d842201c806a114800a2e58bf203380e214e80e611b844273240e76d581ea6a740e31c58439033ca0289e8f4684e8129028c2b2029406b02985c202b806a2b1899e16a406b02985ae16f837e03d863a02b80ea14e806a03387ee28080e6080821e061833d01ac0a603a853a16b85be18e80ae02882020398c9a336806a02b80a616f85ae03a853a028820203989fa03840e778287de7479d1a3799d21038c0ae2fd40a302b800a02980ea14e85ae16f80f618e880605889820628502038a3221a280a1038c0a616f85ae20180ea14e837e03d96f617d877203980e239581122d84163029863a15a40eb02985ae17080f618e80ae01c82d232981628f687ee03a41930ec9071058c0a617080ae267807216b82d232980f618e80ea93aa34903acb7e16b85be170837e098800a0589a520808e7226b890e03a4163064800903dc09a029863a02b85ee2618ac65b740a702b8072029813603d809a073994503dc07204d80a603d844d04bc4e611940f702b8136194812e06980f602980720588c3e1048a7e10c878206b80ce92a807215f8b121398bb60938e7e599416302b81a6029843203d878204b807215f837e22e8162033877210a8ae62d881e222041632d68b4a278412f04d80a601c83f503dc0ae04d8652029807206a80f629580b903dc0a604d816206a841610c80ae06980f627f828a04b40f702b813606980a610c816230f807206a841206b8cea33b8b6229f80722ed824209480f506bc0722ba8bb629f41ab01c844d058c1360298072113807202b8136069857e0df865207e81aa26f8a42058413706b80ae80681360cf41af02b80a610c8a1e27e8bf504dc0a610c813602b81a60448bf504dce7e2878985029c0ae069807215f81ae02986021f9860a30d85ee08884b20268a0289e8f1e07b820a18681360d4420b2b78b0e052823a346a112082870d08ec7727cc90f2138422306b80720b540a702b81a608480a6026a665029c222029a665088c0ae01c8556150852e1788dcd084c0ae7c040f71c380f5082c2528608fdd07bcb022c1810d06bc0ae01c81ce07e81ad073c0a602685421768dcd06bc1ee06b837e02b81a601c857e17b84020ff87722b981ce0848a7e13a805e082824649f421301c857e0df84021dc8ae6155854213a84e6082a62628f420b0438fde1b0870e0d441ef06b807207b81fb1758a7d07bc07207b80a6026854217681f907bc37e25a41e313a8a7d073c0723968e4a44387120d441af0df80ae069807215f884206b85ee0fe840206a894e1e58d2906bc1ae10085ed06bc8420df80ae069807215f877206a85ee0fe83fe26984e620187961a884fe15041ab1ef8e81069cca63268651066c5c61b641870ec8bb105ec82226b41770b68b623c184c5056d4160d988e9055caf20d981532178db223a40f703d835102bc0ae09d414f18f9b45035c8aa03541470e0837502ec0ba150414350b9885043db821c7835102bc07202b8bad02cc93221640af02c8b1218480b22ad807225b90e202b814218e85ee34280fe02192b6473925e4a5814638c814a3fb8fea2fb907e2f180462dd80622b3810e26b812a1ec92923b68f35052cb3e3ae809d051d03a26fa24e3fb8e9e264414302c90e21848ab625b809e2b3805250b804626f8cc62dd8d02495926a49791da474920a04e89ca021836649d899a03b9416818959102bc07202982d202b809a02c90e21848ab625b809e2b3805201189be340810e041942e331925e44ea0a5043c5ae16c863a16e85ee28793ce11680df24589ad02cc1262ad807225b80b218483122928a4e2b382d20e0810e3f18fca03785ee0418d0a03f85ba13b85b2139874a02182024ad91ce208925e4a595ca38c898a26389ae1ef8e7e40d804628787b684c874608488a204aa051037c12625b80b20c48a4a2938ace01c82d20438fca3ee8fc613286122ad863a05081460118e7e50b880a052814e266942e0c4885e215887206a85a64e4968621688422408eda23385125eb80dd053c92e1f2414b50b88ea55395fa21990a24b0914e49885a238c83de930414725b8d0289c8af6478925e38c8d9e50b813a208820213c84f6234814657b8362532898a2ce4147340899a2a78f623b8953d050c0b218e812625b83122928a4e2b380720b4810e3f186122ad80ee02684ae04f8142)) (q (ReplayFast.packedGroup 6 0x9d80ae02d80be12a848e1cb8dfe038a37624e82f60be81b2338860218188421e1819605a890a3dc824e03988ce5f195a1039c82a8518871038cb120a982920c1a2320ca879a18040c30aea6d609f8b620a489e902dc4e619a409718e873a9ac808734c84ea01740672c48b7e2fb80920c4812635d80ee2b382762ad85ee342863238d925649a8912474804e39f806641b8b6a021812a4a795ca565889a5814093010801e4a440872508ef60248249019c1264cb88ea57e801e2269292564823e04a404f2ad82763428d762c4831218c8e36497920a49a91d22fb8ace0118a422dd97125cfa556265a36e564400f03a802a0128b120c48d7603b8ace09d8ade0038046290836e2dd8d0201385ee91d863262c91ca23795ed013cbc62b98b4e2df810a045863a1ce89065cd8f1a05f87aa02184aa030400f03a802a2df8b1209d800e025852a14d804e34c81a5013c5ee04a8d0a18ca31e2a8987d003ce7e2b98b4a2d38b5203a802a0128b120498ace09da22e02482fa02d890600383f210487661a18202248812a1cb80c6019817a013400f03a8ae609d802a012a22e0248b4a2d382fa02d890639f8bca2f1800e24287122538f4a0218ce60b5863a17385ee342989502dc0420e08d3204a40872d28b4e33ca1f61fb400f2d28b4e03a802a012a22e0be86ba0248e7e2b9855a2c483122df8d7603b8ace09d8ab60e1892296189061cb85621f584e63338cf617b812a00386320318e3649a91d2021804e8ce913e7cb903260e806b24b89ad013d82607a982d012cb7e2c4827619c803218e801e012804e2d28ae6241840233c8f1a4b488a6069404f2c48b7e09d8032007804a19c863a2fb831201a802e024809602f81fa0138e7e12da1428ef85d624d89b1013c27619c8bee2c48b7e00c801e01a809618e80be0128a4205182d5012c27619c863a00c8bee12a80be13a80e23d2839e894806a4a790ed00acbee03a8b7e2c48ace09d804a19c8032007804e02d84aa01a802a024929e0388f4a3e7404f03a8b122df82760128032007822e28d8ace01380e661f8d020118e7e45a8141039c22e2fb8ace09d806a00a80968b1826602f87f687581026c59b0a3408a1a18f404f2c48b7e09d8032007867208b8bee0c4812635d8ace2ad849614d804e01a802a024929e8b180e23e78e7e45a942e38b9256476813a20a88220d482021838eaa33c8b5a4f588f6040814d013c53609d86721258b122df80320078ade2b9847e241916a43b80ce00a80e1012cbee03a8b7e2c48d7603b8ace09d804a2d48b4e2d28bc62f280b606a810612585220c1804e0be916a218870611f881623f40b708b80e60859886054892e61d404b08b8bee03a8b120c48b7e35d8ace09d8ab6043810a045804a33d84aa12b8e3602f873a495813e02d91da040813a24b9b05012c2762b380ea2c48b7e2fb810e045810a08b83120498d7603b8ab606a85220138e7e2188f3e50b804a38ba2c649591da04e882a208835208083ba94ba68a5f48819013c22e0c480460da8b76340810207691ca6cb892e23a404b013804a08b8b120c4812628d8d762b3827602b8ab639f8f6650b8e6238b925649691da1f3813a20a88220d48202112819265481963dca6ee3f38bde57b41ab08b8b120c48d762b382762ad81aa340804639f916a50b9d5638b892e06b925506ac22e2c4831235d8e3649591da06a8139043c22e17b80f60418d0a1ce9a6a00781ea4a49b1676e812903acace09d80ae29aa10e2f080ea08e85ee342863209080f604381068b19a6a07a9b15043c27602b8a6a2f080ea08e82422e68a2a47ca08a07b824503de47603d8f4a0b082f6043809604a41ef40e827617b8d0a2e680ae29a8bc247c80ee2b38ab631399ee41f8e620118b7607b831e096929204a809215da1a2094425b2dd8eda094c1b6093e05a23a41ef155808e07b812a7d18309092d29204a4247091a35223f4247007929204a809202582d21398aaa119424346980e908ec0ea46980ea2e680ae29aa10e47c8ace073863a153855613983a6084c09e11941cf045810a2f0a2c669b81ce202924a40582ee35841cf040a2c604b81520d8846a52c412f08b9b1e12882d26b69b360e0a2da1b781cd03ac0ae8438ace09d867208480ea027912a43883a6120855618ea2c650b880a6d881ea6ab40eb09d8672084803202b8a6a28a8bc284391f28228ace049831204b8bee007806a02380924a7809618e84960b4a2c60388f9e39f916a50b80ea6cd9ac624b82ea22840eb04088560d19f9603a421312a84ae155412f0498672084863a04b421300c867208b82128b1821e215822a0118d02208882a77f82020d483225d9422b39f8b9622e942e2028f6a768421f6d9821e3408a1a202421304082122fe9b66088cb960f9421f6db9b663799b7500cc04200ca709084c0c69c2802a074420b0748bbe010801d07ec4e618e80bd07bc09e1c28c4d078cb4e58641cf0ee835106bd1da04e41871398185) (ReplayFast.packedGroup 6 0x14680122ca927a02340130038b4600080ae82291f209d806a01f804a00a8022004808f4b48ace62d81d9004c00e09d80ae2d1a08a47c800201f802a0048f4e3cf9ff62b381d5021cb4615583ae32783be32c85ee0278d0a020812501fcb4601f85b61398166084407f15382d218e85ca32783c217b881203f8d0a08080a2188406b3098a921119b86174854d012cc2a89d854e04882d100ac276003804a3258c2a0008b4600a83ae0b4855618ea2763099b8602b80862b3813e0769e32588942d012c00e2d1802a0eb855618e80ae44a81260218cba6af82160838f2100ac0ae44a8126000800e2d1808617b802a3278cb29098d0606e804500ac5560b485b604140233ad809d000c0ae0038b468438a6a2b3827600882d2132855647c80862ad802a17b863a1118002012836602a80662e691a669b942e07381029b0404b02b80220038b460008cba3988ace155802a17b863a111a10e29a82760218856054813a0879b529b09ada6d8812e4778dc212088a27ac9b3604982ea2be40030038b46008855600a85ee18e8ace09d80ae0218d220858046012800224b885e60888e900ac2760038b4600882d215580ae47ca08a30b843204185b2139834e080802a3258a1e2ca8e7e04988320d4a24a4c3867207d882202c402b0038b4600882d2155843204184e608085b209d8d0a03f8ace02b801230b8c26021806a6429b666d0802a19c89ea2fb89161f6802e02c9b228db86b501ac1ea09b9a8d00ac00e2d180220b4855610c8106139820216c827634280fe2b380ae0048c2e30980866429b666d0867204a89ea2fb87da07b803e05d86b66c8402302b800e2d183ae32785ee01a851a09d8106342855a00881ea6d39b5e00a9afd01ac00e0ef809e04983ae17b8cb23278b4609d8d0a18c808100ac07e9a9401f041808e04a400f007800e2b3827602b802a012863a083822669889c2086806a1cc8e7e8948cda3718be2119406b31898121ee89ae24b9a59012c27603c80fa10c8ace02b80862ad804a019942e202806a26a8095021d03a44a831101ac04a08b808601185660498e320249256557847a01a40970839a99024ce322a7925680f95f9021c04a08b8b763408cc6497920a49d806a2a7973a57e406b4ffa06254f40671cc8e7e1ca80460d8806660893fe0da94b1019d4160da94c9012c22e04e815221788a247691e62e6a0f649592c27cd88ce33197560118e7e21c402b007800e2b3827600a8cf6012823239f81260c4a2523368066000892e23a8a9e217406718e8dc608088262f88351012cace0129812202863a318404b2b3827602b804a18e87ba26b892e000404b33d822e50b999263999de071807e64e8002323892e1b788ea1f18872217899a4108fa900ac01e0038ace09d802a1cc8e7e0c4804634098de0869a0207a863a2fb990a076836a0e3804a05599f9012c1da60591f640599ce7fd884607584f26e3402b007800e09d802a0c4804a68082222fe404b003801e00a81262b392d2012916a18e873a31880ba5d48dd20ea83a68d381720d4a0b225a882a223404b09d800e007804a33f802a4b48bee0498ace019863a02e87ba0e981ca26b406700784320038ace02b942e1ee98e660681ea644806614d852264e9bde65e406729aa10e28a81d601088ba7fd404b00a92d22b3821a18e916a50b99f900acace09d80ae44a8482086863a50b880a67e401f0038ace09d80ae17b80fe342801e2c4912a438907e28798de01382a9007c2760038ace2ad8312007812617b8d0a03f804a39f8b962fe806a00a82aa637402b17b863203f8f4a2a88f46000808a00a806624b81ea26b98e501ac5ee18c80fe065804e3d28aa23d18002022802a019c1de24b925680c88e9013c5ee34280fe95e810617285d267380de67e404b17b80fe00cc42e000401f0c4827617b8d0a03f800e2b380ae2e6801e287a5b660598de013836a29aa10e07a8a2a0829909007c31204985ee18c827634280fe0038ace2ad8e7e0078e3638c8d9e50b89ae35d8fc6208820200082fe139916200a401f46982762b3800e0c482fe097925a7ac925639f812617b80fe02b9fba82d80021d08352112801e3d28aa200a89123ed892e23a88724f988cd00ac06a684401f1cb8e6224b8afa572400f09d800e00791a619c401f00380ea2c483122df8d7603b8ace09d801e08b91a600c822a0118b7634091ca056401f00380ea2c483122b382762ad85e618e873a04980ee0118d02469801e0d48d6a0808f7a20888a20a5835a2518859007c0462dd877a39a8f2a4a591ce661882a23a400f03a8b7e2c48bee00a804a0038092019811618e873a0078a42025827a02140972c483520b392aa0ec8669007c0ea2c48b7e00a804a003806618e873a00781162fb80922b380ae39f8096030805e02da67e13a972e25082c65b088fa9c48e8a1e880bd02dc0ea2c48b7e2fb800e024802a012806618e873a0458ace0078096030805e0d48e7e0c4812628d8d76))) (q (q (ReplayFast.packedGroup 6 0x8b80060048c3a3348cce336801a3a88046007868e20e918e7cb802210c8a462b19d760e59c31008c01a02780020a18b1236180a606280060048cd23338cda3a88046007806230e868e30985ee04680aa00d401f0e98c1217b811a2568035006c0022c480a6062809e30c8fea005a1d9004c0060008b12029818a0a1801230c8c9e4494013001809e3a88022894867d001cb120a1809e0008652001825622b8a2a42f800f0058a59001cb120008652029822e062809e36182863378ce280690e2011880a3d79ee629d80d60678a962d84003000805617b801a004800e2948ace09d802a34280060278052438a47650b880a76240070008126001805617b801a004802a294827600782c200f8b9a00391a600c830617b8d0a6a1a6d20ef806a03d808100cc00600091a601585ee006801200a8a5209d801e0b080d206387ee2e68ace00380be1139eb62878e7e3d1942e84f401b001800201585ee060818e06280ae2ad8612136851e0c48ace09d810600c812a00e801a0df8756017403b015800206382762ad80ae0018612136851e0c48ace041818a00c812a0748bea0da403300f80420b08032389a05100cc2c281485ee06087ee006cd0a03f81260068086208900223a95ca2668b6a19591d64ad90e6497823638c81a236789ae0dc8859006cd0a01f801a23a885a26692f6068887242e804a016401b01f8362245882a5328352266900207c94ce52e8b6a04c865601191c239f9ca253640070158006041805609d867200a85ed001c276000805617b801213681260c485321478a5206380ae03f867200c8ace19c85ee03f8d0a2e58e7e00e806601399f63ee8fc667f800624b808a00688a249b88cd019c0fe96d981e3c88f4280080d900ecb962fe8e7e19c85ee03f8d0a013993667d803a3f1809667f83521b78005013cf4a4f480cd00ec67201388228ea803900cc03217b40570008a5206380a20c48ace09d805601e8046340806602388a223a943251f835a473887221692960e399e6233408f18e8c1e18d8366440836258f93f1019c0a20c48ace09d805601e808e08b80460558cc649591da04e8366019408f08b804634092d2440942e2029da279880fa0859a1501ec05609d8ace00080a20c4818239f807a0498ab6023836650594264ff899a1a5408f08b812622888ea215887203ea0ae459407b39f805609d8ace00080a20498312294818e062863a307808e0d4808620a88a223a88723dd926e233888201e408f0008a5218e8c1e015827606380ae0e9844a0e4846211da2423a3a70a222405709d8ace028831202e805602c8e7e0d48126021882a23a88723dd8e7e01f808e21688ce06880e502cce7e0d481262ad808620a885e23a88722668f765a18e3e233820618f405702e835209d8ace02881260c48ab60118b763408e6a015822e02c8f2a3c9879e2cb88ea215815242e40b3015822e01182e209d8ace02883124a19296476926204e8cc6019942d015c00202e80a20158b9a06391a64b482ce057830e00080a202e83520498ace46992d20da863a063818a04281d220980b102ec00202b90022e682e209d8ace0288a52063818a09e887e01783860df8c1e1d48f325f4863a40b806645a930a4c088f24d5881a71b40a32b380a202780022948276438822e07f809e014804618d88723e18295028c09e0e9800213680be1ae8fb210c8a5206280ae0288c322a68ea20088ace09d90e2120880a50b80b670e8c8e0e69116447919243e80ba761883a8948c3a1a340bb35e8d3e01d883902ddd6a70b9d6e0e58c820c640a3028809e0008a520148ace09d90e201188ea60c8871028c0a200084da294809e0e984620a180ae48a88ae32e891d028c09e0008a5207f84da0e9846202f8286063818a0148ace09d90e2011981202d854a127860a0d991022e680a2042805e2ba861a86088ad02dc9361758be102cc18608040ab0588201028c7d61e640972328201024ceaa080408f5b08201021c7d6119407f86c820101ee60a08040771f58515012c8da0804013004802b10c8002294827603f8d0a18ca57a287856604980763d290c1004c432000818e294818a02b8ab603b8012049809e1ae82762b390e2014867204a8d0a287804626f86322e6803e03280d2031987e7599d862d88c7e3b6802a0128f7235181e235e832e1629245012c2961ec83622458b36536402b2dd8d0a438a68a31a9a6e08088427a18e6206d88ea57e87b2441401309d801202f84e6080857e0008fb20c48432294818e19c87ee04a80ca03482d600a8ba618c8ace39f98120128f4a3d18b6201ad88a620404b05e9da100ac432287401310c8fb200480020c48a52063852609d86721fb812a18185fe03280d26e88fb218c8d0a61f9d86764807a4068b9a2d88f3e4b44013000818e4a9400f185862a217400300080ae0038b4647ca08a09d807e08b808604180120eb82d1004c00e02b8b4682291f2000827601a807e08b8086041804a00a816e) (ReplayFast.packedGroup 4 0x800606f8efd001c00202782862c4800618484da01c8a663be9f8a7e882d228a8a2e070a09e25b8cae22b903a3988ea23a5800e33d8426334800a011810601d8a462b1814a46ca0a600b80921c3925e4878cc640d942d003c09e2c4800200184da299a09e3a88a2e7e88efa011800e2b1814a34080260269a9e67881e603f9b5617b863a075400f0278b1200080061368a668278ea2011828628a88ae2688efa2618cae28b80720b49fa24388112067800e002810650ba2c6047806e6d69dee215a0865d9400f16e8809001cb1202780020018012194800e3faa1da005819a0b5400f0038b12000801219482860278ea201188ae3398ce2006801e3d7863217b83a60b5401f29d8a0d006cb1200080121948286027800e22b8ce600582d5003c0062c4809e0008a2a0038461004c0060a1809e0048cce0068ea216388ad006cb120a180023fa874e449401300180022c4809e04d8a5a8278ea28aa800202782862c48d86029818a00181362968a2a82788ae3348cda3a880460078e62070903a1ae8fb210c8a462b19c82004863685e9c9637c8579004c0022c49c8202786ba3ec80b675d9d7a70c8d427dc8399001c0022c480a6062809e36186ba0a18fb2)) (ReplayFast.packedGroup 0 0xa4ea))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  intro h8 h14 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u112 (R u109 (R u102 (zu 45 1 [44,47,37] (by decide)) 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35034 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zl 62 0 [63,60,54,46,30] (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z969,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z969,Z969⟩,⟨Z1510,(zp false [3,20] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z161,(zb 14 2 (by decide)),Z161,Z161⟩,⟨Z1083,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78),Z1083,Z1083⟩,⟨Z1623,(zp false [3,6,30] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨(R u56 Z2645 56),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 42 2 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1196,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1196,Z1196⟩,⟨Z1879,(zp false [3,51,63] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2849 56),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1342,(zp true [19,38,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨Z2195,(zp false [6,20,54] [] 0 0 (by decide)),Z2195,Z2195⟩,bk107.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(R u56 (zu 63 0 [62,61,55] (by decide)) 56),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z993,(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),Z993,Z993⟩,⟨Z1572,(zp false [18,20] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 20 3 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R Z1142 u94 94),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u16 Z1642 16),(zp false [3,18,20] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,24,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 53 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1232,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1232,Z1232⟩,⟨(R u102 Z1976 102),(zp false [5,6,54] [] 0 0 (by decide)),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨bk49.2.2.2.2.2.2,(zp false [39,51,63] [] 0 0 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨Z767,(R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78),Z767,Z767⟩,⟨Z1398,(R (zp true [21,31,62] [] 0 0 (by decide)) u22 22),Z1398,Z1398⟩,⟨bk107.2.1.1.1.1,(zp false [6,30,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zu 63 1 [61,59,31] (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1009,(zp true [11,26,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1588,(zp false [23,53] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z247,(zb 27 4 (by decide)),Z247,Z247⟩,⟨Z1161,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨(R u102 Z1769 102),(zp false [3,23,30] [] 0 0 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2769,(zp false [23,39,63] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z495,(m.conC 2 (by decide)),Z495,Z495⟩,⟨Z1283,(zp true [14,31,59] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2025,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2025,Z2025⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,31] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1419,(zp true [22,31,61] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,bk45.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 3 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1040 u92 92),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1607,(zp false [3,5,17] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z344,(zb 35 0 (by decide)),Z344,Z344⟩,⟨Z1180,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),Z1180,Z1180⟩,⟨Z1853,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z1853,Z1853⟩,⟨Z2830,(zp false [24,30,54] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 62 3 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1309,(zp true [19,22,25] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u56 (R u8 Z2059 8) 56),(zp false [5,57,63] [] 0 0 (by decide)),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z928,(zp true [35,41] [32] 0 1 (by decide)),Z928,Z928⟩,⟨Z1435,(zp true [26,41,59] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u30 (zu 61 0 [63,53,29] (by decide)) 30)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 62 1 [63,60,30] (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z980,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z980,Z980⟩,⟨(R Z1516 u94 94),(zp false [3,39] [40] 1 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z177,(zb 17 2 (by decide)),Z177,Z177⟩,⟨Z1093,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1093,Z1093⟩,⟨(R u30 Z1627 30),(zp false [3,6,54] [] 0 0 (by decide)),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2652,(zp false [20,30,63] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z365 8),(zb 44 2 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1201,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1201,Z1201⟩,⟨Z1885,(zp false [3,54,57] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2853 56),(zp false [30,39,54] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R Z2202 u110 110),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u56 (zu 63 0 [62,55,31] (by decide)) 56),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z997,(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),Z997,Z997⟩,⟨Z1576,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1576,Z1576⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 22 5 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R Z1146 u94 94),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp false [3,18,39] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk113.2.2.1.2.1,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 3 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1251 u72 72) u120 120),(zp true [14,22,31] [] 0 0 (by decide)),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u102 Z1985 102),(zp false [5,20,39] [] 0 0 (by decide)),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨bk113.2.2.2.2.2.1,(zp false [39,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1403,(zp true [22,25,28] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.1.2.2.1.1,(zp false [6,33,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 59 1 [57,51,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 0 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1019,(zp true [11,35,59] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1592,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1592,Z1592⟩,⟨bk113.1.2.2.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zb 29 3 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1165,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨Z1781,(zp false [3,23,54] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u102 Z2779 102),(zp false [23,51,63] [] 0 0 (by decide)),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z505,(m.conC 8 (by decide)),Z505,Z505⟩,⟨Z1290,(zp true [14,38,41] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨Z2032,(zp false [5,30,63] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R Z904 u22 22),(zp true [26,62] [32] 0 1 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1423,(zp true [22,38,61] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [9,17,57] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 5 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1063 u22 22),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1611,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1611,Z1611⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 35 4 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1184,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),Z1184,Z1184⟩,⟨Z1860,(zp false [3,30,54] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R Z2834 u120 120),(zp false [24,51,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u30 Z1314 30),(zp true [19,22,62] [] 0 0 (by decide)),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u112 Z2080 112),(zp false [6,17,39] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z932,(zp true [38,41] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1439,(zp true [28,31,62] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 62 1 [58,54,30] (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z984,Z984⟩,⟨(R u30 Z1523 30),(zp false [5,20] [40] 1 0 (by decide)),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u49 Z2505 49),(zp false [17,18,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z188 u72 72),(zb 18 0 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1125,(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1125,Z1125⟩,⟨(R u16 Z1631 16),(zp false [3,17,18] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2669,(zp false [20,39,54] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z369 8),(zb 48 5 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u56 Z1210 56),(zp true [14,19,31] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1889,(zp false [5,6,18] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2857 56),(zp false [30,57,63] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1360,(R (zp true [21,25,31] [] 0 0 (by decide)) u22 22),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,24,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 59 0 [63,51,27] (by decide))⟩⟩,⟨⟨⟨Z35,(R u56 (zu 63 0 [59,55,31] (by decide)) 56),Z35,Z35⟩,⟨Z1001,(zp true [11,22,26] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1580,(zp false [20,51] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨(R u113 Z2521 113),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 24 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1150,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z1150,Z1150⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,20,23] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.2.2.2,(zp false [23,30,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z469,(zb 55 3 (by decide)),Z469,Z469⟩,⟨Z1255,(zp true [14,26,28] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u102 Z1992 102),(zp false [5,23,33] [] 0 0 (by decide)),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2946,(zp false [51,54,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [14,61] [32] 0 1 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1409 u92 92),(zp true [22,25,62] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [6,51,54] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 0 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1027,(zp true [11,41,62] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1599,(zp false [33,54] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u8 Z309 8),(m.conC 5 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1170,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1170,Z1170⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2790 56),(zp false [23,54,63] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z509,(m.conC 1 (by decide)),Z509,Z509⟩,⟨Z1299,(zp true [14,41,62] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨(R Z2043 u111 111),(zp false [5,39,53] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R Z908 u22 22),(zp true [31,35] [32] 0 1 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1427,(zp true [25,38,59] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk109.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 7 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1068,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78),Z1068,Z1068⟩,⟨Z1615,(zp false [3,5,53] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.1.1.2.1,(zp false [18,39,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z352,(zb 38 2 (by decide)),Z352,Z352⟩,⟨Z1188,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z1867,(zp false [3,39,51] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R Z2838 u120 120),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z565,(zp true [11,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u30 Z1319 30),(zp true [19,26,62] [] 0 0 (by decide)),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z941,(zp true [41,61] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R u30 Z1471 30),(zp true [31,38,61] [] 0 0 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,30,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z989,(zp true [11,14,62] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u30 (R Z1541 u22 22) 30),(zp false [9,20] [40] 1 0 (by decide)),(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z192 u72 72),(zb 19 3 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1133,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1133,Z1133⟩,⟨(R u30 Z1638 30),(zp false [3,17,39] [] 0 0 (by decide)),(R u30 Z1638 30),(R u30 Z1638 30)⟩,⟨(R Z2677 u120 120),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 51 4 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u56 (R u8 Z1220 8) 56),(zp true [14,19,62] [] 0 0 (by decide)),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u102 Z1970 102),(zp false [5,6,30] [] 0 0 (by decide)),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u56 Z2865 56),(zp false [33,54,63] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z724,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z724,Z724⟩,⟨Z1371,(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),Z1371,Z1371⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u112 (zu 63 1 [62,59,47] (by decide)) 112),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1005,(zp true [11,22,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1584,(zp false [20,63] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 26 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1154,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1154,Z1154⟩,⟨(R Z1754 u38 38),(zp false [3,20,39] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2731,(zp false [23,39,51] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z484 u14 14),(zb 57 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1276,(zp true [14,28,31] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z1996,(zp false [5,24,51] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [22,31] [32] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1415,(zp true [22,26,59] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.2.1.1,(zp false [6,54,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1036 u92 92),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1603,(zp false [51,57] [40] 1 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z340,(zb 33 2 (by decide)),Z340,Z340⟩,⟨Z1176,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78),Z1176,Z1176⟩,⟨Z1833,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1833,Z1833⟩,⟨(R u56 Z2797 56),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1305,(R (zp true [19,21,22] [] 0 0 (by decide)) u22 22),Z1305,Z1305⟩,⟨(R Z2048 u111 111),(zp false [5,51,57] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z923,(zp true [31,59] [32] 0 1 (by decide)),Z923,Z923⟩,⟨Z1431,(zp true [26,28,61] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,23,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨(R u8 Z148 8),(zb 9 2 (by decide)),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1076,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78),Z1076,Z1076⟩,⟨Z1619,(zp false [3,6,18] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨Z2626,(zp false [18,54,63] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z357 8),(zb 41 1 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1192,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78),Z1192,Z1192⟩,⟨Z1875,(zp false [3,39,63] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2844 56),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u30 Z1324 30),(zp true [19,31,61] [] 0 0 (by decide)),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2175,(zp false [6,18,63] [] 0 0 (by decide)),Z2175,Z2175⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z960,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z960,Z960⟩,⟨Z1505,(zp true [35,41,59] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(zp false [9,51,54] [] 0 0 (by decide)),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,(m.sepC 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zl 62 0 [63,58,54,46,30] (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z970,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z970,Z970⟩,⟨(R Z1513 u94 94),(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.1.1.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z165,(zb 14 4 (by decide)),Z165,Z165⟩,⟨Z1089,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78),Z1089,Z1089⟩,⟨Z1624,(zp false [3,6,39] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R u56 Z2646 56),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 42 3 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1197,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1197,Z1197⟩,⟨Z1880,(zp false [3,53,54] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2850 56),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1343,(zp true [19,41,59] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2196,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),Z2196,Z2196⟩,bk107.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zu 63 0 [62,61,31] (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z994,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z994,Z994⟩,⟨Z1573,(zp false [18,54] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.1.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 20 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1143 u94 94),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1644 16),(zp false [3,18,23] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.2.2.1.1.2.1,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 53 3 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1238,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1238,Z1238⟩,⟨(R u102 Z1979 102),(zp false [5,9,51] [] 0 0 (by decide)),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨bk113.2.2.2.1.2.2,(zp false [39,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (zp true [13,59] [32] 0 0 (by decide)) u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1399,(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),Z1399,Z1399⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 59 1 [58,63,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R u112 (zu 63 1 [61,47,31] (by decide)) 112),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1015,(zp true [11,26,62] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨Z1589,(zp false [23,54] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,33,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(zb 29 0 (by decide)),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1162,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78),Z1162,Z1162⟩,⟨(R u102 Z1770 102),(zp false [3,23,39] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u102 Z2770 102),(zp false [23,51,53] [] 0 0 (by decide)),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z499,(zb 59 0 (by decide)),Z499,Z499⟩,⟨Z1284,(zp true [14,31,62] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2026,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2026,Z2026⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [26,31] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1420,(zp true [22,31,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 5 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1041 u92 92),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1608,(zp false [3,5,18] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z345,(zb 35 1 (by decide)),Z345,Z345⟩,⟨Z1181,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),Z1181,Z1181⟩,⟨Z1856,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),Z1856,Z1856⟩,⟨Z2831,(zp false [24,30,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 62 4 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1310,(zp true [19,22,26] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u56 (R u8 Z2068 8) 56),(zp false [6,9,54] [] 0 0 (by decide)),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨Z929,(zp true [35,59] [32] 0 1 (by decide)),Z929,Z929⟩,⟨Z1436,(zp true [26,41,62] [] 0 0 (by decide)),Z1436,Z1436⟩,⟨bk109.1.2.2.1.1,(zp false [9,24,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u30 (zu 61 0 [57,53,29] (by decide)) 30)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zu 62 1 [63,58,54] (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z981,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z981,Z981⟩,⟨(R Z1517 u94 94),(zp false [3,51] [40] 1 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.1.2.1.1,(zp false [17,18,30] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z181,(zb 17 3 (by decide)),Z181,Z181⟩,⟨Z1094,(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1094,Z1094⟩,⟨(R u30 (R u16 Z1628 16) 30),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨Z2662,(zp false [20,33,63] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z366 8),(m.conC 4 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1207 8),(zp true [14,19,22] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1886,(zp false [3,54,63] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2854 56),(zp false [30,51,54] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1356 u92 92) u94 94),(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2203 u110 110),(zp false [6,23,51] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(zu 59 0 [57,63,51] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u56 (zu 63 0 [61,59,55] (by decide)) 56),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z998,(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),Z998,Z998⟩,⟨Z1577,(zp false [20,30] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 24 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1147 u94 94),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [3,18,51] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 55 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [14,22,38] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u102 Z1988 102),(zp false [5,20,51] [] 0 0 (by decide)),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨bk113.2.2.2.2.1.2,(zp false [51,53,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1404,(zp true [22,25,31] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 1 [63,51,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1021,(zp true [11,38,41] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1593,(zp false [30,51] [40] 1 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z300,(zb 29 5 (by decide)),Z300,Z300⟩,⟨Z1166,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1166,Z1166⟩,⟨Z1784,(zp false [3,23,57] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u102 Z2780 102),(zp false [23,53,54] [] 0 0 (by decide)),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z506 u78 78),(zb 59 3 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1292,(zp true [14,38,59] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2035,(zp false [5,33,51] [] 0 0 (by decide)),Z2035,Z2035⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z905 u22 22),(zp true [28,31] [16] 1 0 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1424,(zp true [22,59,61] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [9,18,63] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,bk109.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 6 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1064 u22 22),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1612,(zp false [3,5,30] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,30,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 35 5 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1185,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z1862,(zp false [3,30,63] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2835 u120 120),(zp false [24,53,54] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,22] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1315,(zp true [19,26,31] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u112 (R u102 Z2086 102) 112),(zp false [6,17,51] [] 0 0 (by decide)),(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨Z933,(zp true [38,59] [32] 0 1 (by decide)),Z933,Z933⟩,⟨Z1466,(zp true [31,35,38] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z985,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z985,Z985⟩,⟨(R u30 Z1526 30),(zp false [5,54] [40] 1 0 (by decide)),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨bk113.1.1.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 18 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1127,(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨Z1632,(zp false [3,17,23] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨Z2670,(zp false [20,51,63] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 51 0 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),(zp true [14,19,35] [] 0 0 (by decide)),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp false [5,6,20] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2858 56),(zp false [33,39,53] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1361,(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),Z1361,Z1361⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zu 63 1 [62,61,59] (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1002,(zp true [11,22,31] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1581,(zp false [20,53] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨Z2522,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 26 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1151,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78),Z1151,Z1151⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z475,(m.conC 9 (by decide)),Z475,Z475⟩,⟨Z1258,(zp true [14,26,31] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨(R (R u102 Z1993 102) u110 110),(zp false [5,23,39] [] 0 0 (by decide)),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2958,(zp false [51,57,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [19,22] [32] 0 1 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1410 u92 92),(zp true [22,26,28] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,(zp false [6,51,63] [] 0 0 (by decide)),Z2242,Z2242⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1028,(zp true [11,59,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1600,(zp false [39,51] [40] 1 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.2.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u8 Z310 8),(m.conC 11 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1172,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78),Z1172,Z1172⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,24,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2791 56),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z510 u78 78),(zb 61 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1301,(zp true [14,59,61] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R Z2044 u111 111),(zp false [5,39,54] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z920,(zp true [31,38] [16] 1 0 (by decide)),Z920,Z920⟩,⟨Z1428,(zp true [25,38,62] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk107.2.2.1.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 7 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1070,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78),Z1070,Z1070⟩,⟨Z1616,(zp false [3,5,54] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,39,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u8 Z354 8),(zb 38 3 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1189,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1189,Z1189⟩,⟨Z1869,(zp false [3,39,53] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2841 56),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,61] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u30 Z1320 30),(zp true [19,28,62] [] 0 0 (by decide)),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,18,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z957,(zp true [41,62] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1477,(zp true [31,38,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z990,(zp true [11,19,22] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u30 (R (R Z1543 u14 14) u22 22) 30),(zp false [17,20] [40] 1 0 (by decide)),(R u30 (R (R Z1543 u14 14) u22 22) 30),(R u30 (R (R Z1543 u14 14) u22 22) 30)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z193 u72 72),(zb 20 0 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1134,(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1134,Z1134⟩,⟨(R u30 (R u16 Z1639 16) 30),(zp false [3,17,51] [] 0 0 (by decide)),(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨(R Z2679 u120 120),(zp false [23,24,39] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u8 Z376 8),(zb 51 5 (by decide)),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u102 Z1972 102),(zp false [5,6,39] [] 0 0 (by decide)),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2866 56),(zp false [39,51,53] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1383,(R (zp true [21,28,38] [] 0 0 (by decide)) u22 22),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zu 63 1 [62,59,31] (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1006,(zp true [11,22,61] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1585,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z1585,Z1585⟩,⟨bk49.1.2.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 27 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1155,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z1155,Z1155⟩,⟨Z1755,(zp false [3,20,51] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2734,(zp false [23,39,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z485 u14 14),(zb 57 2 (by decide)),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1278,(zp true [14,28,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2017,(zp false [5,24,57] [] 0 0 (by decide)),Z2017,Z2017⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [22,31] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1416,(zp true [22,26,61] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,54,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨Z88,(m.conC 5 (by decide)),Z88,Z88⟩,⟨(R Z1037 u92 92),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1604,(zp false [51,63] [40] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.2.1,(zp false [17,54,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z341,(zb 33 3 (by decide)),Z341,Z341⟩,⟨Z1177,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78),Z1177,Z1177⟩,⟨Z1837,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1837,Z1837⟩,⟨Z2807,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 6 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1306,(R (zp true [19,21,25] [] 0 0 (by decide)) u22 22),Z1306,Z1306⟩,⟨Z2049,(zp false [5,51,63] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z924,(zp true [31,61] [32] 0 1 (by decide)),Z924,Z924⟩,⟨Z1432,(zp true [26,28,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u30 (zu 61 0 [60,57,29] (by decide)) 30)⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 9 3 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1077,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78),Z1077,Z1077⟩,⟨Z1620,(zp false [3,6,20] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨Z2628,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 41 2 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1193,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1193,Z1193⟩,⟨Z1876,(zp false [3,51,53] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2845 56),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z593,(R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78),Z593,Z593⟩,⟨(R u30 Z1325 30),(zp true [19,35,41] [] 0 0 (by decide)),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2176,(zp false [6,20,23] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z962,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78),Z962,Z962⟩,⟨Z1506,(zp true [38,41,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(zp false [9,51,57] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,(zu 62 0 [63,54,30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zl 62 0 [60,58,54,46,30] (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z971,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78),Z971,Z971⟩,⟨(R Z1514 u94 94),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,57,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z175,(zb 17 0 (by decide)),Z175,Z175⟩,⟨Z1090,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78),Z1090,Z1090⟩,⟨Z1625,(zp false [3,6,51] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u56 Z2647 56),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u8 Z363 8),(zb 42 4 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1199,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78),Z1199,Z1199⟩,⟨Z1882,(zp false [3,53,57] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2851 56),(zp false [30,39,51] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1353,(zp true [19,59,62] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2197,(zp false [6,23,30] [] 0 0 (by decide)),Z2197,Z2197⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R u56 (zu 63 0 [62,59,55] (by decide)) 56),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z995,(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),Z995,Z995⟩,⟨Z1574,(zp false [20,23] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.2.1.1.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 20 5 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1144,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1144,Z1144⟩,⟨Z1660,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z1660,Z1660⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 53 4 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1249 u120 120),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u102 Z1981 102),(zp false [5,17,39] [] 0 0 (by decide)),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨bk113.2.2.2.2.1.1,(zp false [39,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1400,(R (zp true [21,59,62] [] 0 0 (by decide)) u22 22),Z1400,Z1400⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,30,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R u112 (zu 63 1 [59,47,31] (by decide)) 112),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1016,(zp true [11,31,35] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1590,(zp false [23,57] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,33,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u102 Z283 102),(zb 29 1 (by decide)),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1163,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1163,Z1163⟩,⟨(R u102 Z1774 102),(zp false [3,23,51] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u102 Z2777 102),(zp false [23,51,54] [] 0 0 (by decide)),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z500,(zb 59 1 (by decide)),Z500,Z500⟩,⟨Z1286,(zp true [14,35,41] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2028,(zp false [5,30,39] [] 0 0 (by decide)),Z2028,Z2028⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z883,(zp true [26,41] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1421,(zp true [22,35,38] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk109.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 5 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1042,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z1042,Z1042⟩,⟨Z1609,(zp false [3,5,20] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z346,(zb 35 2 (by decide)),Z346,Z346⟩,⟨Z1182,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),Z1182,Z1182⟩,⟨Z1858,(zp false [3,30,39] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2832,(zp false [24,51,53] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 62 5 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u30 Z1312 30),(zp true [19,22,28] [] 0 0 (by decide)),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u102 Z2076 102),(zp false [6,17,23] [] 0 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨Z930,(zp true [35,61] [32] 0 1 (by decide)),Z930,Z930⟩,⟨Z1437,(zp true [26,61,62] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u30 (zu 61 0 [53,45,29] (by decide)) 30)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zu 62 1 [63,54,30] (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z982,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z982,Z982⟩,⟨Z1518,(zp false [3,54] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z182,(zb 17 4 (by decide)),Z182,Z182⟩,⟨Z1122,(R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1122,Z1122⟩,⟨(R u30 Z1629 30),(zp false [3,9,39] [] 0 0 (by decide)),(R u30 Z1629 30),(R u30 Z1629 30)⟩,⟨Z2663,(zp false [20,39,51] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(m.conC 10 (by decide)),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u56 Z1208 56),(zp true [14,19,26] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1887,(zp false [3,57,63] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2855 56),(zp false [30,53,63] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1358 u94 94),(R (zp true [21,22,31] [] 0 0 (by decide)) u22 22),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2204 u110 110),(zp false [6,23,53] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(zu 59 0 [57,63,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 63 0 [61,59,31] (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z999,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),Z999,Z999⟩,⟨Z1578,(zp false [20,33] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 24 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1148,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp false [3,18,54] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.2.2.1.1.1,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z455,(zb 55 1 (by decide)),Z455,Z455⟩,⟨(R (R Z1253 u72 72) u120 120),(zp true [14,22,41] [] 0 0 (by decide)),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R u102 Z1990 102) u110 110),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨bk113.2.2.2.2.2.2,(zp false [51,53,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1407 u92 92),(zp true [22,25,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1022,(zp true [11,41,59] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1594,(zp false [30,53] [40] 1 0 (by decide)),Z1594,Z1594⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u8 Z303 8),(zb 30 0 (by decide)),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1167,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2782 u120 120),(zp false [23,53,57] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(zb 59 4 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1293,(zp true [14,41,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2038,(zp false [5,33,54] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R Z906 u22 22),(zp true [28,31] [32] 0 1 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1425,(zp true [25,35,59] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [9,20,63] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 7 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1065 u22 22),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1613,(zp false [3,5,39] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.2.1.2.1.1,(zp false [18,30,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z350 u72 72),(zb 38 0 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1186,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z1863,(zp false [3,33,39] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2836 u120 120),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1316,(zp true [19,26,41] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,17,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z934,(zp true [38,61] [32] 0 1 (by decide)),Z934,Z934⟩,⟨(R u30 Z1467 30),(zp true [31,35,59] [] 0 0 (by decide)),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z986,(zp true [11,14,19] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u30 Z1532 30),(zp false [6,20] [40] 1 0 (by decide)),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 18 2 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1128,(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1128,Z1128⟩,⟨(R u30 Z1636 30),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R Z2675 u120 120),(zp false [20,53,63] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 51 1 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u8 Z1218 8),(zp true [14,19,38] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp false [5,6,23] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2859 56),(zp false [33,39,54] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1362,(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),Z1362,Z1362⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R u112 (zu 63 1 [62,61,47] (by decide)) 112),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1003,(zp true [11,22,35] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1582,(zp false [20,54] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 26 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1152,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z1152,Z1152⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,20,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z480 u14 14),(zb 55 4 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1267,(zp true [14,26,59] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R (R u102 Z1994 102) u110 110),(zp false [5,23,51] [] 0 0 (by decide)),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2959,(zp false [53,54,63] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [22,25] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1411 u92 92),(zp true [22,26,31] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1031,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78),Z1031,Z1031⟩,⟨Z1601,(zp false [51,53] [40] 1 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,51,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z320,(zb 33 0 (by decide)),Z320,Z320⟩,⟨Z1173,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78),Z1173,Z1173⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2795 56),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z511 u78 78),(m.conC 7 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1302,(zp true [14,59,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R Z2046 u111 111),(zp false [5,51,53] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z921,(zp true [31,38] [32] 0 0 (by decide)),Z921,Z921⟩,⟨Z1429,(zp true [25,59,62] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk45.1.2.2.1.1,(zp false [9,23,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨Z139,(zb 9 0 (by decide)),Z139,Z139⟩,⟨Z1071,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78),Z1071,Z1071⟩,⟨Z1617,(zp false [3,5,63] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zb 38 4 (by decide)),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1190,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z1870,(zp false [3,39,54] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u56 Z2842 56),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1321,(zp true [19,31,35] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,18,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z958,(zp true [59,61] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1503,(zp true [31,59,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.sepC 63 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z991,(zp true [11,19,31] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u30 (R (R Z1544 u14 14) u22 22) 30),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u30 (R (R Z1544 u14 14) u22 22) 30),(R u30 (R (R Z1544 u14 14) u22 22) 30)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,23,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z194,(zb 20 1 (by decide)),Z194,Z194⟩,⟨Z1137,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z1137,Z1137⟩,⟨(R u30 Z1640 30),(zp false [3,17,54] [] 0 0 (by decide)),(R u30 Z1640 30),(R u30 Z1640 30)⟩,⟨(R Z2680 u120 120),(zp false [23,24,51] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z406,(zb 53 0 (by decide)),Z406,Z406⟩,⟨Z1228,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),Z1228,Z1228⟩,⟨(R u102 Z1973 102),(zp false [5,6,51] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2893,(zp false [39,51,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z750,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),Z750,Z750⟩,⟨Z1385,(R (zp true [21,28,59] [] 0 0 (by decide)) u22 22),Z1385,Z1385⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R u112 (zu 63 1 [62,47,31] (by decide)) 112),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1007,(zp true [11,26,38] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1586,(zp false [23,39] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.2.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 27 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1159,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨(R Z1756 u38 38),(zp false [3,20,54] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R (R Z2759 u22 22) u38 38),(zp false [23,39,54] [] 0 0 (by decide)),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨Z488,(zb 57 3 (by decide)),Z488,Z488⟩,⟨Z1279,(zp true [14,31,35] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2020,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2020,Z2020⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [22,59] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1417,(zp true [22,28,31] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,57,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 10 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1038,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),Z1038,Z1038⟩,⟨Z1605,(zp false [53,54] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨Z2574,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z342,(zb 33 4 (by decide)),Z342,Z342⟩,⟨Z1178,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78),Z1178,Z1178⟩,⟨Z1849,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z1849,Z1849⟩,⟨Z2827,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 62 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1307,(R (zp true [19,21,28] [] 0 0 (by decide)) u22 22),Z1307,Z1307⟩,⟨(R u56 Z2055 56),(zp false [5,53,54] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z926,(zp true [31,62] [16] 1 0 (by decide)),Z926,Z926⟩,⟨Z1433,(zp true [26,31,38] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u30 (zu 61 0 [60,53,29] (by decide)) 30)⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 9 4 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1078,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78),Z1078,Z1078⟩,⟨Z1621,(zp false [3,6,23] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u56 Z2634 56),(zp false [20,23,54] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u8 Z359 8),(zb 41 3 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1194,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1194,Z1194⟩,⟨Z1877,(zp false [3,51,54] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2846 56),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z606,(R (R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u22 22) u78 78),Z606,Z606⟩,⟨(R u30 Z1326 30),(zp true [19,35,59] [] 0 0 (by decide)),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2178,(zp false [6,20,39] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.2.1.1⟩,⟨⟨Z967,(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z967,Z967⟩,⟨Z1507,(zp true [41,59,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(zp false [9,51,63] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 62 1 [63,60,54] (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z972,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z972,Z972⟩,⟨(R Z1515 u94 94),(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z176,(zb 17 1 (by decide)),Z176,Z176⟩,⟨Z1091,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1091,Z1091⟩,⟨(R u30 Z1626 30),(zp false [3,6,53] [] 0 0 (by decide)),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2648,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(zb 44 1 (by decide)),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1200,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),Z1200,Z1200⟩,⟨Z1884,(zp false [3,53,63] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2852 56),(zp false [30,39,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [13,26] [32] 0 0 (by decide)) u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2201,(zp false [6,23,33] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zu 63 0 [62,59,31] (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z996,(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),Z996,Z996⟩,⟨Z1575,(zp false [20,24] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 22 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1145 u94 94),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp false [3,18,30] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk49.2.2.1.2.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 53 5 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨(R (R Z1250 u72 72) u120 120),(zp true [14,22,28] [] 0 0 (by decide)),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u102 Z1982 102),(zp false [5,18,51] [] 0 0 (by decide)),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨bk113.2.2.2.1.2.1,(zp false [39,54,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1401,(zp true [22,25,26] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,33,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 59 1 [57,63,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1018,(zp true [11,35,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1591,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1591,Z1591⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u102 Z292 102),(zb 29 2 (by decide)),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1164,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1164,Z1164⟩,⟨(R u102 Z1775 102),(zp false [3,23,53] [] 0 0 (by decide)),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2778,(zp false [23,51,57] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z501,(zb 59 2 (by decide)),Z501,Z501⟩,⟨Z1287,(zp true [14,35,59] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2029,(zp false [5,30,51] [] 0 0 (by decide)),Z2029,Z2029⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z898,(zp true [26,61] [32] 0 1 (by decide)),Z898,Z898⟩,⟨Z1422,(zp true [22,38,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.1.1,(zp false [9,17,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 5 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1062,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z1062,Z1062⟩,⟨Z1610,(zp false [3,5,23] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z347 u72 72),(zb 35 3 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1183,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78),Z1183,Z1183⟩,⟨Z1859,(zp false [3,30,51] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2833,(zp false [24,51,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u30 Z1313 30),(zp true [19,22,35] [] 0 0 (by decide)),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u112 (R u102 Z2077 102) 112),(zp false [6,17,30] [] 0 0 (by decide)),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z931,(zp true [35,62] [32] 0 1 (by decide)),Z931,Z931⟩,⟨Z1438,(zp true [28,31,38] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zu 62 1 [60,54,30] (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z983,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78),Z983,Z983⟩,⟨(R u30 Z1520 30),(zp false [3,63] [40] 1 0 (by decide)),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨bk49.1.2.1.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z187,(zb 17 5 (by decide)),Z187,Z187⟩,⟨Z1124,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1124,Z1124⟩,⟨Z1630,(zp false [3,9,63] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2664,(zp false [20,39,53] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(zb 48 0 (by decide)),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1209 8),(zp true [14,19,28] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1888,(zp false [5,6,17] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2856 56),(zp false [30,54,63] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1359 u92 92) u94 94),(R (zp true [21,25,28] [] 0 0 (by decide)) u22 22),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2206 u110 110),(zp false [6,23,54] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(zu 59 0 [57,51,27] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u56 (zu 63 0 [61,55,31] (by decide)) 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1000,(R (zp true [11,21,62] [] 0 0 (by decide)) u22 22),Z1000,Z1000⟩,⟨Z1579,(zp false [20,39] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.1.1.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 24 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1149,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z1149,Z1149⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,18,63] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z459,(zb 55 2 (by decide)),Z459,Z459⟩,⟨Z1254,(zp true [14,22,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R (R u102 Z1991 102) u110 110),(zp false [5,23,30] [] 0 0 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2942,(zp false [51,54,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1408 u92 92),(zp true [22,25,61] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,51,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1025,(zp true [11,41,61] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1597,(zp false [30,54] [40] 1 0 (by decide)),Z1597,Z1597⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,39,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 30 1 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1168,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1168,Z1168⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2787,(zp false [23,53,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z508 u78 78),(m.conC 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1296,(zp true [14,41,61] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2041,(zp false [5,39,51] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z907,(zp true [31,35] [16] 1 0 (by decide)),Z907,Z907⟩,⟨Z1426,(zp true [25,35,62] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,23,24] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 7 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1067 u22 22),(R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1614,(zp false [3,5,51] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.1.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zb 38 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1187,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z1866,(zp false [3,33,54] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2837 u120 120),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z559,(zp true [11,31] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u30 Z1318 30),(zp true [19,26,61] [] 0 0 (by decide)),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,17,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z936,(zp true [41,59] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u30 Z1468 30),(zp true [31,38,59] [] 0 0 (by decide)),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,30,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z988,(zp true [11,14,35] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),(zp false [6,54] [40] 1 0 (by decide)),(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z191,(zb 18 3 (by decide)),Z191,Z191⟩,⟨Z1131,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1131,Z1131⟩,⟨(R u30 (R u16 Z1637 16) 30),(zp false [3,17,30] [] 0 0 (by decide)),(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R Z2676 u120 120),(zp false [20,54,63] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u8 Z372 8),(zb 51 3 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u56 Z1219 56),(zp true [14,19,59] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u56 Z2864 56),(zp false [33,53,63] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1365,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zu 63 1 [62,61,31] (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1004,(zp true [11,22,38] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1583,(zp false [20,57] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 26 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1153,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z1153,Z1153⟩,⟨Z1731,(zp false [3,20,33] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,33,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z483,(zb 57 0 (by decide)),Z483,Z483⟩,⟨Z1275,(zp true [14,26,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R (R u102 Z1995 102) u110 110),(zp false [5,23,54] [] 0 0 (by decide)),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [22,31] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1414,(zp true [22,26,38] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,53,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 0 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1034,(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1034,Z1034⟩,⟨Z1602,(zp false [51,54] [40] 1 0 (by decide)),Z1602,Z1602⟩,⟨bk113.2.1.1.1.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z326,(zb 33 1 (by decide)),Z326,Z326⟩,⟨Z1175,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78),Z1175,Z1175⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2796 56),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z512,(zb 61 4 (by decide)),Z512,Z512⟩,⟨Z1304,(zp true [14,61,62] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R Z2047 u111 111),(zp false [5,51,54] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z922,(zp true [31,41] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1430,(zp true [26,28,31] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 9 1 (by decide)),Z141,Z141⟩,⟨Z1072,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78),Z1072,Z1072⟩,⟨Z1618,(zp false [3,6,17] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,53,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z356 8),(zb 38 5 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1191,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z1873,(zp false [3,39,57] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2843 56),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z579,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),Z579,Z579⟩,⟨Z1322,(zp true [19,31,59] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2155,(zp false [6,18,51] [] 0 0 (by decide)),Z2155,Z2155⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z959,(zp true [61,62] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1504,(zp true [35,38,61] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨(R u112 Z2478 112),(zp false [9,51,53] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 63 0 [62,61,59] (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z992,(zp true [11,19,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u30 (R (R Z1545 u14 14) u22 22) 30),(zp false [17,54] [40] 1 0 (by decide)),(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u30 (R (R Z1545 u14 14) u22 22) 30)⟩,⟨bk113.1.1.2.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 20 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1140,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z1140,Z1140⟩,⟨(R u30 (R u16 Z1641 16) 30),(zp false [3,17,63] [] 0 0 (by decide)),(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨Z2681,(zp false [23,24,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1229,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1229,Z1229⟩,⟨(R u102 Z1975 102),(zp false [5,6,53] [] 0 0 (by decide)),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨bk49.2.2.2.1.1,(zp false [39,51,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z764,(R (R (zp true [13,59] [16] 0 0 (by decide)) u14 14) u78 78),Z764,Z764⟩,⟨Z1397,(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,30,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 59 1 [58,57,63] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R u112 (zu 63 1 [61,59,47] (by decide)) 112),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1008,(zp true [11,26,41] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1587,(zp false [23,51] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,30,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z244,(zb 27 3 (by decide)),Z244,Z244⟩,⟨Z1160,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨(R u102 Z1768 102),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u102 Z2768 102),(zp false [23,39,57] [] 0 0 (by decide)),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z489,(zb 57 5 (by decide)),Z489,Z489⟩,⟨Z1281,(zp true [14,31,38] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2021,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2021,Z2021⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [22,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1418,(zp true [22,31,38] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.2.1.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk45.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 3 4 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R Z1039 u92 92),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1606,(zp false [3,5,6] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨Z2575,(zp false [18,23,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z343,(zb 33 5 (by decide)),Z343,Z343⟩,⟨Z1179,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78),Z1179,Z1179⟩,⟨Z1850,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),Z1850,Z1850⟩,⟨Z2828,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 62 2 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u30 Z1308 30),(R (zp true [19,21,31] [] 0 0 (by decide)) u22 22),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u8 Z2056 8),(zp false [5,53,63] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z927,(zp true [31,62] [32] 0 1 (by decide)),Z927,Z927⟩,⟨Z1434,(zp true [26,31,62] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨(R u45 Z2312 45),(zp false [9,24,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u30 (zu 61 0 [63,57,29] (by decide)) 30)⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 9 5 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1082,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78),Z1082,Z1082⟩,⟨Z1622,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z1622,Z1622⟩,⟨(R u56 Z2640 56),(zp false [20,23,57] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u8 Z360 8),(zb 41 4 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1195,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),Z1195,Z1195⟩,⟨Z1878,(zp false [3,51,57] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R u56 Z2847 56),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1341,(zp true [19,35,62] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2179,(zp false [6,20,51] [] 0 0 (by decide)),Z2179,Z2179⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z968,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z968,Z968⟩,⟨Z1509,(zp true [41,59,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(zp false [9,53,54] [] 0 0 (by decide)),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
