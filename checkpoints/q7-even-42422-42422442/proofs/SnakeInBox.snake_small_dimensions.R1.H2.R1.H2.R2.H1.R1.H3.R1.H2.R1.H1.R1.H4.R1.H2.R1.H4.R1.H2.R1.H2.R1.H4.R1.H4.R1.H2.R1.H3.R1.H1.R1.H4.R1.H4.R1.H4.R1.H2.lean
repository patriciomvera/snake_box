import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s35665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 8707800041680603316260) (lf 57349)) (node (lf 7315365925) (lf 1008916280780783688) (lf 7315365925) (lf 7315365925)) (node (lf 99135754527527676485877768) (lf 9150449853951027707962) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 127557509644348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171593) (lf 3490139) (lf 1071953475719888944) (lf 1171593)) (node (lf 16443023509) (lf 8855256894083166552088) (lf 16443023509) (lf 16443023509)) (node (lf 696403) (lf 8265096218100487585864) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 747672308961034248) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822190145161560200) (lf 837753098071392280) (lf 8707908145663846449220) (lf 7969822190145161560200)) (node (lf 136902151184537) (lf 7379535385880762466334) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711884953) (lf 122606285127700) (lf 16711884953) (lf 16711884953)) (node (lf 66528306077753) (lf 765693304540315668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120682653817520134) (lf 107214598144054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702576) (lf 954855485617045544) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 140752454991910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358969537) (lf 17181179964) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 936839987327369254) (lf 1006706695)) (node (lf 12819161231) (lf 1080977173353726030) (lf 12819161231) (lf 12819161231)) (node (lf 5167996939) (lf 8855364999165921312826) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 1004417079266902084) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3309929) (lf 1153049059767681072) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 8855301930079440338968) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098997070630109332) (lf 1144030862041055308) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818464107210014928) (lf 1153018270757289992) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 34636696870927) (lf 1116999920173121560) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001260109995) (lf 8265042151815214858270) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 116009886548010) (lf 2056415) (lf 2056415)) (node (lf 9445854497302006923448) (lf 1062939682751217700) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 26940786663433) (lf 900822190994817082) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933327044768) (lf 9372026945722454507560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16443613413) (lf 1071972721200316458) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 1071984265401319528) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209157) (lf 3342661) (lf 8560118005998136262698) (lf 40133852209157)) (node (lf 12953460905) (lf 1117024659922944112) (lf 12953460905) (lf 12953460905)) (node (lf 100949364644900102929465358) (lf 9371846814931498893376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 140753059340392) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080579607) (lf 3252619) (lf 8560226100085774745656) (lf 2080579607)) (node (lf 1515577) (lf 8265069170114444247064) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 950340894362599432) (lf 2023641) (lf 2023641)) (node (lf 16712114419) (lf 7674728314962298044424) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805829785) (lf 1080971123556745246) (lf 10805829785) (lf 10805829785)) (node (lf 34638576148511) (lf 819747496258879528) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 129757338665068) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 1062942981286101034) (lf 16846250171) (lf 16846250171))) (node (node (lf 97318121824421) (lf 1144016568389681187) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 9150449851752004452406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1071979318672736304) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 7231889378995314442276) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900812294652502150) (lf 3490127) (lf 8707800044979138199594) (lf 900812294652502150)) (node (lf 12550856883) (lf 7084306412609045069848) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 8855446067257749012544) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 1044923083607834632) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 3506559) (lf 140753058463804) (lf 1253401)) (node (lf 12416639129) (lf 7600815249972386922526) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 1004417075240370184) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 8560027918612425900046) (lf 8523800691) (lf 8523800691))) (node (node (lf 303139) (lf 1080971124227833896) (lf 303139) (lf 303139)) (node (lf 140200551866551) (lf 7379562412976084877352) (lf 140200551866551) (lf 140200551866551)) (node (lf 876647) (lf 1004417077119418404) (lf 876647) (lf 876647)) (node (lf 115457101795695841518534718) (lf 1044932980823097394) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8560118009301034123428) (lf 1008911880586788928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503843527) (lf 8265096208204882935862) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 950367285863284792) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473689) (lf 8560118002699601379364) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 1153051257985663012) (lf 77978150488493595035746308)) (node (lf 16040468651) (lf 1144024267454660680) (lf 16040468651) (lf 16040468651)) (node (lf 128107132035269) (lf 7822320309438543102010) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 130856849883196) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14027071631) (lf 3440993) (lf 8560145030894435418160) (lf 14027071631)) (node (lf 134152365310100) (lf 7379535382582227583000) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728707) (lf 8855446071655795523656) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 6494019600652427411464) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3959676955) (lf 900809545872900120) (lf 1153049061915164752) (lf 3959676955)) (node (lf 34638710399027) (lf 9371783745845017919518) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 1004399483859370004) (lf 761931) (lf 761931)) (node (lf 113643491687329514818043960) (lf 855765297222090772) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15503532199) (lf 1008906383028650038) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744825) (lf 1144006672785178664) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 950360687853895722) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 1062953976402378814) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 6789194546121779052586) (lf 4764852231)) (node (lf 855780697633505422) (lf 1008922877850550356) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947140) (lf 9371900854828492554298) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712141) (lf 1098994320709419076) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46730922074131) (lf 3285391) (lf 8707691962986127622194) (lf 46730922074131)) (node (lf 101717107957927) (lf 7600959361861928157208) (lf 101717107957927) (lf 101717107957927)) (node (lf 974937) (lf 1144046255204073548) (lf 974937) (lf 974937)) (node (lf 9445818463007429755056) (lf 7674674271766769500168) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10551960982613777367054) (lf 819744752982736926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998013082) (lf 954849988058906654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728667) (lf 122607493185586) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 792724804620124198) (lf 8523833451) (lf 8523833451))) (node (node (lf 57727112241161) (lf 107214866579514) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 7600896327959819272246) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 140751649718314) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 140753461575790) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869319544422404) (lf 3408201) (lf 882798990016872490) (lf 79791760605869319544422404)) (node (lf 16174817457) (lf 1144050657881211000) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125297862) (lf 1080969471202000960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584177088541540430) (lf 140753864646772) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2080563207) (lf 3449251) (lf 1062953972912341052) (lf 2080563207)) (node (lf 31339772715033) (lf 8855392002071987912728) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 950352988990685192) (lf 1728663) (lf 1728663)) (node (lf 16712114405) (lf 8707800026287440527368) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100813471) (lf 878301994170105896) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405495) (lf 8855256902879259574312) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 17181597856) (lf 1843297) (lf 1843297)) (node (lf 17248985325) (lf 828759099197292592) (lf 17248985325) (lf 17248985325))) (node (node (lf 101716705222823) (lf 900825483422728227) (lf 101716705222823) (lf 101716705222823)) (node (lf 1026937276696404162) (lf 7822320307239519846454) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642343) (lf 950360688390766642) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162383) (lf 8781415881189735350308) (lf 3162383) (lf 3162383)))) (node (node (node (lf 43432789794823) (lf 3391829) (lf 6789203556619568693296) (lf 43432789794823)) (node (lf 16308986035) (lf 7822176175558769311768) (lf 16308986035) (lf 16308986035)) (node (lf 12396716465226540220488) (lf 9372026958916594040896) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946257) (lf 6272631650169745866760) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573011789929414664) (lf 107214597963811) (lf 140753461166140) (lf 10330573011789929414664)) (node (lf 136902151184567) (lf 9371702681051725103134) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 1098994316682887176) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 1153018271159943182) (lf 17114800375) (lf 17114800375))) (node (node (lf 1351843) (lf 837769597188259894) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 8265006128515753967656) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1071979317867429924) (lf 1925349) (lf 1925349)) (node (lf 141304358953151) (lf 936849888300892216) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8855446061760190873654) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 1044957721445335096) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 882795691481989156) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 106663500726406) (lf 3277107) (lf 792724797909237798) (lf 106663500726406)) (node (lf 12819243151) (lf 116561319460940) (lf 12819243151) (lf 12819243151)) (node (lf 7969930299079227113608) (lf 9371846811632964010042) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 109412288176133265261412394) (lf 17181696060) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1450145) (lf 3539297) (lf 8560172052492199690288) (lf 1450145)) (node (lf 31339772796967) (lf 8264979098121896673304) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 9372026963314640552008) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 8560054936911655288840) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671579283) (lf 927831143637172248) (lf 1153052362060709992) (lf 10671579283)) (node (lf 67624059232307) (lf 7822284265248361283614) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007699) (lf 1004417076045676564) (lf 1007699) (lf 1007699)) (node (lf 141303956299961) (lf 765702107344224292) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15503515783) (lf 1080963973643788342) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 9150512894450206359592) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693605) (lf 1004407181917274154) (lf 7315693605) (lf 7315693605)) (node (lf 17248952513) (lf 1044942876427747396) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 7674638261661448142890) (lf 11208302727)) (node (lf 1071961176731336846) (lf 1144030866671910996) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12249124504285601153092) (lf 9150666026733141884986) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177957) (lf 1044957723055947856) (lf 16175177957) (lf 16175177957))) (node (node (lf 1243039678253408260) (lf 3457393) (lf 882806686598266936) (lf 1243039678253408260)) (node (lf 135802505322675) (lf 9150485864056349065240) (lf 135802505322675) (lf 135802505322675)) (node (lf 778263) (lf 8855446078252865290324) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 882780298319200264) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140627843104918) (lf 900809546275553310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 173727132655674) (lf 8855364983772758523934) (lf 173727132655674) (lf 173727132655674)) (node (lf 1126021966727823514) (lf 122608298491966) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2089211) (lf 792727003643379754) (lf 2089211) (lf 2089211))) (node (node (lf 31338833158153) (lf 1008908582051905594) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 9150422830154240180278) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 122607358148656) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 6789149506826970382372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11342520455) (lf 3391821) (lf 1071950177185005610) (lf 11342520455)) (node (lf 16174686377) (lf 7084261376612771282968) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 8265069192104676802624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 7674485120582419595272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 3187075) (lf 1062957271447273532) (lf 10268893319)) (node (lf 66524816023593) (lf 9150593950447406153752) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 116007604027400) (lf 2023623) (lf 2023623)) (node (lf 16443547861) (lf 8707908112678497615880) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100813465) (lf 864783498371137576) (lf 15100813465) (lf 15100813465)) (node (lf 12953575607) (lf 7379535391378320605224) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 1004396186398179364) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16779215084) (lf 936845490254381104) (lf 16779215084) (lf 16779215084))) (node (node (lf 101716705222821) (lf 105564055633984) (lf 101716705222821) (lf 101716705222821)) (node (lf 6912811079) (lf 9371846809433940754486) (lf 6912811079) (lf 6912811079)) (node (lf 66528037642281) (lf 1044951123972915250) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 7010555471708161441828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10671480967) (lf 3359063) (lf 8560118009296671146032) (lf 10671480967)) (node (lf 12416606357) (lf 9371702677753190219800) (lf 12416606357) (lf 12416606357)) (node (lf 14027448521) (lf 1080973869248512072) (lf 14027448521) (lf 14027448521)) (node (lf 62129856716849) (lf 7010501413119470108680) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573028832560971784) (lf 734173610880778264) (lf 8560226103384309628990) (lf 10330573028832560971784)) (node (lf 12953526441) (lf 819741998700740638) (lf 12953526441) (lf 12953526441)) (node (lf 14564368585) (lf 1004392886386851854) (lf 14564368585) (lf 14564368585)) (node (lf 16577880247) (lf 140747018305550) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351717) (lf 864791194952532022) (lf 1351717) (lf 1351717)) (node (lf 9371810785588751548574) (lf 900812289551695912) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925351) (lf 1004399485067329574) (lf 1925351) (lf 1925351)) (node (lf 9445881521099197104318) (lf 140749837697080) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 4094042155) (lf 1144019869408149568) (lf 4094042155) (lf 4094042155)) (node (lf 57729259986953) (lf 9372026953419035902006) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 140751649833016) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522847) (lf 140748494700580) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 2483200005) (lf 3178809) (lf 7010591501604692099110) (lf 2483200005)) (node (lf 16040419495) (lf 139648916504652) (lf 16040419495) (lf 16040419495)) (node (lf 8560262142083443753096) (lf 1080966172667117626) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1044957721847988286) (lf 15906726059) (lf 15906726059))) (node (node (lf 14027071625) (lf 3342691) (lf 8707800048277673082928) (lf 14027071625)) (node (lf 34638307680295) (lf 864774696439644184) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974708232082422267924) (lf 1080977167783411788) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057660081) (lf 7231916385199915925512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269909) (lf 1008895936929988632) (lf 1269909) (lf 1269909)) (node (lf 94905178124558541550600218) (lf 9371810767442782191646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 140752454844436) (lf 1007643) (lf 1007643)) (node (lf 9445854497302812360920) (lf 855774099891798052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31338833174565) (lf 1144021519950659638) (lf 31338833174565) (lf 31338833174565)) (node (lf 869299194036617376) (lf 9371900844932887904296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906709733) (lf 1004417077522071594) (lf 15906709733) (lf 15906709733)) (node (lf 141303956119745) (lf 1044949473497514064) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 9002803834970951778346) (lf 13356032135)) (node (lf 7583703081) (lf 1144037459110920227) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 7822320312737077985344) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856929871) (lf 140751650029648) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1253525) (lf 3195253) (lf 140749836877880) (lf 1253525)) (node (lf 9076653869361651925142) (lf 1008889885857775640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038938879508502) (lf 9372026969911710318676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306045013) (lf 1071931485487333384) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10805829785) (lf 954870333990141982) (lf 10805829785) (lf 10805829785)) (node (lf 69823350956091) (lf 9372026940224896368670) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 116012436684880) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 855777398426681386) (lf 17114816755) (lf 17114816755))) (node (node (lf 57728186064937) (lf 1080966176089964602) (lf 57728186064937) (lf 57728186064937)) (node (lf 42336097181701) (lf 7600923349557583544374) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 1004417077924724784) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 6494019616045590200356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342651529) (lf 3359055) (lf 7674728333653995716650) (lf 11342651529)) (node (lf 11289668611578869858322) (lf 8855148807692109463576) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843434573) (lf 8265096213702441074752) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 792721504474628104) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546503) (lf 3383707) (lf 1062963868517138492) (lf 10671546503)) (node (lf 11511308769138242404392) (lf 6715371534432717832222) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777753) (lf 1004410478170505224) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 87970460172302) (lf 8121147507) (lf 8121147507))) (node (node (lf 12953329817) (lf 107213658619944) (lf 12953329817) (lf 12953329817)) (node (lf 17114341567) (lf 8264979106917989695528) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976446263456) (lf 116009483075620) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884496544902529118) (lf 1098975076840013872) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128105521160357) (lf 927848738507571264) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 1116992771199696950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 140752455090226) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326229) (lf 8707655926492527198244) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13892837519) (lf 3490135) (lf 882802288551755824) (lf 13892837519)) (node (lf 16443138197) (lf 819738700165857304) (lf 16443138197) (lf 16443138197)) (node (lf 15101206729) (lf 8265069196502723313736) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 8707601867903835865096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969714099905612644488) (lf 819744752580083736) (lf 8560226106682844512324) (lf 7969714099905612644488)) (node (lf 16711622825) (lf 8855256897381701435422) (lf 16711622825) (lf 16711622825)) (node (lf 16711950553) (lf 1004403881503293454) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 792721505279934484) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 900819991971561526) (lf 1368103) (lf 1368103)) (node (lf 35738356228145) (lf 8855337967672552390696) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 1044951123167608870) (lf 1925315) (lf 1925315)) (node (lf 17249067249) (lf 127554087092284) (lf 17249067249) (lf 17249067249))) (node (node (lf 7315365931) (lf 927851487487967304) (lf 7315365931) (lf 7315365931)) (node (lf 57729259970569) (lf 7600923351756606799930) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 122608700391484) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 8560172045895129923620) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 8707908128071660404772) (lf 155653)) (node (lf 11879669927) (lf 1080973874818842696) (lf 11879669927) (lf 11879669927)) (node (lf 99135754527527676485861384) (lf 9371810782835944980538) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063144) (lf 127558314950716) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1319055) (lf 3318163) (lf 1098975073886765104) (lf 1319055)) (node (lf 101167016476820) (lf 9150404799263056248856) (lf 101167016476820) (lf 101167016476820)) (node (lf 942163) (lf 8855392028460266979400) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 7674593206973476683784) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 878304192119652376) (lf 1153049061109858372) (lf 1269787)) (node (lf 136901614182553) (lf 8264979101420431556638) (lf 136901614182553) (lf 136901614182553)) (node (lf 9150593986187708924056) (lf 950350790772703252) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496543863466164312) (lf 8707628896098669903892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10847144912192639614982) (lf 927848737836482614) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047669808) (lf 1008898681950797864) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 950356289807319082) (lf 1876069) (lf 1876069)) (node (lf 141304358904033) (lf 882809991307231294) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 1062940778772791334) (lf 2617319431)) (node (lf 16040583335) (lf 1117005970372755534) (lf 16040583335) (lf 16040583335)) (node (lf 5302214667) (lf 9371873833230728282170) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 1044951125180874820) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3342697) (lf 9003074054247129382960) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9150449835259330035736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 1080987063388209228) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8892402629997261095088) (lf 7674647250169005228040) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960965571011592206) (lf 1144003925751349272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855786745484361882) (lf 8855337962174994251806) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826971) (lf 122606956314666) (lf 1826971) (lf 1826971)) (node (lf 9445854496202495295672) (lf 1098968479770247204) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727649128487) (lf 900822184887869498) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027619828400288) (lf 7084387493895012302902) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906676933) (lf 1071979318270083114) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 140753058922600) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 8707691958588081111082) (lf 40134926082057)) (node (lf 1450153) (lf 1117024662070427760) (lf 1450153) (lf 1450153)) (node (lf 100949364644900102929432590) (lf 927847081589702720) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 140753059438696) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1677910023) (lf 3375481) (lf 8707800052675719594040) (lf 1677910023)) (node (lf 35737953558569) (lf 8855364980474223640600) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 1004392885984198664) (lf 1777815) (lf 1777815)) (node (lf 16712114419) (lf 8560172030501967134728) (lf 16712114419) (lf 16712114419))) (node (node (lf 106113677910169) (lf 1116999920575774750) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216705591) (lf 7600878305864728363048) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 130856850292846) (lf 1827023) (lf 1827023)) (node (lf 17249034485) (lf 1098971778305130538) (lf 17249034485) (lf 17249034485))) (node (node (lf 101716168335525) (lf 1144016570873266234) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 9371810780636921724982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1099000916437008432) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 7674611236765148987428) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2885804043) (lf 3244369) (lf 8707908131370195288106) (lf 2885804043)) (node (lf 12282388627) (lf 7379454317788934766616) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 9150593972437638709312) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 1062937482117349384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13745439023113) (lf 3539327) (lf 1071986461069115452) (lf 13745439023113)) (node (lf 16711622839) (lf 8264898036627138740254) (lf 16711622839) (lf 16711622839)) (node (lf 6510288969) (lf 1044951121154342920) (lf 6510288969) (lf 6510288969)) (node (lf 7986896951) (lf 1153011674090078222) (lf 7986896951) (lf 7986896951))) (node (node (lf 319523) (lf 1116999921246863400) (lf 319523) (lf 319523)) (node (lf 12819325087) (lf 864783492532666408) (lf 12819325087) (lf 12819325087)) (node (lf 942183) (lf 1044957720103157796) (lf 942183) (lf 942183)) (node (lf 141304358985975) (lf 101165807665208) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 8560081976655523119240) (lf 1008911876090257472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 8855392018564662329398) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404873) (lf 950373882933149752) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490073) (lf 8707691955289546227748) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1153052357497307172) (lf 1204359)) (node (lf 12819243175) (lf 1144024269602144328) (lf 12819243175) (lf 12819243175)) (node (lf 128107668906181) (lf 8265042167208377647162) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052578913616040) (lf 134154579509308) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1319049) (lf 3473761) (lf 8707718983484380266544) (lf 1319049)) (node (lf 134152767963284) (lf 837753098675372056) (lf 134152767963284) (lf 134152767963284)) (node (lf 1990867) (lf 9150593976835685220424) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 765686707470549000) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302683) (lf 900827138058944536) (lf 9003074071839315427408) (lf 1302683)) (node (lf 34638710399019) (lf 7379562407478526738462) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007709) (lf 116008409333780) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 1062930883168141332) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 100616656707719) (lf 1008913531129298998) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691323553) (lf 7822347321140702724136) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 116009885728810) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 1071961175657136190) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 792726996932493354) (lf 4765048839)) (node (lf 1071961176731369638) (lf 1080980469741125716) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12249052440094493458500) (lf 8855446063959214129210) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129722662989) (lf 1099000917779185732) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 46730922074117) (lf 3342703) (lf 1062947375842558002) (lf 46730922074117)) (node (lf 105015777091751) (lf 7822320290746845429784) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 8855392031758801862734) (lf 729111) (lf 729111)) (node (lf 7986913395) (lf 8560117987306438590472) (lf 7986913395) (lf 7986913395))) (node (node (lf 86441664369572064459407374) (lf 878301993499017246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126002723126591642) (lf 1080950779504328734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 122607895838776) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 91270203015206) (lf 8523833403) (lf 8523833403))) (node (node (lf 31339370061861) (lf 927848738104918074) (lf 31339370061861) (lf 31339370061861)) (node (lf 614467) (lf 7822257256844736544822) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 140752455024682) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 140753864228980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083657170950) (lf 3424585) (lf 936842186350624810) (lf 9740205152083657170950)) (node (lf 1974449) (lf 6198817661073102192664) (lf 1974449) (lf 1974449)) (node (lf 8191291231262545068174) (lf 1116998268757835840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538450182222) (lf 140753864745076) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3691241495) (lf 3473785) (lf 1098982770468175932) (lf 3691241495)) (node (lf 66524279136297) (lf 9150539907251877609496) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827015) (lf 1004399483054063624) (lf 1827015) (lf 1827015)) (node (lf 16712114389) (lf 8781587002582412951560) (lf 16712114389) (lf 16712114389))) (node (node (lf 123708011454623) (lf 837761893560287267) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 9150404808059149271080) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600517712) (lf 17181696160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140754267570412) (lf 96767761154096) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 128104984289447) (lf 900825489529700416) (lf 128104984289447) (lf 128104984289447)) (node (lf 125358554259650) (lf 8265042165009354391606) (lf 125358554259650) (lf 125358554259650)) (node (lf 66527500755017) (lf 116010422599730) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211535) (lf 1153014974101405732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1215988393071165446) (lf 3424597) (lf 828759092486406192) (lf 1215988393071165446)) (node (lf 133603213631667) (lf 8264898033328603856920) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396716473473078771784) (lf 927851479636213832) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946225) (lf 6493992579054663139336) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560988180) (lf 107214866432035) (lf 140753863868476) (lf 10330573028832560988180)) (node (lf 101717107875993) (lf 6863008537417445982238) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973286937) (lf 140751649439752) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 7674674275065304383502) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368227) (lf 837769590745808950) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 8855301938875533361192) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 140751649669156) (lf 1990885) (lf 1990885)) (node (lf 141304358887615) (lf 1044936279357980728) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15772115115) (lf 1080969471201927232) (lf 15772115115) (lf 15772115115)) (node (lf 57729259987013) (lf 9150593966940080570422) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 1062965522885083192) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440927) (lf 936838887815741476) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1409359877) (lf 3359031) (lf 8560081975002093977638) (lf 1409359877)) (node (lf 16040583345) (lf 123158389325900) (lf 16040583345) (lf 16040583345)) (node (lf 8560226109437932765320) (lf 927843783054819386) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1004410481794383934) (lf 16040960235) (lf 16040960235))) (node (node (lf 1712289) (lf 3162467) (lf 8707746005082144538672) (lf 1712289)) (node (lf 34638441930791) (lf 8855274908481676066840) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 9372062992111659581512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 8707628889501600137224) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550660251) (lf 927848735823216664) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 8265006123018195828766) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 1044951121959649300) (lf 679963) (lf 679963)) (node (lf 141303956283625) (lf 792723705108496420) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322021408760414342) (lf 1080971125167358006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197695665) (lf 8265096200508301541416) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 950367284923760682) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 1062957274937262148) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 8560081977201117233194) (lf 13355786375)) (node (lf 1071961176328683662) (lf 1080987066810892384) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12249124504285802504260) (lf 9372026955618059157562) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 131957302051044) (lf 1062965524495695952) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268876947) (lf 3482023) (lf 1044936275599523896) (lf 10268876947)) (node (lf 135802505322663) (lf 9371846792941266337816) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 9150593983432754987092) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 936823494652952584) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140627843104910) (lf 900827138461597726) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 8855392005370522796062) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 107762877620292) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 801734202898137130) (lf 2056435) (lf 2056435))) (node (node (lf 57728185999397) (lf 1008908577555374138) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 9371783759039157452854) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1004407182319927344) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 747687702123823140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490004103) (lf 3440973) (lf 1098971775351881770) (lf 13490004103)) (node (lf 16174817457) (lf 7379409281792660979736) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 8855365002464456196160) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 7674512142180183867400) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282175639) (lf 3219847) (lf 1071964470836232252) (lf 12282175639)) (node (lf 66524816023577) (lf 9371954879332323426328) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 122604673794056) (lf 1630359) (lf 1630359)) (node (lf 2007269) (lf 8781695088973470040072) (lf 2007269) (lf 2007269))) (node (node (lf 1581217) (lf 878307491728326696) (lf 1581217) (lf 1581217)) (node (lf 106115691372703) (lf 837761894768394280) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 950356289404665892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17181868268) (lf 1044931881311469616) (lf 17181868268) (lf 17181868268))) (node (node (lf 97318121808009) (lf 107215269232704) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528711) (lf 954863182198439990) (lf 4899528711) (lf 4899528711)) (node (lf 62129453998121) (lf 1062965522482430002) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195157) (lf 7231916400593078714404) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3408215) (lf 8707691961886615994416) (lf 1171591)) (node (lf 16443187379) (lf 6863008534118911098904) (lf 16443187379) (lf 16443187379)) (node (lf 15101206735) (lf 1117002666804346952) (lf 15101206735) (lf 15101206735)) (node (lf 62129722695761) (lf 7231862342004387381256) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715631349897) (lf 878288798956634136) (lf 8781587032269226901566) (lf 101715631349897)) (node (lf 12953526425) (lf 7600878300367170224158) (lf 12953526425) (lf 12953526425)) (node (lf 16711885013) (lf 950352989393338382) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 7674728318260832927758) (lf 17114783975) (lf 17114783975))) (node (node (lf 10773348921001831055364) (lf 864791188510081078) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 7600959370658021179432) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1004403883113906214) (lf 1892547) (lf 1892547)) (node (lf 9445881518900173848766) (lf 104464342564924) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7315267627) (lf 1144021520621748288) (lf 7315267627) (lf 7315267627)) (node (lf 57729796874309) (lf 9372062982216054931510) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 140752455139384) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 8560145024297365651492) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 4630683653) (lf 3211577) (lf 8560118003799113007142) (lf 4630683653)) (node (lf 12819193999) (lf 139651063988300) (lf 12819193999) (lf 12819193999)) (node (lf 1663051) (lf 1144016568389828666) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1062972120357503038) (lf 16846282987) (lf 16846282987))) (node (node (lf 14027202721) (lf 3178857) (lf 9002947953457562779696) (lf 14027202721)) (node (lf 93694038668630720082395158) (lf 7600923333064909127704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 1008922871206674508) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 7674638242969750470664) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1319061) (lf 1008913529116033048) (lf 1319061) (lf 1319061)) (node (lf 94905178124557991190806554) (lf 900806791993557022) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608356753915930) (lf 116009483894820) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854497302812360888) (lf 882795697656070180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 22542605918217) (lf 864793393975787578) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119024) (lf 8855446054063609479208) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 1044951123436044330) (lf 16443580645) (lf 16443580645)) (node (lf 141303419248833) (lf 1062963872007028816) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 1153018273038991402) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 1144037461594194016) (lf 7583834161) (lf 7583834161)) (node (lf 61028197523471) (lf 8265042170506912530496) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574823) (lf 1062977069569114216) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295441557) (lf 3228021) (lf 7674701319752812838968) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 1080947480969445400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 9150666047623862812768) (lf 1777875) (lf 1777875)) (node (lf 1675405039932162148) (lf 140746615652360) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1319071) (lf 1008895937332641822) (lf 1319071) (lf 1319071)) (node (lf 35738356211743) (lf 6863008542915004121128) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 122609506451536) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 882798996190953514) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727649128457) (lf 1080966172667043898) (lf 57727649128457) (lf 57727649128457)) (node (lf 55531042086981) (lf 7822284278442500816950) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 1044957720908464176) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 6789167521225479897124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490135177) (lf 3408207) (lf 8560172049193664806954) (lf 13490135177)) (node (lf 11289920815357227327522) (lf 9371657641756916432920) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750412361) (lf 8855392024062220468288) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 87970057519112) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282224791) (lf 3408255) (lf 1071971067906097212) (lf 12282224791)) (node (lf 11511308769138242289688) (lf 6862945487022662680606) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510288981) (lf 936823494854443016) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 1062937482520002574) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813465) (lf 927848736896958504) (lf 15100813465) (lf 15100813465)) (node (lf 140200686117023) (lf 8855274917277769089064) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564909216) (lf 122606552842276) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 14093884496544902398014) (lf 140749300826160) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104447385737) (lf 954868685058244672) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 1144014369366573110) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 116010825252920) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375385) (lf 8781442902787499622436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1695887) (lf 3359067) (lf 936845484885508144) (lf 1695887)) (node (lf 12416491669) (lf 7600878297068635340824) (lf 12416491669) (lf 12416491669)) (node (lf 16174948553) (lf 8855365006862502707272) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 1153011673687425032) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7969822190145161576596) (lf 878301993096364056) (lf 8707800059272789360708) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 9150404802561591132190) (lf 16711622809) (lf 16711622809)) (node (lf 15101272217) (lf 122605076447246) (lf 15101272217) (lf 15101272217)) (node (lf 66528440393833) (lf 87970862825492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10846928731713944436742) (lf 900819985864613942) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 35738222010417) (lf 9150485872852442087464) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 1044957720237375526) (lf 1925283) (lf 1925283)) (node (lf 17249067233) (lf 129753110380604) (lf 17249067233) (lf 17249067233))) (node (node (lf 4094042149) (lf 954873083104755784) (lf 4094042149) (lf 4094042149)) (node (lf 57729796874249) (lf 7822284280641524072506) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 116012436029500) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 8707745998485074772004) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 8781695104366632828964) (lf 286725)) (node (lf 12819243179) (lf 1117002669690388552) (lf 12819243179) (lf 12819243179)) (node (lf 128106595147973) (lf 900822185156345914) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 129756532932668) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1450127) (lf 3375457) (lf 140749300006960) (lf 1450127)) (node (lf 134152768077988) (lf 9371765728147973521432) (lf 134152768077988) (lf 134152768077988)) (node (lf 679955) (lf 9150539933640156676168) (lf 679955) (lf 679955)) (node (lf 141303419363565) (lf 8560036922513145774088) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080595987) (lf 864780748853870616) (lf 8707908152260916215888) (lf 2080595987)) (node (lf 9150449853405433495704) (lf 8855274911780210950174) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 778333) (lf 950352989795991572) (lf 778333) (lf 778333)) (node (lf 13872496543863466164280) (lf 792714902304587796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282306727) (lf 954863187500105782) (lf 12282306727) (lf 12282306727)) (node (lf 1441187618913452080) (lf 1080956277062467624) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 1004399485335765034) (lf 7315726437) (lf 7315726437)) (node (lf 141304358904001) (lf 936853186835775550) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4764803079) (lf 3178813) (lf 1071947978161750054) (lf 4764803079)) (node (lf 16040386703) (lf 1144027568137027662) (lf 16040386703) (lf 16040386703)) (node (lf 128656686538946) (lf 8265096210403906191418) (lf 128656686538946) (lf 128656686538946)) (node (lf 9224444023324234301610) (lf 1044957722250641476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 1153051258790969392) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9371810764144247308312) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778329) (lf 1144037459110920268) (lf 778329) (lf 778329)) (node (lf 9445818464107209818288) (lf 828737102253850632) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10551960982613777399830) (lf 1144021517937393688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372998078634) (lf 9150485867354883948574) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728715) (lf 116010289201200) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 140748495519780) (lf 2056315) (lf 2056315))) (node (node (lf 31338833174537) (lf 900827140340645946) (lf 31338833174537) (lf 31338833174537)) (node (lf 1597507) (lf 7379535399074901999670) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 1098994318964588586) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 1071986464424575084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 8781478934883053535274) (lf 9740061028098481635332)) (node (lf 16174686377) (lf 1144046257687216240) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967755) (lf 954868679756578880) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503521126143666995278) (lf 140753327874156) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3691192343) (lf 3408249) (lf 8781713129760258621496) (lf 3691192343)) (node (lf 35737953558553) (lf 9371873814539030609944) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 950350789967396872) (lf 1728711) (lf 1728711)) (node (lf 16443662549) (lf 8707745983091911983112) (lf 16443662549) (lf 16443662549))) (node (node (lf 123705863954585) (lf 1144021518340046878) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216705567) (lf 7822239234749645635624) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 134155385176180) (lf 2089183) (lf 2089183)) (node (lf 17249034477) (lf 140748898172970) (lf 17249034477) (lf 17249034477))) (node (node (lf 92919941079177) (lf 1144016568389754938) (lf 92919941079177) (lf 92919941079177)) (node (lf 116561655931074) (lf 900819986133090358) (lf 116561655931074) (lf 116561655931074)) (node (lf 9076870068535266164902) (lf 140751649767472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 8560054952304818077732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171471) (lf 3342673) (lf 9003074050948594499626) (lf 1171471)) (node (lf 16308953267) (lf 756688305382555672) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 9371954901322555981888) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 140748226887688) (lf 1974385) (lf 1974385))) (node (node (lf 31337759285257) (lf 107212987195422) (lf 1099008059235991612) (lf 31337759285257)) (node (lf 106115288719529) (lf 8855193846986918133790) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967257) (lf 1044957718224109576) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 765690006005432334) (lf 8523800631) (lf 8523800631))) (node (node (lf 352291) (lf 1144021519011135528) (lf 352291) (lf 352291)) (node (lf 17114325179) (lf 7600923341861002149928) (lf 17114325179) (lf 17114325179)) (node (lf 106994141370981130044981282) (lf 1062965521542905892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358985967) (lf 855785095008075832) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8560118009301034123400) (lf 1008913531800387648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503777927) (lf 9150539923744552026166) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404841) (lf 1004417078461595704) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522841) (lf 1153022670682914852) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 6494019617145101828134) (lf 1597575)) (node (lf 11879637135) (lf 113262784528460) (lf 11879637135) (lf 11879637135)) (node (lf 128106595131529) (lf 8855337977568157040698) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 134155384815676) (lf 1925227) (lf 1925227))) (node (node (lf 1450121) (lf 3490145) (lf 1153025970023153712) (lf 1450121)) (node (lf 1499191) (lf 7600896311467144855576) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 9371954905720602493000) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 7231889363602151653384) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269907) (lf 89620398833688) (lf 1153051260938453072) (lf 1269907)) (node (lf 33539064487979) (lf 864777994974527518) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 122605479100436) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 140747420958740) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12282290311) (lf 1080963973643681827) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744817) (lf 8265069178910537269288) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 122606955495466) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 140750240350270) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 7010555475006696325162) (lf 9597689991)) (node (lf 1071953479747289230) (lf 1080980471888609364) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12249124497688531386436) (lf 9150593969139103825978) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 140751649931332) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243006692703223812) (lf 3375473) (lf 140749434224690) (lf 1243006692703223812)) (node (lf 101717107859607) (lf 8265042148516679974936) (lf 101717107859607) (lf 101717107859607)) (node (lf 680007) (lf 9371900865823608832078) (lf 680007) (lf 680007)) (node (lf 8255348851) (lf 1153022668803866632) (lf 8255348851) (lf 8255348851))) (node (node (lf 105014031999119) (lf 878304192522305566) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 1144001175227039774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 14161281084) (lf 1663131) (lf 1663131)) (node (lf 8255332411) (lf 936839992696242214) (lf 8255332411) (lf 8255332411))) (node (node (lf 26940786647049) (lf 954870335869190202) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 8264979114614571089974) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1004403883784994864) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 6272640672762163413028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205152083657170948) (lf 3457353) (lf 1044928579018129450) (lf 9740205152083657170948)) (node (lf 12953460905) (lf 6715326495137909162008) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092566125297806) (lf 1144019866924712000) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735787) (lf 639585917903945736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 3506553) (lf 936856480001851452) (lf 10268893331)) (node (lf 66524279136281) (lf 9371900836136794882072) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023647) (lf 950360685572194312) (lf 2023647) (lf 2023647)) (node (lf 2040053) (lf 9002947931467330224136) (lf 2040053) (lf 2040053))) (node (node (lf 1319065) (lf 837761894164414504) (lf 1319065) (lf 1319065)) (node (lf 106115691405471) (lf 9371765736944066543656) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 1004393987374891044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17181917428) (lf 855780696961564720) (lf 17181917428) (lf 17181917428))) (node (node (lf 128105521160359) (lf 900825483422752832) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 8855337975369133785142) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 122607492366386) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244303) (lf 6789194542823244169252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1216014781350232070) (lf 3473749) (lf 7231952435987167510576) (lf 1216014781350232070)) (node (lf 8929061901273685835922) (lf 8855193843688383250456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 954873077803089992) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 6789140484234552836104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84628054252196339615170568) (lf 136352529055779) (lf 8560172060188781084734) (lf 84628054252196339615170568)) (node (lf 136901614297257) (lf 7084369466302363254814) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901657) (lf 140752454746120) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 882783596854083598) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400995) (lf 878304194132918326) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 9150449844055423057960) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 140752454975524) (lf 1876163) (lf 1876163)) (node (lf 9445881521099734106334) (lf 1062950677867495480) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128655344099490) (lf 1080971125838446656) (lf 128655344099490) (lf 128655344099490)) (node (lf 40136939708425) (lf 9371954895824997842998) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 1071979319209607224) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 1044925280483246116) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 2483101701) (lf 3424567) (lf 8707655927592038826022) (lf 2483101701)) (node (lf 12819194023) (lf 131954482479180) (lf 12819194023) (lf 12819194023)) (node (lf 8560262138234951729288) (lf 954865381221695546) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 1004417078864248894) (lf 16846266603) (lf 16846266603))) (node (node (lf 1712305) (lf 3195235) (lf 1153029268558086192) (lf 1712305)) (node (lf 31339772698647) (lf 9371783742546483036184) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 954876376337989708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347153) (lf 6789194527430081380360) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10805797013) (lf 954852741401444376) (lf 10805797013) (lf 10805797013)) (node (lf 32439015923739) (lf 8855301933377975222302) (lf 32439015923739) (lf 32439015923739)) (node (lf 1007691) (lf 1062965520469164052) (lf 1007691) (lf 1007691)) (node (lf 136905641238713) (lf 828752502127525924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1384489) (lf 1116992774085738550) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 8855392010868080934952) (lf 141300197695649) (lf 141300197695649)) (node (lf 7852564517) (lf 1004410480452206634) (lf 7852564517) (lf 7852564517)) (node (lf 141303956250849) (lf 1071964474192019524) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 8707655929791062081578) (lf 11208351879)) (node (lf 1450033) (lf 1080987068958376032) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 900825483691229248) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1071979320820219984) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 3506545) (lf 1062950674377441336) (lf 1220755)) (node (lf 7010591510958326464662) (lf 927825091357147160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 581655) (lf 9371954912317672259668) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 1044909887320457224) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843072142) (lf 107212987531294) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356244535) (lf 8855446048566051340318) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 116011631378500) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 828755800662409258) (lf 2056427) (lf 2056427))) (node (node (lf 57727112224777) (lf 1008913531397734458) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1004410480854859824) (lf 7449927751) (lf 7449927751)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187370119) (lf 3457357) (lf 140748897353770) (lf 110511187370119)) (node (lf 1466419) (lf 7600770210677578252312) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 9150512907644345892928) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 738678308946083848) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546515) (lf 3416479) (lf 140750642249788) (lf 10671546515)) (node (lf 66524279021593) (lf 9150666008041444212760) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 1004407179635572744) (lf 2023575) (lf 2023575)) (node (lf 2007253) (lf 1153049057083326472) (lf 2007253) (lf 2007253))) (node (node (lf 1843361) (lf 900812295390167080) (lf 1843361) (lf 1843361)) (node (lf 140200686117047) (lf 7600896320263237877800) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345375905) (lf 1004399484933111844) (lf 141302345375905) (lf 141302345375905)) (node (lf 2089087) (lf 1062946279820984368) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289445) (lf 927847081589604387) (lf 128104984289445) (lf 128104984289445)) (node (lf 6912860231) (lf 1008906378532192310) (lf 6912860231) (lf 6912860231)) (node (lf 66527500509225) (lf 1098994319501459506) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277077) (lf 7674638258362913259556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13892706439) (lf 3424599) (lf 1153022671488221232) (lf 13892706439)) (node (lf 12013838485) (lf 7084369463003828371480) (lf 12013838485) (lf 12013838485)) (node (lf 16174948559) (lf 1144024264971223112) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 7674584199774221926408) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119309428007049) (lf 756694357796782104) (lf 1153049060707205182) (lf 119309428007049)) (node (lf 16711688377) (lf 7822239229252087496734) (lf 16711688377) (lf 16711688377)) (node (lf 14564368537) (lf 1004396184921784334) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 8560226076996030562318) (lf 17114783927) (lf 17114783927))) (node (node (lf 15369314469) (lf 878307492667850806) (lf 15369314469) (lf 15369314469)) (node (lf 35738356260921) (lf 7822320299542938452008) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892515) (lf 116009617293350) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 107762877497404) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4093992997) (lf 109964249628744) (lf 4093992997) (lf 4093992997)) (node (lf 44535120437257) (lf 7379562422871689527354) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 122608297689148) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 8707718976887310499876) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 4630814725) (lf 3277113) (lf 1153022670817132582) (lf 4630814725)) (node (lf 16040583339) (lf 954876383787122766) (lf 16040583339) (lf 16040583339)) (node (lf 5302231115) (lf 7822347331036307374138) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 936856480203276356) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845490254889096) (lf 3211625) (lf 1153035865627951152) (lf 936845490254889096)) (node (lf 93696104730989123407855654) (lf 7822284261949826400280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070630109380) (lf 1080980466318344268) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419314353) (lf 8560081958509419560968) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10738679956) (lf 1080953530968047640) (lf 10738679956) (lf 10738679956)) (node (lf 105015911276715) (lf 7600959365160463040542) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827027) (lf 122606553661476) (lf 1827027) (lf 1827027)) (node (lf 9445854497302812229816) (lf 936838893184614436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112241189) (lf 878307492936286266) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119008) (lf 9150593959243499175976) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 1062965521945559082) (lf 15638241477) (lf 15638241477)) (node (lf 9482770504547611443392) (lf 140751448309840) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1122313) (lf 3260741) (lf 8707664936990316838954) (lf 1122313)) (node (lf 62126769446953) (lf 1144037459110920259) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465414) (lf 8855337980866691924032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856897103) (lf 1099005866588143720) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1745045) (lf 3277173) (lf 8560145035292481929272) (lf 1745045)) (node (lf 9076653869361651826838) (lf 1143997876692156440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827033) (lf 9372026976508780085344) (lf 1827033) (lf 1827033)) (node (lf 1675403390463279188) (lf 7674701293364533772296) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12953329823) (lf 1008913529518686238) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956087) (lf 7084369471799921393704) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 127558315409512) (lf 1040479) (lf 1040479)) (node (lf 17114816699) (lf 936842191719497770) (lf 17114816699) (lf 17114816699))) (node (node (lf 57728185999369) (lf 1080971125435793466) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412128261) (lf 8265006136212335362102) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 1062965522348212272) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 765702100633337892) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490266249) (lf 3440975) (lf 8707746001783609655338) (lf 13490266249)) (node (lf 11289920813158002606098) (lf 6715371531134182948888) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434569) (lf 9150539929242110165056) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718443) (lf 855771899257929736) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159239) (lf 3441023) (lf 140751447654460) (lf 12282159239)) (node (lf 12953526455) (lf 7084306415907579953182) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 950373879711924232) (lf 5973385289) (lf 5973385289)) (node (lf 8121147495) (lf 6272631653468280750094) (lf 8121147495) (lf 8121147495))) (node (node (lf 123708011454617) (lf 1008898686447255592) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325111) (lf 9150422822457658785832) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564843680) (lf 1004407181514620964) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14093884496544365527102) (lf 97867272781874) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128105521225897) (lf 954870336271843392) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503794375) (lf 7822347328837284118582) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 122607895019576) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408153) (lf 1153018272636338212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10671480967) (lf 3391835) (lf 1044931877553012784) (lf 10671480967)) (node (lf 16443187365) (lf 7822239225953552613400) (lf 16443187365) (lf 16443187365)) (node (lf 16175079633) (lf 9150512912042392404040) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 6494001586253917896712) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822186296669536392) (lf 837753097467224088) (lf 8781587035567761784900) (lf 7969822186296669536392)) (node (lf 106115288604825) (lf 9371765731446508404766) (lf 106115288604825) (lf 106115288604825)) (node (lf 16711885001) (lf 1062972117136277518) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393785) (lf 1062937482922655764) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144912192706764834) (lf 900827140072210486) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 11806208975238779568176) (lf 9371846801737359360040) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1098994318696153126) (lf 1990851) (lf 1990851)) (node (lf 17249067201) (lf 130852622024764) (lf 17249067201) (lf 17249067201))) (node (node (lf 7315267621) (lf 954873085252239432) (lf 7315267621) (lf 7315267621)) (node (lf 99135754527527676485877828) (lf 8265006138411358617658) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 122609505796156) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211559) (lf 1153029267752779812) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 1153049058962374692) (lf 155655)) (node (lf 11879669903) (lf 1117002671837872200) (lf 11879669903) (lf 11879669903)) (node (lf 110514274869385) (lf 7600959380553625829434) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150634525732254580904) (lf 129757338239036) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1712271) (lf 3408225) (lf 7674701315354766327856) (lf 1712271)) (node (lf 134152768077972) (lf 7084387477402337886232) (lf 134152768077972) (lf 134152768077972)) (node (lf 1745107) (lf 9371900862525073948744) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 1153012773199069192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080595979) (lf 878307490654584856) (lf 8781695128555888640080) (lf 2080595979)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 761939) (lf 1004396185324437524) (lf 761939) (lf 761939)) (node (lf 13872496543863466033208) (lf 8707655917696434176020) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11342766215) (lf 954870335600754742) (lf 11342766215) (lf 11342766215)) (node (lf 106115691389089) (lf 1116985074618302504) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852597349) (lf 950357389318963242) (lf 7852597349) (lf 7852597349)) (node (lf 141304358772929) (lf 1044939577892864062) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3244349) (lf 140748628918310) (lf 2617368583)) (node (lf 16040583311) (lf 1008922875703066708) (lf 16040583311) (lf 16040583311)) (node (lf 59928820162629) (lf 8855392020763685584954) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1062965523690389572) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3162479) (lf 1153052358302613552) (lf 1220629)) (node (lf 105015777091763) (lf 900803493458673688) (lf 105015777091763) (lf 105015777091763)) (node (lf 729159) (lf 1117024657037197388) (lf 729159) (lf 729159)) (node (lf 9445818464106941382832) (lf 7010591485112017682440) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10551960982613777399822) (lf 878294296917508126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372998078618) (lf 9371846796239801221150) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056403) (lf 122607358967856) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 765703206855852070) (lf 8523833459) (lf 8523833459))) (node (node (lf 57728185999399) (lf 102265520750650) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 837769591349788726) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1099000916034355242) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 1099008062188847212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152082650513412) (lf 3375433) (lf 855777391849996330) (lf 9740205152082650513412)) (node (lf 1581233) (lf 1144046259834699888) (lf 1581233) (lf 1581233)) (node (lf 131405532717199) (lf 1008911876090331200) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584177088541573198) (lf 140753462091886) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 2080563219) (lf 3424633) (lf 882809985133166652) (lf 2080563219)) (node (lf 66524816023607) (lf 8265096191712208519192) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 1004393985495842824) (lf 2023635) (lf 2023635)) (node (lf 2007283) (lf 8560226073697495678984) (lf 2007283) (lf 2007283))) (node (node (lf 12953329823) (lf 819747502097350696) (lf 12953329823) (lf 12953329823)) (node (lf 69823216672799) (lf 8264961092519480180776) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 17181179987) (lf 1826975) (lf 1826975)) (node (lf 16846332141) (lf 801737501433020464) (lf 16846332141) (lf 16846332141))) (node (node (lf 128104447402149) (lf 1144021520219095098) (lf 128104447402149) (lf 128104447402149)) (node (lf 125357748953282) (lf 7600959378354602573878) (lf 125357748953282) (lf 125357748953282)) (node (lf 1908841) (lf 140752455073840) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 8707628904894762926116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 43432789794827) (lf 3375445) (lf 1153051258388316202) (lf 43432789794827)) (node (lf 12550824083) (lf 7600815246673852039192) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192777) (lf 9150666030031676768320) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 6125057697579801018376) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428896601853558792) (lf 107213658325027) (lf 140753326932028) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 9150341752166807830558) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 1062965519663857672) (lf 6510288921) (lf 6510288921)) (node (lf 16712130803) (lf 792711603769704462) (lf 16712130803) (lf 16712130803))) (node (node (lf 417827) (lf 837769590141796387) (lf 417827) (lf 417827)) (node (lf 140200551866527) (lf 7822284270745919422504) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 1062972118612672548) (lf 1892581) (lf 1892581)) (node (lf 141304358953199) (lf 882806692772347960) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8560118009301034107016) (lf 1080969471201902627) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486430125394151096454) (lf 9371900852629469298742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 1044951124375568440) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 855774093315112996) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597587) (lf 3195187) (lf 765703200144965670) (lf 1597587)) (node (lf 16040468647) (lf 116559171977292) (lf 16040468647) (lf 16040468647)) (node (lf 8560262142083443769540) (lf 9150485882748046737466) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 17181597756) (lf 7449976939) (lf 7449976939))) (node (node (lf 1712265) (lf 3514795) (lf 7674728336952530599984) (lf 1712265)) (node (lf 34638441930803) (lf 7822257240352062128152) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 9150666034429723279432) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 7674611221371986198536) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1532059) (lf 107212584878104) (lf 1153052360450097232) (lf 1532059)) (node (lf 33539064487963) (lf 7600923336363444011038) (lf 33539064487963) (lf 33539064487963)) (node (lf 680011) (lf 950367283447365652) (lf 680011) (lf 680011)) (node (lf 141303956300009) (lf 8707800032884510294036) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15503646887) (lf 1080963977066709046) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744801) (lf 8855364989270316662824) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315693637) (lf 950363986388828202) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 936856485370658884) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 7231916403891613597738) (lf 10134560903)) (node (lf 1071961176731369614) (lf 1117009268907638868) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12249124504285802504266) (lf 9371954898024021098554) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175177963) (lf 1044951125986181200) (lf 16175177963) (lf 16175177963))) (node (node (lf 1243039678052057092) (lf 3441009) (lf 8707718984583891894322) (lf 1243039678052057092)) (node (lf 105015642841255) (lf 8855337958876459368472) (lf 105015642841255) (lf 105015642841255)) (node (lf 778311) (lf 8855446074954330406990) (lf 778311) (lf 778311)) (node (lf 7852679219) (lf 855758700152324104) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191075032088930599054) (lf 878307491057238046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362575931) (lf 7822347315643144585246) (lf 4362575931) (lf 4362575931)) (node (lf 2056347) (lf 14966587452) (lf 2056347) (lf 2056347)) (node (lf 8255266875) (lf 1062940782262845478) (lf 8255266875) (lf 8255266875))) (node (node (lf 57727649128485) (lf 1008908577555300387) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 8855274924974350483510) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 116010288382000) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778631) (lf 3375437) (lf 1062942977796046890) (lf 10268778631)) (node (lf 132504104607913) (lf 6862900447727854010392) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125265038) (lf 7822347334334842257472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 7231763262812585050120) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671562903) (lf 3539321) (lf 1044942872669356092) (lf 10671562903)) (node (lf 35737953443865) (lf 8855446045267516456984) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 1004403881100640264) (lf 1826967) (lf 1826967)) (node (lf 16712114405) (lf 1153035862943596552) (lf 16712114405) (lf 16712114405))) (node (node (lf 12953329817) (lf 878304193193394216) (lf 12953329817) (lf 12953329817)) (node (lf 140200686117051) (lf 7084387486198430908456) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 950352990869733412) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17181917420) (lf 882802294725836848) (lf 17181917420) (lf 17181917420))) (node (node (lf 128104447402121) (lf 900827140743299136) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302198343) (lf 9150485880549023481910) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 1044932977064828978) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293455) (lf 792723698397610020) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1216014782356905990) (lf 3539285) (lf 7674674293757002055728) (lf 1216014782356905990)) (node (lf 12416606373) (lf 9150341748868272947224) (lf 12416606373) (lf 12416606373)) (node (lf 132505178595529) (lf 1008916274136842312) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 738665109706276872) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028832560988168) (lf 139651063988259) (lf 1153029269497610302) (lf 10330573028832560988168)) (node (lf 136901614297241) (lf 7379517371482252951582) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272277) (lf 122606285078542) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 1062927584633257998) (lf 17114783987) (lf 17114783987))) (node (node (lf 1466531) (lf 864791188308672547) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 9371810772940340330536) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 950352991003951142) (lf 1876131) (lf 1876131)) (node (lf 9445881521099733975230) (lf 1098979474886524984) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288686629) (lf 1116999922857476160) (lf 3288686629) (lf 3288686629)) (node (lf 57729796874311) (lf 9150666024534118629430) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 1098994319904112696) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 1062939679261163556) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 4630585349) (lf 3506487) (lf 1153018272770555942) (lf 4630585349)) (node (lf 11476983951) (lf 136352529055820) (lf 11476983951) (lf 11476983951)) (node (lf 8560262142083443769480) (lf 1008908577555447866) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1044939574134595646) (lf 15906726091) (lf 15906726091))) (node (node (lf 11879587977) (lf 3309923) (lf 8560226095687728234544) (lf 11879587977)) (node (lf 65424767508519) (lf 7379562404179991855128) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 1008919572671742028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347121) (lf 792708305234821128) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1319067) (lf 954870333587488792) (lf 1319067) (lf 1319067)) (node (lf 94905178124558541550665754) (lf 9150449838557864919070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 140751649538068) (lf 614427) (lf 614427)) (node (lf 141303956185273) (lf 90170691387428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 26940786663461) (lf 1116999922186387510) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197630113) (lf 9150539916047970631720) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778560549) (lf 950373881993625642) (lf 6778560549) (lf 6778560549)) (node (lf 141303956250817) (lf 140750643003460) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 8781442906086034505770) (lf 11208417415)) (node (lf 4362477609) (lf 1117015865977405536) (lf 4362477609) (lf 4362477609)) (node (lf 61028331806735) (lf 7600959383852160712768) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574827) (lf 1099000918584492112) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295408787) (lf 3178869) (lf 1071957873766400056) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 954846689524023320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974871) (lf 9150666041026793046100) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 1062924286098374664) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 8191210140077751713934) (lf 927848736225869854) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244511) (lf 9150666011339979096094) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 122608701145156) (lf 6241820749) (lf 6241820749)) (node (lf 2056379) (lf 93469226270762) (lf 2056379) (lf 2056379))) (node (node (lf 31339370061833) (lf 1080966172666970147) (lf 31339370061833) (lf 31339370061833)) (node (lf 55530505183301) (lf 864791189114060854) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 950373882396278832) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 1153012775078117412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261111943) (lf 3490125) (lf 8707718980185845383210) (lf 110512261111943)) (node (lf 63225878470707) (lf 7822131139562495524888) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412365) (lf 9371873836529263165504) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 765699906710355976) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159251) (lf 3359103) (lf 1044949469739221052) (lf 12282159251)) (node (lf 11511056563710617518104) (lf 9372026936926361485336) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9076798002143725928598) (lf 950367282642059272) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 765699907113009166) (lf 2023543) (lf 2023543))) (node (node (lf 15101075617) (lf 900827139132686376) (lf 15101075617) (lf 15101075617)) (node (lf 12953575583) (lf 7822257249148155150376) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909264) (lf 1004403882979688484) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 69827243729007) (lf 1071953479075741744) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 101716168319113) (lf 927847087293972544) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181895) (lf 1080963973643862070) (lf 5302181895) (lf 5302181895)) (node (lf 108807751488355205487820840) (lf 140751649783858) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293461) (lf 8560081973902582349860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1302671) (lf 3473751) (lf 855780690384879664) (lf 1302671)) (node (lf 16443138213) (lf 7379517368183718068248) (lf 16443138213) (lf 16443138213)) (node (lf 132506252353737) (lf 7822347338732888768584) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 8560027915313891016712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6789122479188201341064) (lf 878294296514854936) (lf 1153052359242137662) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 8264961087021922041886) (lf 12416524441) (lf 12416524441)) (node (lf 15101272265) (lf 1004399483456716814) (lf 15101272265) (lf 15101272265)) (node (lf 9372063017957968363702) (lf 765699907515662356) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125355601207458) (lf 900819985864507427) (lf 125355601207458) (lf 125355601207458)) (node (lf 35738356260913) (lf 8265042157312772997160) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990891) (lf 122606687060006) (lf 1990891) (lf 1990891)) (node (lf 17249067257) (lf 114359947362364) (lf 17249067257) (lf 17249067257))) (node (node (lf 7315218469) (lf 927851485340483656) (lf 7315218469) (lf 7315218469)) (node (lf 57730333745221) (lf 864793388137316410) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 116011630624828) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309861) (lf 7674728330355460833316) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1105927) (lf 3359035) (lf 882796790993616934) (lf 1105927)) (node (lf 16040419471) (lf 1008919579315667022) (lf 16040419471) (lf 16040419471)) (node (lf 7181279307) (lf 8265069188806141919290) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 950373883738456132) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3228009) (lf 8707908134668730171440) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972894631594852500) (lf 1117009263874179148) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419117745) (lf 8707655911099364409352) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302559) (lf 1080971123154092056) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 7822320294045380313118) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827019) (lf 122606687879206) (lf 1827019) (lf 1827019)) (node (lf 9187586568371679461560) (lf 1044925284241702948) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 31339370061863) (lf 900822184887795747) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231053472) (lf 9371954888128416448552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15638241445) (lf 1062972119015325738) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 1062977066146562152) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852209159) (lf 3293509) (lf 828755793951522858) (lf 40133852209159)) (node (lf 1369155863667154984) (lf 1144037463741677664) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 100948774286038799349235726) (lf 9150485886046581620800) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 140753058463827) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 3309941) (lf 7674728341350577111096) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7822347312344609701912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 9372063014101892137072) (lf 1777863) (lf 1777863)) (node (lf 1675405039932047444) (lf 8560145008904202862600) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 15100813471) (lf 1080953531370700830) (lf 15100813471) (lf 15100813471)) (node (lf 69823350956063) (lf 7379517376979811090472) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 129756533358700) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 1044928582776586282) (lf 16846315707) (lf 16846315707))) (node (node (lf 89464347826477860678582280) (lf 1116999922454822970) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 97926681079912863791333380) (lf 8855301946572114755638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1062972119417978928) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 7010528450110397169700) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261243017) (lf 3457359) (lf 8560226092389193351210) (lf 110512261243017)) (node (lf 11289920815357025861650) (lf 6862945483724127797272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192783) (lf 9371900858127027437632) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 936836692550746120) (lf 17114718439) (lf 17114718439))) (node (node (lf 6715326495144419672198) (lf 3473791) (lf 1062977062656868412) (lf 6715326495144419672198)) (node (lf 12416639145) (lf 7379454321087469649950) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 936823495659749384) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 738668408241160206) (lf 8121147447) (lf 8121147447))) (node (node (lf 15101075617) (lf 1008913530189774888) (lf 15101075617) (lf 15101075617)) (node (lf 105015911309471) (lf 9371783751342576058408) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 950373881590972452) (lf 843877) (lf 843877)) (node (lf 14093884494345342271550) (lf 855781796473192498) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6789194545579406164104) (lf 1008911876090232867) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512007) (lf 8265069186607118663734) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 1004407182856798264) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424537) (lf 828752495416639524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13892837519) (lf 3440987) (lf 1062946276330930224) (lf 13892837519)) (node (lf 16443187349) (lf 8264961083723387158552) (lf 16443187349) (lf 16443187349)) (node (lf 1080987069898670280) (lf 9371873840927309676616) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488242360368) (lf 6789149491433807593480) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969822190145161576584) (lf 837759151089598488) (lf 1153035866970128452) (lf 7969822190145161576584)) (node (lf 136902151184553) (lf 7084387480700872769566) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564270233) (lf 140752454795278) (lf 14564270233) (lf 14564270233)) (node (lf 66528440295481) (lf 6494019607249497178132) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10847144904496058220550) (lf 100066497495094) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441187619047702584) (lf 927833887450169384) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 140751649685542) (lf 1990819) (lf 1990819)) (node (lf 141304358969585) (lf 134151156957244) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 7315365937) (lf 1008916278633300040) (lf 7315365937) (lf 7315365937)) (node (lf 99135164195684672269221896) (lf 8855301948771138011194) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835670185) (lf 127550328823868) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260711) (lf 8560226089090658467876) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p35665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfde40786190f46001473a8161040608241038e831d9639442db802707ee18cc2c185a30b323b04763801d033a05cc0bf8811904e1fca407c0051cea3a3c0fa8eb2901b16cc2ed480787be00423d2c3a709220f023d1ce9b000a39d40fd8eb28f4313c426b47238072064a38dc71b09821c8a3cfc809063f230444f42958f3e002212cc1630522096a0bec7a30011001614a8e9b22e645e40ca82951d3605a475981f103fe3a3c764861903da0c1c0028ecd050209f413b8e531d523a8c1bd8167013e05f474181c7042a08647638ebd1d960a3c3378259101a1e84403823e82fb059c8bc81950522096440787a50ffa46140be8ebd0b6e3b3a002ceb3052a3a6c0ff8ec903e23a3c30c816903da0c1c66e83cb1d8200148bc831f1d52070c0ec826f04f63a0c2098ea31ca6058c8be916e863f337430c816903da0c1c8bc819519c220443d087fb101a45fc7518321063e099c18e8ebd230a3a0c0c38011230f0ec4298518582c60a4c0be817b0b6e009c765821f1ca145fe0b386af230a096a408c2951d360dec30c816903da0c1c4084005a2f206540008003000a006c729828104ea09ec7668ea31d52164c357825f101a203c3d087a5116e1ff435d87011d8e071c741829102f50f2e1d683cb017a1b548bf5185851e0a4475e82151d05460e3108530a30322e4469889c8833106411f43c3874e164c24883c2a2ff0eb41e591670c9545be357809f22dd45e60b48177052a3a6c8b9c5a51d9207fc759516f815e097c3e8916591a220323f2c0ef0f771eec3f24ecf843a3b2a3d7c6bd015e1ebc45f4e5f875a0f2a66fc3a7078622f635e88bb907a226645488bc904f23443fd4825844a1a8a3d9c5650f6622623d3c6150d5b185c29844198ff62344403433181ba0af214ac2951cbe0a5419886ad06163aca198c419052a07048b18ec1104a3b348b28ea902d205dc2cf8ec70e023acc72984910b263aa41ba86bf11761e9c4138330904b0a540e087b582d216a40bb46ad84063a3a14ac2951d650a5e04f8258852b1ab475e82951d9a1ed418482968f6b3a0c3568ebd0f6a3a3c8b28ea906ea0a4c0b18209040e3b2c72885b7004e060c3fd87a11023209419847ab8f56204266dc10f064d1ed68b28ea90d5a3af47418293052a3b342d481630832394c0b4830b02ee06540ea82771d8e3a8c2d9809f0f691ab63568eb28f6b096440787a50ffa05f2356c2951d9a16a40b482051d1e05dc0ca82951d9a05a42d482771d460c34741816322ca3aa414884191ca6027c12c880f0f4a1ff40bb81d51d8e16cc8bf43f78d2e3b3a14bc2771d450a56741816922e60a5476381d522dd0a568b28ea9034e16cc38085870832394c8bc85db07d245f435f88b70f421fec8b28ea90e02161c20c8e53034e16cc8bc85db07d245f435f88bd0f5620f42eb8297052a0a4c32583f71d81192e1d685ab078d0fde20c8e5307d245f48b28ea9034e161c66f8cdb074e006c1fb83eb078612e443a87b510ba2374325862d1d91192e45388930cca16cc2c3816319be1694319860d0c2618642b28ecb1d1e1ab48ae875b0c96107421f517fa2ba0844728517d891e1244760917b875a16ac1e45179a2ca3aa438085870832394c44e87a511721afc24784911d8245de1d685ab079545d630c81eca2e73a0c0b184191ca645947549175032a075476385870e0216cc8bb848f09223b041d685ab07920fa42ed9173113545de741917503aa45940ca8e831d8e16cc754870102c645cc2c388b70d7d45d620c8e5322ca3aa48b18ec10b2612448b88ec70e0245d435f47d782c605f23d7c7af0fad45d60d385b302c622dc8b9c7a10ff605f28b8c16922df167c0bb516d8ffa45ae469880e9cbf082c75e400782ce069c14880068833046c72f40078832001c12e516989860af28b3c4f1094120ee460883aa2cb07448b18ec102d205dc13d826f04fa160c7298ea31d9a3acc04f849102ce1abc35e88b70f42203412f830d06123a3c1028ebca2c705a42d58176a2c3188c0f6515f89de15628aec165004e05fa8adc8d90fcd45662dc8600a2af0b4416382d314b9455616582d514e9454e23185cf2209454601185b302fd453e0f281df0b3e18028a6c5810ca618ca8a5c6db0e162b9e1c1884d918e232441647b995ce2b7c59285d116451ede46588cd0f6e1ee442687e3080212d40765149916621328a3c54109ee11e42ac407180e244d2573d14715ce173c57251478ba6175459b460b8d36182630585670c1145160d181971ced450e2a084f90f2a156a89ac10b025d102e2a19134880b102c20284d6a2831d0439f8580a25344a400844198b660602209c419097e104a24dc3ad0936169c1e5461b8c3a186c298513f821a004289ec8870bbf235443445dd8bbe157c2ee513b883a10aa430c7b910c144e61b1836f182144de1b18c0a896312dc258875aa26b0f6c22751338e7a1dc2898c7370ea144be10f8328a25b1f9c46c87daa2570bbc28080fe864b14fc084872b024e04063ad87ef111e238207bc101098603da191c3250a5e0c8a894c0d5022204da893c59b0c0144962b885670c65448e0898130a24313b41668706a23f04e488b511d8676445288dc4d50982017c05c850585ee03f2252c481094a141424b51198a72136c299854ea22f042c098511581960492889c4e70a95) (ReplayFast.packedGroup 6 0x16048af86e70e314b2e31892caa59f18d411552aba5560ff2966d2a701dd4b2e3178580a593033c0a0805b01f1492629e9248a3871de439891c2a58f1cc41b7927aa4931cac924455b8a821e3c2ad52c58e16230c46bc8d90a7a235c3ad51c38a8a470a961cecd0e154b063c487310a8a1ba48e151d18dda1b348e852bf8e5614f41a186e50eb546d68da92bd895612a408052bb8dda0bbc39052b98d9a0bec38d52b78a82052490a52b58a8a195c3b684d100f64802959c4e50e560d148da52b185964abe36f870aa55b189c3a7529389ea4a4a955c859108d12562408494a553151c27d81450ab5491e29f92468fcf14fc1c1882b105a236446487e7118e0494953c4b70e154a96309922ca5470b441c152a1876a440a94fc3cf08014a7634088c7119222ba93fc4f324fd4a6e161823d07054a660b48284a52f1ddc374871ca52b0ed41fe526d82ee0a1292ec33f0db60b4429f80c109da49b492e47ad8012220c3d652898e6e4a228fac53f23e94a4e36a91d4a52316642c0528f818203aa945c24b25154a363478750a51711ec04e528986ca49ea88ac53f068e4452391c5450e454a1e1ae9254a50b134c07c52798e1618fc93c88caa50718247d1485991b22162078c7370d9a1d32073c0f10956039a23bc78f08ed49ee2a2927aa503204c415527f890e128293ec89110660e1293dc7790cb21dc293cc67f116322cc45852778986135438e52758dd6178438c52738a8a1ddc374876ea4e33e341bb8f8089431b2c250526f90560e0a8eac48723a949b646c882b11861f6c1c1870b037603ba763c53f1d8d3b0619b80c106fe3b048c652638e7a498a935c345020314f4080525989da4962934d2410e0d465e29e9196a4cf1ad43a652658f2209241cd5263821e46fa930c41b0a61497e0879254a4bb1f9c46b81250a321d6a8d9d1b3050e16a4141525b85ba0e7292cc0eb113e1c1a15bc2610646080c15ac2b509aa0ada080c1010249495e37a921ea4a702ec92952558e6e46fa929c0d309ea03ea90fc5450efa487a928c6d50941493e2e7867ea49b01cc04e472386c21c8a925c4fb23ff034c17091fea4931b6c19c9196a48f04947608382a48b3af41c052438a821e6c90a52418bbe231291fc04f002148f63c882530745459e243916690432354410481391b2204a91dc10f23d648e613f811ca46f02e41799219011a03da91ac0b92467043c08e5231a352230a917c3cf10e3236443884b8a45b1bbc3798580a45716843195229a3d61d343988370a44f14648ce5225890e02ec27a84a0906b1ad438344778a8211dc27b8556906720d441952238fb64694075522191be217e459885ea43f1cc43b7521d8daa1d3290dc2f301ed486617983a2a42f14e436f872b06861d6c8d5854ea42b11f42ae52138f26156a891c54706ce448a908c77b0ab5483e274920d8b9e1c2a903c541027e481a135d14104d5482e1a48398a36f042c8db454b89c6119c2a55209891614c2135c35d064e0ca4135919aa40f036c1b49116a40b0d441ce51f98bc247e4901c7330e99480623a844ea3ff02e407d51f98bda47e42c051fd896a03a28fdc3b51f1d47e631787350e9547de2a3834d2245471e415883111b2223c3f3888d238e04928fad1990182224409287f1906a1fc28f9c2610dda0d7415c4815919220528f8c88923df23243ef51ed8dd61b9c2c0517f91b245fa05bc0b700213b1e7638124a3d71cdc3a651e9905620c446c888f0fce2234092850d0a9d465619e9195234d3af675e88d6a23f151c0678363223d3a8e2a383631d45479e2a2835b026214bc3b751e58a8a0d6c88b51b9a3721f9a39cc73b0e7216028f1c48b0e721aca8f0c5450e7a0d9c3ba51df890e12828eecf6506f63d328edc03d01dd476606d91c8893b121c24e51d7911e22328eac0bb0941474e0aa855aa3a30b8c38e51cf8c261a0c0f651cda25a03aa8e5c0c12319472609d9116a38f12ac2a751c58cba197c2c051c38cb21db28e0c261064546fe1308326a37b19343288580a377140407d51b58a7a46d28dcc8d9110945fe29e917ea36f151c1a980db026146d62a7888511b245fe3f388d722fd45be280916e80e3036403851b382ee0a0a8d8d11906fe223444788309d9f15040a88ecea35f13f42fc87208f33150427c8798a35b0d2c1ce51ab910a46a646c88d6a34f14f4372833d0eb54696053811ca347221488c51a1817204728cfc0bb0239467629e86e5068e1d6a8cdc1eb0b011e660ab8798a333139c2a751978eb6465646b88d910560dfa8c9c0b3002146462a08ecea31f15042ad518d8a7e0cdc08481248f331e642ad486990d2462e46a884890d7232443551898902136c24b913d2231461643488d50fb945fe09284b70eb545f61b2876ea2f31cf437485450f020d3c3b74ecf89f23b3a8b9c5b90ed945be06980faa2bf1b0436485808fdf223c3f74ecf8f16156a766c88d111e2332763c37f1d831f9c75ec8d910553aa619d82c71ec93a8e06791229d0715048af4e5389e2127a670c2d309da03ba66ec0470ff71fec46887bc8e471cf437a876e8b8705ac2e18722913f23343f1c88f0fc520fe2cc8602880b1674202860683db1664319417382da07b20b0c16102e5072e34985990b7e072c301480f89fa17fc38f43f7800a39d41fb8ec904023aca3d1c883107d)) (q (ReplayFast.packedGroup 6 0x1c6a9b5c6db26d54dce39e876ea6e31d3c3a685310b42185c319536f8c4e10ca9b6c4b70e0d4dae31f8758a6d30da498a5367887a4d9628a8758a6c714643ad5361a2b646a4913d22722294d7e2779250a6bb12e48a48400a6b71dec39893598dea0dac3b75287821e4a1a9abc4ef0aad4d5636d8758a6a746749189120a6a34d0c44f92aea69f044c09b532781ae4c9a9a6c72b26971b6c3ad52dd8d6a4b72223c61b088e1092957c2cd255d4d261ed844aa68f13c49285275a4ea4d1696a874ca687031416680eea683175c43d889ca2530374894533f89f21e2c2ab533d80f6027299dce5f0b46169c3a85339910a153a89ed13d09254bfe02e92fea66f46ac2a752ff89fa17fc97f5335876a1254214885510d94cbe0388087265d4cce24a85df2663221c2a648698a6e0ed4434849490f321e44704861887a19ec43088b4a65f44cc06ac0d500214cb61b79256a657130c8995329a3a61052993c26301494c962d383c6a483490424953238e560d0408053218a9a44f424b531f81aa02928c2c4a30c960a2a188c311105121f61da91848f5b1eb443e531d80f6113a98dc3f110e14c662ce83c6a62f06141185315830a0af2198c18b06614c069808702a46f21dc91b92fd07661ad425147d1830a079214ac2950fa14c4e30f8172a6073b342a9530189660ff297ec5cf0e194ace8ad88850aa548de42588770b9e0ff4259870aa42f1cc43b65201883a10f28fcc275038e0aea8f4c2610569474e268871ea30b461424a51c7830a0ad28c4c63f087945562ce83c8a2a305d472f47bf802602a4023817d0f7d453616492fca28b00cc26b512981ae004266fc429087a216442748d98a764c0246ac6132299234e3c491f891a304ec98148c98a7247a2463c539238d23062c98cde8f6f13ac3db48b98a8e44a2459c109256522ae0ac9236915314cc8c448a789ca485a192c345064922962a19200914715048e9489785a2455244ac1a122890a5e0b38296911f06a48a841278a7e049a0bdc16302f5154e29c855284bb059c12e425b82ce096a12fc16704bd05fe0b1817e8307058c0c143bf874e0efa1e0c3a7078112662408498887f14ec21f44978902125a249c4810925154629c85508eb714f43ad412b8a7e04aa091c53f024504a629f81288ebb14f43ae47598a7a1d623b0c53d0ec1110e29d8442887b14ec21e44418a76110243cc88f10f1211644788448f8323043e0487b91a621ea0bec8d302f9224e46988b89073234c41c47d391a61f4a3fac8d30fe921564598854900b22cc4024873919221ca43bc8c9118d184646a861090eb235443a485191aa2142414c8d910ed207e46c881e8f6320a43d84883905222aa440c829114521964148864908320a442047cf91061f3a3e2c8830f892076454881c8fab22a43ea456591a215921ecc8d107b10a56468829490ff234445347c991a21f22308c8a50c211596449856490fb225c2b2487b912a159228dc87f0a3521e6440851a90ef21ec28d487590fa146a25cc877097121ce43a84b8908b21e425c484390e612e21ecc84307b11ec642283d880131ec400447a98f520022988c6db24d71cac084926aa61f16cc0c0c1630301152e29c854aa61b032c092c53f02494b26273854d8a72153295dc10b0272033c098475f8a7a1d7a890c6df2241447629f911c8de7151437952b78a024aea93dc78f256d49ce27f92c8a4971cc493d524382a2492a909c15f2485479609e91e4a2df0bbc8b74e53890e394a908c545242144d62a092128787006c1e140718a8e01c2899c547226939d62a2913287930eb41e446b389161aca052c48d014905de0b48176832705ac0c9455d8a8215722acc5410ab1155e2a085568947121c251449f890e127a212c3b108490f161d683c4878f0eb41e3444b8a86112a1f3c3af07cd11362a1844c8893150c224444f8a86113a228c54308a11dd62a287748edb15143b647718a8a1dc2002c0051ce909b60b7826ca257034c89541358a8e04d288bc547222d04be2a3812e8263151c09841338a8e04ca3b7c5450edd1dce2a28772a36f04f48db52578e6249ca8f1c35524ad1bbe37791e2a2eb05b48ba516182da4582985c14d261300448c980cd01f148562a08155242904de2a38136a3f31b348fc871aa393151c06d83692391128627984a0a60f13f4366871d0e361d3437585f325a94c1619992e48943121c05e84a0a607151c03880810022035489a53018246145c21f52ff87b611c420b52fd818a444e273853901de47c488952fb89ce44643f2c7e511214be603b811306c6151c09d8132a5ef1e2436692750e9a4bac96a51d98a8a0db48ec5173818a0a8a379c6f322e54bd636886c523794bce97592ed0e9d4bc636391bca5df02dc08e5251890e02f492852ed8c5e48b2975c6310da61d4a966c11d016a004242bc88f10ad462e1e7913b07fe462c42851f389220ff28ccc6e90efe22328bec2fb01a647ca446c5450e7a45f2434c86907f91f7e29c9199111a222444788c9119a1f7c27682d500861754966454f8a72153a974c2cb0dbe1c1a973c4ed05aa010c2ea80ef113e1c2a972c53f01820492971c45b253d4b86366871ca5bf3af41c152dd814e477a96dc4ab0fcd4b662ea870aa5af20ac1c052d58e6a1ccc2c052d38a5e1d42425c8c91095039e8f880e6a5a3) (q (ReplayFast.packedGroup 6 0x540e4b4896d245954060ce81a31f9d53fe398874ea9fb05d43698284a9f728dc2e78a00a9f3173c4ab4fd19fa253e47fa81ff1fcd53e60fd81fd21913f467e8908b040241daa7bc5a502ed53d6a7994f5140611944fa54f588ce118450a54f3946a280422e8a1ea643136c990544589b65112a78c2cb258505760ae9134a86b1df43989434a9df06a47d752c389ca1744961854ea9db13bc8c754eb89ca153aa74c68329c551362fe944ca91b130ca4654e78a6a1532a72c53508ca1532a71c16b02d2078aa29c0cb0dbe13941a3942da8a60a56a16854e815f004c97281290a26041c082802110e602bc1d48294a5bb21dc8f792dca60713942339303241953860b181670541537e458867ca8cb519444354dd8bca536e32a86a6a9b31f5405754d7879e21caa6ac4ed01d54b7627692dd2241534e28a843ca9a321dc90752dda5ba03aa42bc41d0c7e10bc42b8758a99f113c22684d30a5a04daa66c0c523de2054075829f014e095405254cb8c2e1092a64c4f1082d531e2b886008973217c25c54c58b32078a8c1c17322c2460a977d13f25dd530e0398010a983014400854bf89ce153a468c8d1013952f602e809ca97705842ec88810ff152e622f9448a96f051ca465331876a14cc89d8851266152d63959448a967014489f54b1813a11ec1e254af822604caa56c4c309a61052a55d41d261952a61f180750895529e12694a2a8f30174a3c531f827a5292088c111263d5296085811ca947054c1cf54a182a648caa4fc5d9293b011ca4dc7c51141526620e8440a92f1cdc19354958a561dc2a49c63f0ebd5156062945481ab036406a518988c610741e79188a92301dc099548f88e615728f3c4df09d22aaa3c3c78723cd52361ab9116a3cf463c26084c323cd4fa69f4870aa91718d43b6522f8a7648ba9aec53b079e4d72a44c5cf1f45521e43b870aa1eb455487a5485876a3e5aa41c3cf183952062bb8632a8ff109429853238dca4c8aa3ec359073d473606591cd261951ee0b9821f0e761dd2a3cc5fd08f6104aa3bc1ef03fa07ec827547383ea07dc83f44a589ca51ca1f5c48107d6219c43785df10e21eec46280ed07e21c2224cc0c1239a4b921f6d2310e150fae24084a509320fb407687db0f7621c446783ea87db0fb41fc887111861c22a3ac50b0a9d1d8621d8760a8e7137c2768ac6892f14dc24b45bb8b7a16ec26b54718cc608b2a33d467089551be2998496a8db18b48a9546b89b6138426e8aaca8d32b2c2738cb2a8cf089c22453538e564d4aa32c851085d50ee2cd943aa8c707d40fd903aa85350a407654618dca5126a24854ca8bf0314075545d876a1252a2dc6db0dbe2f9a766c7071d9a1532a2cc6db0dbe2fb2a2bc4ed10ee47bc38584b701d551560608afaa8a714342858100a8a313dc8c7544f87f23e5aa26c3db08de105aa25c33b019623241bf53fb821e4fea46ac74d0ea614ac39988d4a893235c44254478bc21c6aa22d1b9283d235646a8448a88747bc4449118a88313f42fc840ea8371e4c27c941aa87f2104004543d8bd617dc8cd543b8b321d4aa1cc3ed10e150de37a9426a86b19643b8543385ba50c61a89264a85f1ad443b9120a85b4d84442542b86960c9a978d2f10ed946f697691bd0ed9487ea01877d0e621d3c2d08545021e0d3c73a8329243e184c0b684c7230e48b2a14c03d0825509e32c877287d70fac38454258cb239d2a11cecd22315086124834b0735507e299854ca83b46e488c541b8e621ba492b876d070e4a5c390874f0d921b042dc93fea83317a496a5417876a4332a0ad15b27411ce62dc8738a827135409b5411a2320d04084888522b64c32a07c817102a1fbca06c8dd244d49560899254a81704241a2872b236950262f585f70b01501e087834924a91ec63d88008a80b061c0ef52a5a8061cc43be874f0b42487c9528770a8071df4398874ca80309cc19353ff8c2616029fec66104614fee39e8326a7f30b542e8870ca7ef19843ba53f583d60ca29f9c88923de221440980c501d603bc053803d050e079412a817905414e460849390a7e30d441cd53ef835a41d29f6c5fb0e354fae2d183c6a6ef032c9bb485790ae23829b3c85d11ba4d9a9eac877109621cc3858401017e0b049ea53e9908a23329f3c6e527cb21cc46e53e38fe2233a9f0c8cd27bf475c2a753dd85ee03da9edc631078d4f6639e8774a7af134420b53d5807a03fa9e9c3db08914f4643b884b26014f3e8eb8550a79b053402d80f6a5db18c497653cb8dce1aca9e4c4c109aa03e29e3c4d501f54f162d383c8a7870f3c90053c18a66136c23083b526654efe03a801080fb01f400853bd8e023db29ddd2d302394ee62ea92b0a76f196c45253b5830e00ea9d9c05901ed4ec60389192a75f1ddc39893ad8dd21db29d5c5f50b014ea635a91eaa74f217c44553a588ae48029d1c6b50ea14e861a0939f82124c32984c0d126114e7632f865d22bd4e6e3098632a7330ed48c5539786660cc29cac4d108a14d66398836d8ef24d62098c36d02614e4e42f88df0ebd49a69348496a7230d14972538f8d6a125a9c6c85108654e2e32d8448a71310f49108758a70f042c9c2c0db27070da4098538190960ffa8fec403080212448fe537f8d6a124a9bec4b501dd4dee01e8414a6f3043c39b9370a6ef042499153758d9a) (ReplayFast.packedGroup 6 0x1a4c2cc808d2b3a18ccae1c5790021386e1b98cd52ac6570c70d55c79c2236ac0fa8d6cab870dcc2908e450e9a09e4ac4c0911ce3148c08e4e45899a15142a084bd0d2e56ca70dc3730a421d3c125955e9bbf38446d581f91c8935ce1b98cd50a42386cab69563041635cc6ef817704ee16943a84d7399aa0dcc70d956d2ac60ccc8b895c2999f56240468d731aae066c6674e1b812238648b8808b0c4938667388de982ee16942d495a89bbf377c6f48d63033235ea6f4c1a7036635326efcd731bd206746ab4cd59bbe571c70c8ddd19aa0dd40488d2a99ab33546984e19ab8e377c0ca95c91c3533560ca808b012233546d98e19035a45c46ae4e1bab9a386c8ba8d9103ea53dc6ae55cd83f208046c88d5d2b9705cc2b48176ab93571c1b985210a8a1504ab7837705c657246938d4b0f3a1a5c6a08751040209f468e55c986e655bc17195c706ee15142a080830122371c3ce958722ea1a1411755878a4236fc3a882012b0d571e6ef82371b6202446974ddf86e613342678ddf1bea55bc57495c5ab224c526efcddf2b8a55deabb8d30ab8b377c1b995911a61377e1b98ddf2b2237d40488db31a3307fc0f88d18ab2355bc16f8ae89bbf02446eecddd1bbd38aeac88d1c8b07160c2cb85951cbe38aaad6d5ad02c1564669381ef1a455626ac8808d2b1206c40cc8cc6ab8715142a38d311a3a34ac1b88199055e347a93ed27d2231392e19f83371529072e0e59551010a08ca6ecc03b0021346670d91751b2133fe68c8dd91c96360467f8e47013e1abc01385b704ba45b40c14cf999f233ec1bd8cf6ab8305cc11755bf85c20dc2adec54f223214d450855bb92be257491f55b982124b92adbc45b0e5956d62749330ab1f167cac755b38f3a1d2438f558f83b605da0e7c1cf2b1d56c62908523043a0caaad7c2050655558e2668545099e151cab14ddf9b66377c1bd8df4ab5b1f143fb55ab8ae218caad4c5210ea1569e13e874cab4b334c0d68d5aab17562c67281ad1ac5562e0d7958aab4717040c9557bab1e55ea69ec1951a3a065c0d78d1f2b1e34f26d6c68f107d18963128dad1aaa06c46654dad836e06ac66146259b5a355c0d68cce8a3f148428f864f0c4956862a285410a8e26744f989e5125e55a44ee559faaa21a2caaf559d8996133c0c680730075566e2b98191002156666aa8ccb036a36eaacac5bf032537ce6f98e10aadf15142a3956f2b2a2bfcacbd56516315656ab785450a8e2bb45e19593868a2e8aac8d5911b5a35540cc8d70ab2356446a681ab1ae556460cf81971aad563e2df958d8062064aac5c1bb1985562666181a51a99561e13e8d54ab0b09bc1934e1999aa06ec70c5583ab0635c4665819b1aa9560eac181970342330aac1ccc7035a35328dfc5230a4246faac0d5812b0635340d78d7aab07068c0cb8d62ab0335546dd819d1ae155fe6dc86951b8d026604c86a6aa6b0bd4a9a53778dca4ddaabec4bd04ea09dc8ef557baaa208c2abcc8112aad37766ee8db106ea36b2abbc3751a5538d631f845f1a86026c71a4311861e0c42abac4e3187155ce35786baaadf151cab79571867e0cf419c8aeaaadf15142a3956f17660cdc57e556f8a8a151c19a833b161137ce6f9837b1b8d55b66978d2706f634aaab5ce091b820dec6f655698a66502a574c5450a8e55542a2854715d22b741a28b6e95d315142a3833706722ba257fc34706862bfaab3c0232a9955961a08c02aac70dc410582baaac3008c0c0555f8a4215142a0879d0d9a1d42aaec11b050537761bb83791bb9556e33795598b5a1762aabc0272a9955565a78adb2aa70cfc5af55518b72150c2a286130d06198aaa7c79d1ad955362db817eaa972ddc5b9845716e1552601385b302fd551e442941eaa87148c2909542aa8b17848af541f89b6507aaa1c261065555063e08808aa7f05fca9ec5d91fe722044014e719ce237a46d681af1aad3afe27d918e854b032c1a3940f054939c67388dbb03663552738c1ab0372358a14ec29d036606c475f429d9fe606f4738429b853a12dc14d553b807200d422555398f225472a9bc04710821f1aa95c3572a5554d63c692e0aa670f3c22d843eaa6328445078010aa57051ca484c99aa5631c422d8c98aa5b1194a96552f88b21174637552d88be119c635552b88ae118463d552989e61b2c24e440d881a4552994c4fd2651549e271845b0a991cb62718552895f129c25a854d23720492256c4ad095e1cb40848828826b036c1a981470269549622f863f2a461d6425484b30a9a4e9c21e552391be238442f91d7087a129c2a653938c7e46243729392aa4302ec27a849f23be169c1e3951f80b64c2407c45f58bea1c7aa8ec6192a37169431955199f4a3d5c33a8fa0a54b1df495294feaa2b02ec24f54358d1218ca952d515254a50d480dc5790ada18ca755ceab1fc23ed40d28e769d573aac0cc81b11d093aae755819b2035537e27294df0aa5545e458888aa9bf537c4455515a86a15ec2b7877d0e6218cc3a754a384a6528aa89c3e90c0154462d185a70ea553be20a8099081d4cc623093309cfb39f40d781a30376399a73ed4ef036a067473e54efa9de39aaa87d50f209a3fb40f7907caa1f543c0f881fb1f89543e7eb81f520655436145950b814609b2a84c5a50ea5541e04280950895541627284651d99)))) (q (q (ReplayFast.packedGroup 6 0xa9404580831a23371c00842a5810618d42a185450a8e33e4116843702f2260c51289370dca0a9228fcd1101e602446f982ab0a86148c29085450a82151c34785fb0be217943a886c71a9a0cacaa1851f02de16040418d3c9a9b03cc0488df30a42344434787510d8e17942f885fb1bba0aac2a184cd0a8a1504267854702da0c7408d8283038e0aec0f5821b0b0234f667c84371306288c50f8a2528a624da688c0f3012237746f982ab06e6148426685450a8212f4ae4879d2abe17d438f85e90bfe5544ab58093010633e46b98d111a7a05b418e86190d66160269ec37301e602446f995c9097a13342a085450f3a1c7caaf9551010608b40e395629a23150c2a0843729e6288423389f8911f223c6c681f71c0d223e0fa82011b3d160e6938d2f03f63472079cd3d0b06379407985831a9a0b7c1b9854704fa48a22c1c0f3097a4944447858304de09ec13e81d903ae45446e68d0d1c1a380c6698df90d5e027c2488587002e1eba2c1c88f097a0dcc07982f90a821514928879d0cca06546ad8d110d0a1a3c3a486950c62382470185831bfa397c2d68df907e60074a5d4d119a7a50b2447c4bd06e603cc17c85410a8a49443ce8d3d1a22561c33281950d0a1a3c3a486312afe37046dd8dc31cbe16b42c38db507e6176444d889d104e1fd44478d55003a0582447c1c303ae35c4665816382c6223a688c4bd06e603cc17c85410a8a49443ce8d3d0a46148426584cd099e358c342868f0e921a54318862f2a9605a40e1826f04f6075c2e280a50d6616040068d109ac714843a8827d2859344626584bd0d1e1d24318841729c60f1c0088d1119ca38c471283f51ac5371e26584cf276934466e38d111c6e388424883f707f227f2715c09f00261abc3d74dc799b2358a6c0c523099e35ee13380a49ac7150c2a089f913ea115c5004d4d855634f407982f906e6148c29084cb0a8a150425e832702de09c4139826f04ce04740458093010635343ce87510d0a1a3c3188231082e0f1c0c380111af6552c26584bd082e150c7018cfb1bfa358c7044d7b899612f420b85431b8236e467b8dbb1ac710dc66c89f89a9b14843a64d3d848603ca66accd31ab6066c6bb40f381e6024466a4ced8a4614841378cc699ab0aac07985230a4204741388cc7ab5e0c9a661c2af0d3a36046b6819b19d90abe1578d4d1ac606a466142af855e331c0ce8ce4855f066c0da8d7a81e70b0407982fb05c638ac15795d319aa03cc17182ab2b9e099c69e95d50e2e371a69ec16b0062566c0c94cd581e60b8c15795d319aa35b468e87170116562a66ac1ad19aa022c69e4cd5abaa1c5c67640f3855e574c66a82ab06e6573c1398261060a575c0798d3d1a4d575e29095d50b7e1d342908dad0ea15756ac59598ab9f148c29095ceaba70aac291852104de573e19382150655335666a8de4ab3b36e40fd8dfc99b30fec1f98cd8a85b386cace95869bcb371c6b681fb1c210abe6f2942d055e3794a1682ab06e6148c29084cb099e1c5cac0816904de09ec0bb8327065602942b685a5043a086c008955f0d46023c01d542d85c60bec1608e2b9c561c5c3c485450a82151cae7823b169229b45cd8ae517420314273833f0dca50b2ae7c5430a8a15042a395cf2ba62d1c5c68ae3173e0cfc372863f07063af43af55d39a4e150c26584bd0126022c6dc84172a59573e2a285410a8e2d245368b9b15ca2e8406284e7067e390e46483829c5703c41554de59bca335415583730a46148426585450a82133c2a3874d1a9609fc13980a5064e0cac0b6835d04360c14079803b002225944af89271292514c4b14cd586e615142a0879d19aa390c7158e1b2b3b07fc0fd8d669c57150c2658541097a1a3c3a486950c62552c7018dfd24a2397c7158df8aa970aac1bb81f103f6354468e8d5d063a046c1444e438a86132c2a084bd1b62561c34786950c6255fc6dd92511cbe36d4715c40f07e6552a6f2c3730a8a150411b82af0f3a36c466a95870d1e560266ac26f04f609f4ae742af9b02371c0cb81a1034635b4676958f1c850aae1b985230a8a151c66a8371055e0aac16f82a71bca38ac041808b0496567408d93272b86574c7088dc703e236aaae9c22d0d0a573c13e95d2ab8705b4ae18172aba7386cac381ff03e207ec7e355cf8a421d44144863102ed38ae15785230a42573c08e923904f61d448ba8e2aaba307bc6ad55cf855e352c6f285230a421a5c91c87509bcb151c2a2837319aa0dc415782e30a821e746f280911a9537962a3854506e633541b882af0a820b8c3ce82ab1a96020c290874f0e9a1b4c8ba86330c2608b2157c2af04863792ae6cd2f1a4607d468e55c98e92557a8d9c2772b513796ab68df31bca151c2a2837319aa0dc415781850106022c116959f03c937962a3854506e633541b884cf099a0abc0c282bb04c605bc2658205043605ccab685791bb3022c6ec42af855e379270dce071b6207f46ad4de59c3655b42a3854506e633541b884cd099e0aec0b5811b236535ce6dc8dfd06f63792157ccd50a8e15141b98371055e098c0b78e1b2ada35cc2658541099e020c045803b002225944af8927129e256429a940aab6713342a28541097a1a14ad9556382360a2a70dc37319aa081470d95631bbe1a74aaf55639c36151c2a2837319aa0dc4ab1826302de) (ReplayFast.packedGroup 6 0x14746b34625812e03ec0fd81ef1c36363428ed17506ba46fa0e5c09701f6072c157c5450a8e0dc4ab78ae8839703cc04b80fb0a3a1a5c157816f0a861514133888f063a00444ec89f30d12079c0ef82230c4a18fc4f685fb0395223e15782670d2e05bc07d80f3012e2ba400886998a8a151c4f9892f068e25d234bc51d01f6025c1e5c05128090abe28e80fb012e0f2c157821503be1a2604585828a3b03ec04b858305f20bdc16080fb01e6025c08d80930396096434b8699111e14743444ae99aba37d40fd8db2911f150c2a08bb9177a115c5db46998a8615042a38b0f1626115c58646978a8615142a08c6518ae115c626468981e6150c2918541099e1b941a3868913c22a7c631801109da53346c087eb2b722ff2344d45318aa115c6254259ab3a35820e5c5450a82151c34b40fb81e6148c26585450a82133c2a381691bd203ec0e582df05f209bc13d81c303ae0294041803b0d31072e07d8de902ea05a4079809704b21a241e582772afa223c6c0851d1622397c0e58ae8962305a46618da71a0e397c5888d94998705a40f88d091b86397c6da8b1189222ba64ee8010911f37a434483cb2afa096404b8ae9111e55bc6fa8d9103e236ca447c16901e6148c2668331111d2ba66f48689079655f407d825902d203cc29185450a8e0dc428e888fa64e5684008464f8caa193c2c046899bd203ec12c85230a8a151c344888f06e2147499395c2911f1a248ba809723660aba344cde901f609640ba816901e6148c29084cb097a36043448327237e55f404580830126397c2088d110a8a151c4f9892f12ea27744e989cf068e0ed4709469980221a5e4f989e5125e25d4a2989ee8d1337a407d825902d20c741438d8101e615142a085470a3a00444f989e5125e0d744ba94530d9a27ba28ec08b0106371a1e5c5210a460cac04b84cd0a8a133c2a382af0d120aec1b84259823603ee6f48175032a025c28e8d271a5e07c40ff8d231a8245d41e5830701f634ac7388275050234a41578d45042a087410d86af1a3e350c677825922da555a07dcd3701e612f416f82f904f609f4680849f1a8a124407d42af8a46148419382ae8d13025c29185210a8a151c19582af071706141b842af899a133c15c956f1b6634646fa41cb9a1a38342488df881f715142a0854718be31645888bbb28a6317204bc5450a82151c07d820b0422084c04b824b048e072c676826f04f609f41b8828d05c61e7467f41cb848e092c07d82050486025c2a2854122e2072c0bb879d0b4a377a04bc0fb040a025c1c595cc812f090c07d8213042208140798625012e0abc3448697012a0afa34bc5410a8610dc6288c5308ca310a344c0fb040a025c44786972b8d0afe6cc81f51bf90abe67d8cf4812f03ec102821301e6189412182110416150c6a88d5b19e207e46b386890d321a4c6b0843716ca0abc04b82be8d1303cc07d8205042233c410986250486082c2a185450a8202540468d6d1ac21e7421b8b65055e1c5c66746259c12368c0fa8d688397133425e87212b921c7a07dc0fb03950afe69181f903ea18920e5c0911a6103ee079824701f615142a18c570a8231941258c6908be024404a8d3a81f7091c0e5833301e6150c29185210a8e03ec107820d04060ca467a8da319fa35341a28dab161e1a7c21b8d9881f7091c19980f30a86148c29085470d122c3c15f956f15da0c9c194820915d203ec528824304962b7458a82c90c7e37b207dc0b9099e12f407e809701f50afe19984cd099e0af415f8ae984e25622344c247066603cc2668541099e12f41a28689237e0af415f8bfd0582564417182e104de09c41398c01150e477c36d80c117f614cc97d92c3007a330c5ff4689868e0ccc29185212ade0ca4104868904962efa344c541068e2ef42a18e351771072e12381ca8c4b3474a7b8d408397148c290833303d20ca467c84cd099e55bc5748625057a0afc171826f0d1208cc0e5808119a9072e0f481f503f2359c0e58081055d1a260f485450a82355c0fa81f91ace1a24aa74d579aee356c447819d2aa2380a312c0f30a46148419981e9065233e4107820d19f633f41858e090a8615141258d4d0c4a315a6a6c5430a8e0d14587863f162933f62a185450a82300c5fe8bf9049638d45ff4cfb99f607d40fc8cf129ee33f267cc333099a133c0ca82412b8a55ba312c4371a5e026c6fe42a58f3a1d32079c0f3054a2dfc312956d040a57325bfd5771a5d189631280f3054a352cab6837303aa2dfc72295a896ff189407982a52ada352c1b982452b91189607982a51a9655b41b986250d2e39148b885990c661864ae64625854a56a43da8d2f1a82080468e42ab8e920a2a152c0f30122355cab582a51be6150c2658541097a022c04980831ae633e421b8625171a367c20b82ab0d1e2e3c2328b7e85570a940458093099612f404880f31ae6020c67c8d572ad610dc3128d9f082e45c46ee82ab1a9a0c74aae46258c4a45c470c4d9f8a8615045c68b7308c22dfa6abc0f3012237746f982ab06e656c4acf95b3063a355cad442a581e602446ee8df306e6022c0498d73054a55acacf8d63844607926abc2771a9b386c4478d5706f6355269ec5230a42147e0b7816d06550a9607980911bba147c152821501160792152c2ab0a42148c195826704aa05bc07980912a86)) (q (ReplayFast.packedGroup 6 0x18fc9c450f5a1ea43ba998c32f04760df2236c4f708da1562997c05307be104c20a8471097651fa990c537241e0ed49c688c4a5fb01ec330844ea55f11eca5e5297865e0df2948c4730ab212fc261844b0a5a04ba06cc53728b9028606c80a10021498e2e885cf14c5495619a833915f948a611d832f20ed483637a9502a3ef0534a9051f58dbe53c28f3c093265d477609d93b0a37f13b49fc51b389c64832809c4ed26a121a626e88689f6b138c97e470989da1c2275fc16b2b352bfe19e8afe993354b464c4e8588be54ba73ec533264139c60f794729c8b1294a344e3789da4aba71ac4ed26850f661d483d89b5715146d54e1b89da479a70cc36124c504c606d813086bf0d7c92a4e1389b614cc9994143819e050a706c4ef093d38260a88ebe82bb13ec0ae478782961e1a038c13b00e1380e3958339269537e639b921c9beb09a43774d4da8364642411c317104620843f788db1a9937ce22783e3002137a608581390239377e2a584671b9b222c45886809b87093c3c2839a8287050c8fb47a1890e1e82223c45b079e10f2203c4470a610f9e0aa9146806700cc20383e699bf107466f47098dbe0b343844dbf875a02f424f4db5883a54ca6d5c489075e140437484d69b3f1caca924d91a3ba0dd41bb8f489adb04ec08594909ad3042ca954d2986b24a9242bc45108fd089e0a982270f26157404a83a2844f054c91e901b1b76367c39887251aba364434b83ad0ae615b46b4811f10ae114c11394f51a5204246d58399049a023430184129a5326b46948dc31351089e1d883af2a0e112422582270731215e08f923d10ae368c1d883af1b6a541c1cc83331b56143408489bf136a35b44e34db5823e15e40b9923d1b7e02541cc83331b5636d408489ad1a52370e4da89ab1b8318b467d4dbf9e7a3ddc0fc8f9a9b771e346d8c6cd0ea535a60a98d951b3e1cc42978153247a406c6c886971b620e64199952b1ad136d65088a1b142e284c48784e10a6635b26d8c3ad0ae615b4126838d011a021404a86030266104c49a8db11281367e0a9923d203635746c886970ea21d3c36687930efa367c081810b1b5636ce12383989b63250ca3689329b570ccc6b4885725ca456c6d1888506a256f44da8da7947e4ddc4c54da389ce13845144d69926a25044a18945127a24b4479853508ca13b46b44d9f8762122408e8d9f0a6136460a982471b21367e14080969b2b091c1d1469782a648f42bc856d11561e4c3c6877d0c661a5a6c8c34b073136362b9856d0c0e33d43014d85817245ba24ec4ef093936061d883af08e635de03d844a9ae70eb41d785730ada13dc23c840f082201743014d71875a34026b6c6db2891357605e86d52775215e49289030e56357234bcd6d147e28dc36d83ad1a0228a451a83af0ae615b450985370c5a35c427f805b19f2105422984710c06287c17e869710ae343439589b49ae30eb42b9856d0c0228046aa83b5220135b61d68d01076215e42be800f075e15cc2b680b905e648cc9e680f72766180401e808f010202340bb844b0506198c4fc826d23fe13646b68a2f142e281c5118533273135b64fc8d6d145a28545019331144135b66b685d129f135b688290970cd6441a6b4c6db2969359e0e981769abb248448d891f1206243c49284e50a6a119436d83452891356e297811c9aaf14d4a824d55a9f628d267ac47b19f1225673e8cf5112a3ed40d68e849aa30eb41d784ff082935360848d45868a34f63ad8d3b896e0492698c5fb03c934a64de8d2382a648f268fc52f02a6047268ec51d073d346639b874e9a23151424483af19971bd46654d0d87621224684c10f0e6e14c2683c45319e227e6683845708c227e2683ca0d08b627d2680c4f52a2933fe398854519fb0ec4244810b0a6133ee29a8457083a5194a0f4cf9875a0ebc02d84ff082133de22a941699eb39f474e8fd70336404a678c3ad075e5102677c50123a133b60ea917099ab13cc24f4ccf8a0212241d786ed1997034c26b4cc3a88a0492631c51d06553156366850105f64a5a625c9d3076a2772589ca1b14160ed45184b1185a65352586c77f27592ba623981550ab9223e2f493aa8d3313ec9084697899e12f402e815901fd1a26285851923e90abeab18398812f025c07d81cb0a421474157839b07321d24ab145238f220e6a290c5210a4636340fd8d508a4707c4ae845219b6235540fa8d848a3b0d2c8ba42af855e025c6f242af81f6025c1ca858284b3166c38986068397386c0e581fb040236fa0e5cd5503fe359a07dc09701f6147415781cb1a7a148412c85830116560caea95a52b9e16fc0f881fb03fe09a40c98d511ace00340f5929084b3025c07980fb0a3a072c2a08b690a862d94291825908ae2d8a291c09701f6024c2c14521812e03cc07d851d0396150c2a28db11aaa07d41008d851b7e148410a821b043a35c467b8dc10b6e009c2918ccb2b0600545b78b6502fe18fc21b87fd16d609643fa869102c2162c6dd4523812e03ec3444521812e03cc07d8d551b6207d46c282011b7e147415781eb1a7a072c2918521064e2ba413382690d321a5c0088073111e55ec0189580911f560cacc959b25211a5e2a2854716de2b741a38b3c8c4b168c72f451d812e03ec3128db11aaa07d41008d850a3a36fa312c0fb0c4a356c0f881ff1aa2) (q (ReplayFast.packedGroup 6 0x28488b43d380e24b32004c3d318c200241ea93cd0d6a1cbc1e98c6100120f549e686b509ca14d461e84610a9a221c42883b52782029c0a68610895f12bc1fe53cd89ca14d461e913d09ea316a1eac3d318c22c5400483d501720b849e6472fa44a316a1eacbbf09ca02e429a854f110a456c9d08bff029a48ca004c3d318c22c545509599177e560c44291a910b2456c443853507aa31a439886f51c322ffcadc83330eea18d43308c53083a00242238c5b268e30f2004c7310dea456c70c8bff2b720ccc3ba866118a6139400486b50ea212b63138cfa8013177c29a8497092602a405583bb00110f5636d88b32b0e2ffc199925e801321648ad80c10a6a14e44f389eb0e621bd470c8bff021256e409183330eea18d43308c53083a115c033806924021c34256800907aa1cbc3d9559987a62a8458a8c612b0622248f78877110e2144442915b0182139429a82cd1c6a448471b829527424a3c01e86b50b8e31a45ff80a70e6248cc3a886270126566461e84130c4a13c496e55998a6a1184acc559da68e1894209521b829e02e490d559b811a0e6289ec461076a44f42a6558b8a62186c3308424ab030b74ab85185a3be13c48c254158c96128a1e9c3d3282955fe02a930aa85b13fc02d8055285a03e2929c10d0172013c91f927902d20a0a1e9c3d324a6053c1738941127e22ae05c88ab2341494e0a782e723c6494c06980b9246a46848ff93c701ee043427f90cb078a4dbcabf8a35247d55fe29a958128163244abf8cb8ab03309c606957f88c247ea1e9c3d3128224fcabf43d387a628cc51a957f829e02e48d082f3115703dc086923e87a714d4272854f110a456c0a7923507a6562c3be88aaaafb0a2ca7b93baaae30d446d9542ba27e4b32a0ad41514b22cd429a84ed0a9e22248f7942b160a55c457c91e316721b6c44291a90e561d6c19982dd1b6555ee1ef9404aae313b42a7888910ee448445386b528062ce2a15d42b280e2be2a15c0c5059a55eaa0ad57128562b3c29a8acf09ca2a04abe854f243e2214a0a8a92a85755c40609581243e50ac65e8bf12b060b3444491ef2af755fca6a542bab021cdc08780c10db655ec5f482cd281e0d1c14f8255285555ee36d9583110a46a4ac38333021e1cdc19394a104e236caab8d4072ae203048f1957b23c6560c442915b23520b74ace86db2b36561aacfc4ed01de1c2c01e85c703c9567616e8c332b72566e1998db382a636caab8d40723c655c2accc3f908655606ac08c2b17d24ddc9d08cbd2b231faca179402ab0314d4ac1888522b60f4cac59403254a1ad41999580ab1730cc9d08bf087a722cca298bae87a3125405580a90e1a21cc249841f08420f4c1e886b90d6e1eb2ac4c0bd0daa4612ac3c6890eb5560e29a94beab032214444915b10ee56e48908baeaaff029ca50557d959e2b5ca298a80aaf732f49888c2aa96b0d14a5a5577a3e252faa22c05128894e8e31393a2aae32b3c56b8a930a6a22caab7c41b083a14c42a18ac2a643118c2e79321096621a2ab6cbd12ad70cecab1c23b0705557e060926aaabb2b345598a71076a090c7ba837b1e9d4f562e793d4aaa30cec19b8bb2961355c492a8b08aa9f1d44a8e8284aa974a1c182514b867e235c255914aa5b7042419b92db2a41550e2a0877b26e54a7694e870aa50309541c19281053d54568ad91a92a2954be19f8ec70a32465a8e6d1c50ed9467606280eb239a1f6c28c91a9233954961978ec0aa43042419b9246a217442c787849121f54dce1b29379098e4dca46bc6db067e0e0c923882b0a32235aa8ac33f2a0b4d2c28c92e4a5bf0ce496f8e02aa070cdc06095b9225a3382a7dd15b2352049c28c934aa9f30d748f454f389da0b4c3855333883a0f3c99950359fb239c481a50a9a16a410c18690a8a8e31b7c36d8bc28c5302e431450af8aea05b42bd9470a07b40f482b90af061a432281ed4f3209e0c2481e54f386260c2c85554f1a0861c0483254e3875e122426b467d8c5a19f2a66c56f0aea1804a7154bd8a6a152aa48c3c5012a43e2a39d15103cd490626f9240a8db20fc2cc95aaa8d351a48508691214951a634d8695213d4756107820b0ee913d668084f523a94c262619308a88b01cc1218187013a00ec1f1847ea12701cc0c694169fa741e47e9820121254f1e26093c6a883034401d53b580e60f7c9da542d9b1a13fc02d930b0ade15d472f86032959506e12584752679440e1da85d52205432e0b7816b05753c2678490c70922432a942c4bf2509505e1ef803a9b1b016c6c68d50a4ab0cdc92a5405882e10449fcc59d1cbd49e6086816f04da15f489f470d890214dc43a404d8db649e2025c04b00020132315c4630c560edc21447058e0a12a438652218db618fc3af922129314ec629b84df0b9e0ed4920d2410e190bae069805905d603fa98ac36b0dea034c1759314a75b0bdc9d953ab925224ac008405581a2015407c51d5a64a47529b7c0b9011e03da314c05f27b918469b793ba80571b6c26f87070d6e5384151802b053d0c561b194ae80571b6c29e848109be14dc422870b0e0e0ea42d8802b0b0e1cac29e85d102fe1ff443d86290c6e107c308831510e94e66087938d817a04729a8c41b083a2b0403d934988e24d2252ac46114a6114c232845714b2295403d93438cb6102a999c6db0e56) (ReplayFast.packedGroup 6 0x10b621685090865292ea138a4b0daa35741ca87529497348c36a8a4aab2301cc0c3822cab034484a51d3e32741519e3a4944d9a46292aa18c5d116e948c6918920ea853102498c50c584e20caa861d073218a19c4861542184820e62905c6db01824b9a15bc349056e482a92cc0c124b150560c381e2a81b150408c93e1a4c210ba9c7cacd076a2aca993d3271ed94ce626f84ed15914c9e77e80e51cc5499e0c682bca483169c72f51db96922d6c9bb8ba0a37b07ec804512d84fa347a6e1ca91059a2eb225ec4bd0a611cee2a291610a621cec0b94d238b42168c2514a5589be13a464048d5a19648fa3d8c3df082d14e635a849684ff13c4a26424f807a02720c8c009116600240c8824f04fe029c23784e50a6a370c23784e50a6a500c35a85388f0b115ca73446f8196560c16691f129a909fe1278191001211bc3c891db0a7e2a440848a910dbe348c160827f15a61cac95f82f111b6237405e8a6b10ee1294563870b0e1a17549a88aac84ff09fca01446f8012064412780cb0dbe029c16691bd049e0b342768191014e1ec423787848f630b3406586df14aa49623c2c2cd019630bc9d0912d29a911be1a3919c849f0644004846f049e1e143d888b38f222cba3d8c53514e622ccad48a848f0b50cc004452380ea02721a7c0530139093e2728535014e560c4428887111246a42ef91ef251e0b0416a8785280e02f4ad5824f069e2f9c9c79598849f4a945a6824f0a451e1627280a72b0622248f7928f110a46a48ad85350f0a1ec419986892b724d2c1ac8bb28f634a943c895a48f0b560c27280a7111247bc94782c1286111be0c880090f6229fc3c2846f280e2a42237c919123614fc0538109068a1cac9a588db0bbe02f42528ac70a6e1c3424b945d083a1ad4556879125d62b0423783db11a91ec600481910f621e448edd59904fe50828ded5a124b11ec669487b0906b0b745f647b18f6250cc5d647b1906a1b6c12980c109da029c3d8872b2696237443b91ef1a460b0416e827b05e21c2c0768b47037606d43c88fdc9277106c9a44835a8662fb23d8c33307531e44a51419180120ea43d894a1127a24ec0c847b1906a0ea400494a10f61347e8b39414965f0d2ca5147b18f62246c48c879125d6347c548937715a51ec63d88b2e9a3f500c39891bc965f26c44da819094b71faca0647b1a6ee1ec4ac893a094af0b3436f8877102a448414f86b504aa0a1a527d055207607ec7e547b1947e28ec0c8c2490f224bac0a98d1f0f6204743a786c7227e18bc8ba864f00e616040c8822c9497459ca7847858f0a2b4a495cc0b0baa2d6241ac3a9001220d4ac08bcb1a46347c3d882c105e24c9c35a8b4717c223c62ea8537076a490241ac3a9001250cc4c589890f224bac0a9847b1a3e1ec408e874f0d8e44fc31780530b02178cace43a9925600241d4883509ca1b7c5978a530a6a11842a6888910ee292c44291a90f2256244788a5714b644f493392bf0e6e293a525c2c105e2292a597c4e504a6054c8ed94e708a6118422b893112664ce458e483589ca2cbc1298153106a539c229846108ae242c4848aa926731e4408e913f073e14b41f19466906b1b7c44488771a4620d43d84b2fab9e560a52ac6b528050ea649586df09ca14d400483a9165e094c0a995c514b61e44919839f149e0ccc3958a55289123c647888f30cb256ba8edc88910ee476c89052d987661244a144b2f818a0b34272853525b238dc89085c70d6a459c3c887530c4e18942a78887111221448f78e3529aa00f4209845308de10cc2178491083a2cba96cc53527c10ea61d491db8d6a1ec63c88d1f0e990ea636f84e50752230c38382c11a450ea61d4825302a65714a5084e50a6a1ec26e1d3390f63456c14a93a1152914e62a786df09ca2214444915b10ee1c1c97482c12742370c52f43a981960fa436f84e50a6a14e4ac182cd110a221c444881310a221dc8f794e11c6e38d494785c7007a004c129815308f6476c20985130a2e041408383b3085621c422b83a90b6200943d84a4ba5b2292aa78c3c709454d0e2379342a84f1b548c2492b92560022993c7912439476e0609583110a22248ad91ef25ca048c19980650732027416091daa2d313048b45305821a4c9a91ec359284d24ae98294f112561d540a9923d15de1184ae4492ba86624ac57e5305ab7a054c919815309ca14d42a7940b110a456c982923d85ba48f2982d30514e556ae36d95aaab7b53c429a8d2305ba0bc4ade8bd1150a1f7c5a655bd89ca14d42a788852b9a56a2a78d4332b7950dea789062a69b0d149a6478586aa1e14a1b55bdab8e115c0a9847b04a614d4ae995d12b5256f454255d395e60f6c3c8811d073e14b4a3355d18a6a13942a795cf910a57368ad930582a6094c3c8811d073e040c98255c788f6054cae355c989ca14d42a6888910ee054c57e86db0f22347c91e874d106b0b0441a55c78f223e72ae2c78528f956f6a05923314e556ce19995b184920e7aad7c73125e61db2ad5d587066649926e1c3591b85569616082d50736093c56c8b4d11662cea495c785125224acad255a98f0a23e447d95a5a8061cc497591bd8d8e46f43a755a18d6a56663c891eaa4e704e408591a0a3bb47749394009801235a44f689e907a7042c09d83d2a79b042c397c13b02390f5605e931e8143))))) (q (q (q (ReplayFast.packedGroup 6 0x4cbc61d45cd8e6e043c1b2832903d64fec133826901f64a249b9928724660244049808b00221734898951d0c660a2c2cc941506091736369874904e6471486145c98dbe03042768347147a296ca07919d2ba6027c43b91ef05463164385870701de058c35b87fd22d6097a12bc599265d05d601489e513c6277c4f080c109da1be45fe95db262256e463287eb0fda1cc4aef887723de205442f800901d603bc0538c51177a1b7cac08e3705460a7c52b86b50b9217442e6802302fe095412b83050ea21ff4144817510f618343194c5193c22794aef80090e620dac37a95af0eea1c2c31a86610966314422c9200abc301cc0c3824322ea08b2aefc73125e71de497991c2abbb01d41f184d72692140a978c7310ef24bac978874cabb700a45fe89e513c20cccad5834124961cc45de80090dea1dd431a866118a2107422c95af290e189c3a895d98da6575e36391c4ab5f1cc437a87750cc2314431a924b001227944f085d116d2061416f82b504ca47140ba95aea5030c9c11d9280abab0d7411855d38db60304276950511861f6c38380eb0d6a029ca268750aa0b456c8d495048e471de439155d18da218c43a855cf830a090c11455cd88e2102a43cc72b10f2380a914cacf06d6090c91455c78052571aae4d1290316014403a83e30075571e9888c64ab8b017420b55af8486116420e862d2b5e521e33d8861115e12cca4355bd90be21b2ad7c5c70b9e078c02e8c3aab5756ac5fe833f185d56ae19b834518c956a619d8bacab4b2a7c19b8a90ab4315b42b98602aa9f05b4a87550b8ae615f437b94e2a15f05ac857456f8ade15d430054838ada15cc3004029805251f60a7935da34248d428d9253a4360bcc34b9252a54302e49d6451b81720bcc0a791a1021a486c9e380d32196146a941c56f0aea05ac0b4860103c1428626f9268995b1144346844a9497074c3da451b8d2e48fa014ca4b0052146c656879302ae44d427b86650df209349319282849b0bc4126802a9dab173c41a4e3fa3521d7a656c24707ce146c33281570df244d43c9802b078a13042ae839f15d20b04178838708a60ccc304947d195a120429b92a11c7e174411c90a09c7f14fc5a88b731daa2df2656c6f90cca18242768cad190e30245ba85d1106932b606085cf1c7e4d74656547da8061cc4369946d8e9e516e9cd876ca6bb0304276853f0db620d4a4193e8995b173c2768b99195a010c9ae835128b54a862e792a0a803173c881c3b51f2112e68c483cf0971146e123851b22054cf61da8a8ea2071be490983e715922abc3c9802b07a20bc4536860922053b56084872b083a21e49a54c7b80863b5228dc02b05e20b0406084ed02ae14fc37c921307ce18243c9838715d20f44a3e933d0db60b7428d9401220630345e68c7b02121cac95f841d0e1a236a28dc53f16b62e545c78b7902121cac2408537083a0f3c439851aa803309c64193538baa20d299ec6f90c122e84648910319710f46a8883c883231cac1a2934b11b623742ef83d08057055c3c983a28053292c1b9811f0322129401482c105e200ac53583870ba22a4441a8d2915a520d636d872b068a4b12015c24700550e1e0878737106a0e541c3940123d500ae0148153005620d6087923304e2348a015ca4b00520bc416084a506e6047c0c888350db600ac5ac85d10e160b7443b8a5b175900ae36d80c105e20b0439583452696236c46e88e110ee205438585d1172600ac16e8b46906b00a452584a506e6047c0c8933d254a20d4617533d85e21be41c48359173e17445cf86650c5a08e499e4835906a042406082f105824a945cf85d105ba51645f6870b1186456c409812b054601940bc935184524c4c118483586660d049528834a67b4284a3690a4a4db15a42b88602a15318b434050698c5a4a72014c247005141169bb8a7e8053054c1cc834b0052292c1b9811f0322054c1d1877d15a61b6c1cc8333158e14dc252853f15220424395934b11b6237442885df0e1a21dc9a88aad0b9e118c1da945d0e063dbe0538dc38d6a184251ed40f068e0a7a51cc7071186456c8d4936325c900a60a983990696292c1b9811f0322054c1d1877d07320ccc7b786b52ae200a49dd8751016a1ccc39a826d02e628e46e1862d20e642d40f8904294735164060926b17da0b343d9c62d215100a635a8665094a1d142b594812b32029ca85954f050a1694319926d0c1a184c0ca80291b862eb48ce8c2e863711c499e4029a8b20304252831b09021ae435b926b0212516451c8a3d17da0b34014935320d60c348344029859a030429f90450cde38dc9f488c30b6a456c40987b302560a8c401802902fd411682281f1216d566608e8287021a09b218dd459196a2f84395934b059a237443b88151c6e483c15185c70ba232040bc8b9300ba07920b3c16502ce0c6a9a9d17520513dbe5258373023e06440a983a30efa089c252957128b24d4c29b8f6f0e9256644d88dc3276249a43168c0b014e04749938053227d566629b9459018218b4935945914762fb4166926920e6029c11c811d264e52cc5cf4f6fab32370c7b75599a8b20304935958117d94d4e65a8c2526a62f82a86d50d050952062b7857b0c65461605e91849c1b13bc8ef93251c19509e08c8530949702f45254d238e6e0cac193851d07121d3a2b5c56b2901) (ReplayFast.packedGroup 6 0xfae1f392db07d512e629b85cf28ba21a42ef84b3118a483a1f5c3eb0322043c437854102aa0f1408e80a70c5a1cdc25c82cd25024cbc29b84ed08c60ed499a8d3524c112e60c8810f02aa047405a86f907d6199431687370a3e15046868011014e21bc06084ed0a7e12e429b932118821b6c93486b5226244949438bb5068e01cc2e687b72a962d842e88239217a41c494e8095042611646f98c368f6f01441218187229e09ec0f144b98c5a029c2768c3918be173c23186db0e164a7446188c50f6e08e4428803d16ce12e40c3807309925036262803a87d70fac0c8532fa50e2ed2940d2871775383616f818529f121be05e8e0c87d70fac1669229250e2efa1f5c10f02aa04740539399018213b429f9229187a31a462d86db0a6e0ed41f584950d6a21b443785df226221543dd88c50c4e03b438583fb08650cc616f8330897350342168507287106460c884b907ce4cbca2d877b0e621d343a785a10cca4a02a2dd32f05a603040aa935f078a516c11d88d6a8b7199408f86f9182230a42e783b51f223d9c30482df06e255447c1532f87ce4cba906c62f241a470a997c2d3023e05549148c0d26be0f1461383b51f2e3d9c3bd8c33067e49747c18b5b05be0dc225cca570323030429f819124522ffc9af8bfb090213b41f3815525b62fd460185cf08c60ed436d891908e612e45fc52ed8b46166420749eb918621648c44191a5b606424ebc73118a6275c4ec92f2832327ac9af80c109da0f9c0aa9229078a06449888c5f188214dc1da85cf08c63e3c2398c57079e21a4072918a93d74b6c4f54c1f939e272c60f8c3ca5b71dec398874d0da61d3c095928191461304a2d49eba6be0304276853f0df20f9c0aa9229078a06449888c5f188212041da85cf08c624647b38f9108e6182462b82df079e51c49f448499092279e42886108323279c4f58c6918b6064461e52298f1e4852763c2d301821b7c19d8ac193be20b41c14a398dea0dac3ba49b385a613b436d833f147124667c791551f3106461da85370902042406084ed0a7e1b6c0c848af8dea1db2417c47329511f8e2398e82879b07bc7f8412b8f064852057c0af00522a7c095928714fe032c19d82c70dbe1cdc087891912360f3456992f306ca4a0456743cd815e00a454f812b250e29fc06582c70dbe1cdc087853f147a296c46b825510d608d411b823b064e0cac5358acf043608743f1811b10ee024c045882f094a2b1c38584810b8e21cc35183cd2b3a229455683cf158120be9a386d52ba253c23f1d23327324abc05384a5158e036455647dd8dbe0b1c38345cd8b32180218bc23d0ba24b6a095c0af1522042401495a5153e0cbc0958a7f058e032c763412b815e00a454f8a912b4a04ac48d89190e624bcc18b82d1245229aa18bc12b0dea00a40578a9f1522569448d89190e624bcc567823b266220bc458836b0eea18d4330867d08b22b02095c029015e2a7c5488ad31c06238c41988e10fde237440a88db10421cac36d81092b4a047c197831903d20c5c53f8371058e032c151837d025605e411a806504510c5e0578a9100522a7c5698e0311b60424410872b2b4a0cbc18c81e9062e0954471883311c21fbc36d8919123646349248325070202fc16082d100ca08d411d8a6b159e0614a7e82bb045a1bc43274175883a1c32057c17501e602bc6868737021e0c1c45782d3018200a437c89b325120d9419382550fba1b7c19d89df053e1fac429881710264b943f188c30a1a145c5889121014e1ad48988627289a10c42e6849119611f761b28737021e0ca40f5832704ce4a2428f8d0d09da1be45f4862d0b9a029c05e827929aa2f8400891310fba14dc31985df0b32168ca2e932f1795173639b810f0a3e17324d9c0c128b226bca4389b325da277c52d823b1979521e4d7945905a6030446b838317da277c41652ed935e516416980c11366277c3f5882d10a6296c972837f0a1a145c0ff8237086210bc5cf83b325da51e464652ed87e60fd480949df85a621dc8f788151c6e44845888ce1053e0a8c357809f13bd26ce4d7945905a603042768bed2a0a54bcae988c30fb6213c0ff8be10e0e2c4429b84910862145c28a8100935f0cfc19d8bec815f05d445790c305a600a4628919d21860b4c06084ed0a7e295c5d689b3135e30ac36f823b248e0e0c083882b105a456c409887723de04a4151870b241e2c44670802103521efc057519d8e6213b43bc91c30e9a1b5c35a87071186456cadc89b51362577a861c3372b51314616980c109da56aca2c9525175a30bca828a3d281e467446187db013e0a8c383870b19c21abc4ef4c1fa5da4bc2457c17500524a1c06089e30e620dac9ac86f50eea18d433088af14af0b4ca9248af85a613b46158c1f047618b420e84590cfa521c45688b5115e174442c87e310ee2d6421e82df030a090c259959e93c70b4c06095ab2a4a30bc36d925d11ae54145ac823511861f6c16f81852b3d277e12f916d02c521ee0d0838282eb0304014817505820b541668b69177a00a49438bfd030a27944f095c706d61bd4306d12905791726ae4801082eb03040148175060e1cdc9438bbd0b92319494480090e6e043c1b2832903d64fec133862d251203ec4f289e109da1be42e680a7017a09e4a6a8c59002244c43ee85370c66177ca2e85a30b32)) (q (ReplayFast.packedGroup 6 0x56f470d40d1a1ea02bc3db84fb02a215647048029023e02e4921923506e2291419f93ad023a4dbc047809501f2034493c908904fa1d247e8508992ba4eea522d1ff21ea1edc05792430052047c0a8923506e255440a89235017213ec2ac8e090df211f49d6860b011e025407c8a450476422483b85cf065e3af2522ca45148e4c228ffc0af0f6e05448a351f7814e48ca87ac0af0f6e41a63bd8e0885972ed41658b60918b14dc1da85cf11893c260a892349d7b2d442e88c0c9c37137c29b84929b03516c2984cb186ba0614122823094b721dc52d4bfd883611421b0c6f506c24f62495c5a30791231627488c48f6f24ac05786f90f6e2ff405c8c59a526016c0a693c9238650b25fec0af0f6e05343144a3b9a020eb48fb47b7815e02e43db4a27846e0df23dbcc59015e053451d80af252629540a6923318b246849d6810d17fa289c5c986b50f6e302c5e58b77046e27ac42692e88f6f23c43db4b93a4661cc49dd874d0ef215ac136895da9ee0a223dbc73112be25745a392f30dbe2e6c2e784630f6d289e52a8731144e28a46408be117264bcc2ea82370dbe32c4231906897fb05348d0810d275a034c37a82e117fa03dc865957d2b7648fc35a88f114013166057802918b202e402d84ff13ca27840a6957e98b300a405780b9187627944f08731029a1be494993ad25e60f1462c8b69001218241da85d508c608e4a48909099ef02e49d949eb866e4a5a495c92b13d5337e11e92a2925702bc49580b900b613fc949814d0df232d694293ad285a319623d9404984b380c75e9330925702bc05c80af029a24ac51dc2c105a203dc9d9895f12ba013ca15492b815e05349198029252628ec19f8a55023e1be46328371275a0f146128cb5181624ac5ac83b521da08dc87a860922e21a3c34e8fd2996b0cfc36d8e0311ba21dc38386b5065e3c22612ca55190230949a98b9298cb02bc0a6923301a62ff48d082e123fe0f14296936f01ee4f1c25f804f0102432c89f844b136a280450f832f19ed2ff60a68a2714520b84982923f01ed28ee0a6811f147e28ec65a8c8d0172468491a83b5078a043491f95ab185e03dc19782e106e2431a4f5c0af005227844f28c65029a4a4c62c84df0172468491a93ad01f614a4086923f17fa2da407b928527924c2416084d7106a13fc2ea8c3a92330dc47c648798da61b1c2c048618e6223e447d92f290b7189c898484989d214dc1da84930e020ff21f6c6b50e0902be01480af290e0fb40c883e702aa48a442487310ef64844a76855d09821364229876d0c6a216c484890b0e621d343a785a12bad216e42d85cf10f210741e792ad10c121e655f83b5078a3e5a42dcac3159210741e78537076a10f466f885b0c4e177c9bf874a90930f9c0c8887910922acc55486db067e116431f875f11be238c42f8833240212d49888a891b02558a424c19110f205541f385cf08c64d7c42484630b9e13a448c82d113d6386c5468a8f079e46241da92aa9c37118c2e784e92666380c9888abf11ba12d41da942493d70f14aae4869847619f2424d233014e2124163928714f629f41e788689093118c2e784e9109212e455f823b009924662e784e91232212623185cf09d22b34562938f0a6e12e49d883cf07fa029c35a884892331b6c41a920f13d62a3243cd22915862b5c43c915b2352380c9138a93250e2a0243cd22907ce2abc22a841d09d20554427886726be2b2429b83b528ba10a424980a70c4e1ad49dd47e38d6a1c0a1f6c19107ce05543f18473263a21e41f682c71b02173c2318919076a4a1c53e487983224c740aa84730ab212fc574877b0fc60f9c70d833710f23e1403d844f042608ec7a8487990f2386e5448a8f0b9e118c9904d81858e35de9438a7687db055491980a703224c74574877b07ce1f8c70d83ed0b9e118c25c8acd0db61ede316823b25390fb60aa9233014e043c39b851f03224c74239922915d21dec6c083e70fc6386c37c8aab156614dc36d833f24d21ad43a892cd016a449403a8df30b9a18d43db875f24c60fb243cc1090a7e118c5558ab3090214dc43c841b1aed4c760aa84730ab212fc574877b07ce1f8c70d9229155e2b2456b8537076a1b6c19f948b152648cc053849510ce46a43af86352639522e91483e7155e1f8c564853709022ba43bd8ad7123a055423985590976360470d853f0212380c43c88db0836177c417945d014e356c89f956ea90f00a4057819107ce05549148a971542173c231948715361f8c23993211539521e1f38a9724522a8423185cf02aa10741e79487154a1cc43bd92110c5a1304a458860a90f0f9c54b83cf083a118c2e7863f0c5a2182980c0a705152316249886d0bbe4524462930095cf2b9c383545b8e7a0ca4a1cc6230849509642583fca6430ed448c47e382aa1f8a1f5c5c71c6d06461f581911d8f1cf4087851f0a823434979954290fb173c71b486f8f060d94a1243eb87ce0faa403c3af100d0fae0c883eb05a6043c06084ed197221f40c883eb021e21bc1698307018218b411d9439014e2c448f7882d07063b1c199925f2ada4c845f3543982aa047243ec19107d60b4c08780c109da21f465cd51502aa488a43ec10f10de03042768155245204746488cb9014e14dc43e533593be296a85ec3f110e521f643e8b109a6b1cdc19481eb0c65) (q (ReplayFast.packedGroup 6 0x451c2a480291d8e31d2237c27905a6451c2a480292a4a30121a7c5fd0f3909e62378279069d31460d09566936308ec11b8b9a869f0d3c23789b113c700a455c49b185a6030401489b12b5246744f18c50a33b0b4c8ce959eab53548460b559f8476430ea928c2a93630cdc86189b51362550eaa1942a869f0d3c13c846eaabb0dd41bc8f4aa517117c33f427981e61be46868737021e147c966805324664e64039825725161e746a4937884af043c39b928906ca4fec194827903d644c469a862504ad459e94b8885017e456c8c647b7816e459a1a7c46f0f6e0d3aaa5d15b0fe2221447191191c062b32957c251255d505e02e81250252040c03292cd2252062ca0b4abf830a197415a81e504ca502233fc5d1047a19fa1a7c4e51aba2afc1a782d12aba2214aa5555da35255bc05f955d1c06248c492959f14e1557648188ff2b3e297a1a7cabf1aba13941a7954ba232153c29a8ab6869f392c448883306fe0cbc725889110660e0c11a888522b6240c54a88ff2a965574a7d80b508f601941a78010aadf46a48ad918d152a0cfc9a5851902492afe6ae8abf05820b1c168956f22b6221488c8a8f14fa29a419b836b048656966c88f72aadf0b4416382c10e6255bc19b918d017e55fc8ab88fb11f2567e02e9593a76a50aaabfc6f506d628e47b982bd041e3642ab7c90311fe29cc52f9129252d55ae398836d10c12afe6ae84e5266255ac88c85531592114c22f8abf2adb0f6c97e556ba6622244419955d066e45b2aaec891106622148ad8903152623fcaa580b50022014c849956b14e5552e48188ff023a040c086911d002229ccaa1c05321270374849549988be14cc27280c1111247bc077928f110a21649d294990966009403392c30f7d1ede23787b7250a0b4c27294f0aa5f544472f54f1a73248cc053928f0fb647bc8ad8889297e560c88c850d1942447470c8bd2a9232eac8448c1ca85b28e411d952e8f6f4a1416980c109ca357452b942d1386271c614911925f6222401e91ef251e029c3db811d29222ecaa16cd5d285a560c88c8c14a85b50b416980c109ca2214444888b22b647bc458928f01de029c01e811d02064474a78823b09ca4a3c053811d0a5a0304081812300ca4d24077803d0e623574aa584652a862eac6e08ba8aa9726a44d39491174d550e51c952f8c6a19f2a78c9bd13722ebca48d13f2252424aa16c47b250a0b4c27293312a4a093e6ae8c2922322214444915b23de4a3c053811d0206092c12753318ef21cc43a68f711f021d3c13e862f1e4a05cc0fa8f4488df11bca9d4bfd86660cdc3ba8661285911bea4894f108de2abc998890912164e640878aab259a2a9c299911904761194316888729be33ec4288635155210bc03a83e317f94cc65448109066e357455585332232502c46388851566456c8c693a1017e29dc99882c1252e522a237c2d32a5e11bc88c888923de47de8fb928e88df54bc94293992466321c0538c6d1c3211bc5e4552f85a60304a979119110a2224445915b23de22c48c6928f181a26944d080a7023a040c086823b223a30140088ba508ca18b406e94451d7a1a02a97c2d31aba54946045491a9e25244a97953b805231baa97d119110a456c299952f2a7654bc39b890912164bcc55994531aed54ee54493a1281629dc9ac8ab2aa5f446444491ef110a456c06082d3250a4a3c8c680a7246653f64d289a12bbe3042127c0c1049d53c627284ed155952466ae8aab190227f44fd92852bbe321aa45c2d105a6298a6aec0bd0daa51346ae53b780f64edaa43c3b90f5951ce01087bea8bb00a4624545b89a213042fe95c490fb2edc43e8c48a8971b7c98154418df218247d185cf0baa2daaa18ca990fbe2d8aa16d42d08ce116c610542d980e117c6064caba85a119c22d8caaa85b320c22f8c76a84b4c1446ac2e101a603dc9e388d4986f30dc4e78011247e01d41f1953b2881507602e85fd28f20944a3953c3976a4e845fa53b981822fdc9888c4ca7670b7c94b44b988c612e2016c02d00214ec627493b8a71f13b4a8a9222a70300540b0537fa8ea4d2a9b6c33b0196491a9a9c6bd23021762990c877254e463298ed41d2b7145b6197837e82ff097c8b6817e8b97172c3d647b781821eda127c12301de019412752e984760e02956d39915914aae0539456948b0ed4522929d88aa4f0a94bc1850dea0dac15e528589ca0cfc36d80c12a2a1a24876c88521da040293cd27918e217545c252798ba2173c5b8526986ca4fea760c2d31d8143d69c08888902f1b7c065829f102e475c3f790f4a3ff1f7446188cd22b6475c87ad11d21db14342a74ecd89ca3b32255c4ab26d942263308a3896c311ec35448c588c623123dbc6df0676277a247c333070502be27282c7289500a6057929301a2123c3db80af09f605440149243246a2eec5fd86990ab6317c62d92bf2542451c46e8b670c1630e443b84e92561184604a8f528c17173ca18448f815e1edc27d81510ab2123c160936e891f00a406887b7015e490c0a8923521ea47fc70484fb0ab21e3c24786f9078a02e4950860b21da3f44a38811f06e24224395875b11ba21dc46d88510a6e137c22988350e0e1ad430883b516c230f2844cbff21122fd2876c11f06e22f0c6208c6918060d04844c3b50b9e43b27e8c3472b252d862e88b60948b) (ReplayFast.packedGroup 6 0x3d247b181ff03e23db48ba8f3486ef0ddc7b1449f9106200a127d525049d0f260198251009a0fa43bc8f711eb64cc46fc83d11f023e5c24f8fa307f239940eb83c8893f07641e4c1fb1e490db619b955284c3127c99291de830711844244033830648d41b681830792184446a818306da0f2402680330c220b041f486f90c1209843968885235222ac19b8e0317062d7c2e78ab896bf25845af48ab87d21be43048b5b0b9e4dbc7cc43c980660db40c1804d079222ac02683e90df218241b68183023e00a45a98109066e2e248ed83710b9e3e1a5c4c69917362d1c11d936c91570f245c4833704c21cb4442915b274222ac5a44b8996b6512c59d43c98792235692188d491eb049439643c984c20f22455c8911066558a1e4c2e126de3da2130c46708c22e12019c183246a060c1b680330c2209841e4461185820b1c4a4894711550f2623780f484c300cc026818306da1844130872d110a22448d4883306fe0f2499888f48793514c7018b3a84c34cc4026818306da0f22019c183246a060c237836d009a00cc5c188d504c21cb444291a91c06253c5af426187d211841304b8392ca2d7e05c942491eb0cbc5af48d5805223521e4c3e908c22e24130cb5309ea502c2998b808067060c069804d0df2151439887790dea4ad43b6865104c23e8c01982c10e02432c7d583c926de3e72391c3cf0e5a221442c93a487931de41f483f31f2e0eb42d392f5079100ce0698f7100663e74343874e81eb00a45c140339a920fec1f98e651f2e03d401984d684c30fa4130461186660cdc19d833f0c221c8c9258b4c8e4711bc1f48723173e48cc27a80a717324f045c44611a4962d7a092c8851112456c43b92a702490db602683e90df223d4304836d0baa060c7d1879d09f6156411b861091eb060c91a88f506da013408f8371196a17547c68f870d3a08dc7a648f5809a23d40c14a718052329247ac2d105c2440a46ac0b9260a284c46a4805a7be20c23f3c6db25891b6635a8b9284c31de4398826086db01342ea83e90df20db436c81828fc3119c3f3872c8dbb0ccc9fb46d985a217541f486f90c123dac7d182e1017246840868f79172609f43a48f1f04023e7a1b6c7310ef23e8c130c6f30c0e18c42cd874a837f00a455e418391ea060c0df8549005229920dfc6f9009a0fa447a846f0c120b442ea8f6b060a060c94382d107d21be4237860926be4cf20c1c18305a6030447a836d009a13a40df951514d6040c91141bf83222e220c1c2d3018201341f486f911ea11bc304836d09d2175492e804325ce3daca8180ef202612cc36e86d9060a1f844029149080239841f48a7104c23d8412d87ab0ffe08dc0df8061003e060a538c46f1866118c60d4a6b85a60304274853f0db6545419f810111861f6c97285110e16338485e87ea91eb0db402683e90df223d43ce86091f46173c2ea8ba117364a1453648f586da23d416882d322ae29c45358d5d1ece29a247ac36d009a23d45ca51039ee217547b5869d046e3d225cacb9514e229ac6ae945314d229747b3c53328164a1c52f4b9589d217544f589e30baa357491980a716b208dc8a54b59959a4f0455e49eb9aba27ac5698835152127ae4f586db106a1c2ca118a8e93d72b3454a91192a964c8444448f586da013406084e911ea27ac5ac8b9f021e4e3a5acd28529e127ae06089eb250a4c445ac49ebaa4a2d7a47ac0c109d2175492e804325ce540c077901309661f848a4840108a6093c47a928717d923d6274925d29e1093e1278c2e86db01341b6846f0ef60fa437c86091f460fa42e785d524f20644536436d86da23d44f58e1922ad27ae02683e90df218246ae8e19078a0c147b38f6b0b9e175493c83b5172923d639889eb05820b44169915711ea23dc52f942b066e0374abf49eb809a0db44f54ab986d63e1a4f5c9eb00522ae4535952516b12ae655c8279182d27ae6ae83e90df2182439883c513d656bca928a6d14d229949319102ab5f0fa437c860916b656bc2e78f90ab5f2d5c1da8b5293d70fa437c86090baa4cf4021901313d54cf62ea83e9078a3e4499e831715920ed455d533da67a2a2a4f5c7df008614cca8189ea86db1be41b695ab85a20b4c8ab88f511ee1bd4978436d8ef21cc47b8836d0609182e3bc8f7084f3010ca81404d84f24a84305827909f615642398453228e11bc34c8549005213d46368c7116e249e463a8c6b046e137c168804cab533e041bd82431eb54dfe272882b106246a48eb937ea3eb14cc8fa559f8fea0582305c60b246a09e2305c6f904f23164305555186e23e3465ac33f2aa1316627f805b252602e465a49eb89ca2d5ca488c271756117c51c85530c6a1f9e3f3888a92ab02e43148c588c1709e44f582790c163af437c811f12aa1e747c695bf1ee1255613c860b0496255275ec337067e30424aac279023e567ca9d8ebd12aa0dc41978f7292ab0b847a4823712a93af605c89a529fa5094a298ba48c17182c4f5c2c105a2255605c91a1275a03dc086895512ae48fa3f3c8b10cfd182e94980b923424eb4081959f2a7613949988ebd13d608ec1c187e7118e14cc30549eb99062de42998237118e27aa75ecb511d7a08dc3f3559f81720cdc19d89a5284a2e92237c78f08fa157213cc46f04f2451c2a4919d80522a9a237c27908de0b4c060810f271e)))) (q (q (ReplayFast.packedGroup 6 0x1d2c3ce8d47250e1bbc6ae84a5006621d454c8907120a2a94543853500ea50aa3a5c0330e961f3454f82d516d11f363a586f51c32357401987cd14c22a742e89119111622c454c8465110708e485447cd8582357401982d516ce254c4a88b4f223250ac894888522b656e419992668e9700cc37786f51c321cc46ae84a500661d2c5308a9d150e17442999119021204949618885066612cc42c87750c6a198454d845f24022a623a5c0c10dea1cc46ae84a500661be445580a7023a040c294852d0e961f044e989d1188a50ac29992fb286200f48498c348f83030429a84652b0618b48898885110e222c009915b10a222c4adc8123085e0ccc010841d08421dd403686350f9a537c33d87c10472173c023474b8dea386407d8d5d133a266c5fd8bf7285644a431695dd19f62fe21e4c03311061bcc37c8305079200cc44f80331aba48cc053874b119f129437788ab11872a94a298a7491574a3c8f7888901a24464622489f823e0dc47b28fd12aca2f0a441c3c9006635744418aa116d631a499c80c10db64b9c61e83e710e9220e6ae803308de12943778875154a2a6429a940b250e2a1a43ac0330dde357443a82d510ae2d9c5b7925f22320ccca82888490eb00cc37788752466497c0538333110521d606080330dde4ee429a9583111247bc077803d10ea4c444f889f316de50ac3ef9093188121d6019899d13362d3ca1587df21262fd203ac6db0a7e04241a2872b28924d2c2308a9708ae236c54d887500ea24ea42bc0c105aa2dbc9888b4e8c1707dc79b43c980660f2437986f9060a1da430580331093002462446f3912e29841668b3c8ddf00a462343c98dea1da401986ef0de603041e4935916d6357402182d525f6316a1e4c03326b20f223b4c0330e971524237945c8de727944f092f118c11bbe483890525e22a8225cc4571f390f264f489ed2a8630f21c5c3b51425093e0c295d483af1bcc2e691270e95013616382d314fd00ce01992a1009906fe36d949281a3560c014404d8716013406882c705a6357491980a7250e29f425c8a7881a30e2c0eb80d10066013491980a707921bbc2e7824f037e08ec8a5424f89d2093c36d93028ddf4ab455d84b9a78200a21e4d233014e13a4455928f049e1eec01488cf1952483c36f8e0d17b50e2e0eb80d107160f221f2c32f25d10e2e1698e4b058e0b04019804d07d21be408f95a90f3a15240148243250656944878a79071650ac894805100e6453c1f2803a8793075c0688033009a1be41e4879d0a9200a425c84e9157a2a2c76a8aba8973152445580292a4a306a1e4c11f1ee20b7caa843259062475c39641d78066090c0eb41df88ce154a0ebc0d103ae557416095a506ca0c94aae82c12b4a1dac37c804d07d200cc94182d3058e077c3b488fb285601cc0c3822d229e15c40b941dfaaba0b041b595a483af0344019804d09d2075c01481df2466386476380a713c62f54651928f0dbe227c90741df8052077c1e480a709720cec36f802909d21bbc55d8a8b2946483a377c0290e62126492c81090d6a305c308c77b0e9912e601483768793047408183770dbe44743f58877241e2aeca928c1886ef29e4a928ba683af013427483770676205c12a9269009a13a41bb833b102e09548ff86b50dde1b7c981828d1aba00cc25c8883014e0a24acc81d7079112e6549941115910f2637c8033009a0fa4a66873109d20ddc8ff86b50ea21d3419d828d1aba1524281811f023a040c296810d0c4a18441e443779aba1d5402684e906ee48cc70c94f1014e12e21bbc033009a077c1bb8769807a01443b4942b11f6540c4b6476991f2540c4b443778ed2029c6ae84e906ee220c25cca8114fa12e453c43779aba0dda3b4c6f9006601341f494cd03be35742a485030e62047c08e81030a5a04341e2837707921844732874d0e9e3e5c2d0912507f218047d146118a8a1da43b5861101be538ca154611a88a01cc269885701390f262748e5d1f060fd41fc88f486ef0cdc5d58baf174e14cc2e7823b0c5a377a0efc2df1ec60dac6c840d1806603441608cf708de00cc12880d1058e0b4cab582c12aba0c944f18d5d009a077c91980a7250e23520efc03304a256946ae811f06e2077c0288377079250ac4819569122d0f2648a956911fd0dde49189252855077e1bb86db03bd0c967ad837b1f01077e128818503ca077c34d8169013a01940398325120650aa1bbcd5d04a22a5449189250212552ca158127031601940f2809d065e1a6c7c040d181a248d401980d100b2094408f82f7275a3dc47a4877906ee3d941b880d305d6061426081e523f2077a068c46f009a13a429f83c90c22034453889af13c65164060951514d6230c3ed85130a3253cc670934b07e24f92068c0d10c220f240268849250a514c9198d5d014e235653e93c114f12126274824fa9e248cc6ae80a716b1034630883c908de093c42488d501824c440688c1691ab411454848ab818229ac081938e909330bca928ad2849f1844127928528a629cc6ae940b0a6629f2127c6110792047c1b88033009a32d47b982511e9a3d947c6824f10923e1434a81ff1f11093e7c6846f09d227ac7c3869b049d18460198e0d0c21220e24c928f0a1a55da308c03304a21842424c2511e9a0fa41f983fb1f0639740eb93db1e3207f47c4461185be) (ReplayFast.packedGroup 6 0x1d40198497189a100c5db834701724eb407b923516c60b045fb85d50a731cac3f3449789d201d401984610a6a15344448877092e1b7c9d892a116de52d491a8b4e892f13a429a84610a9a222443b8075252600cc24b93c1014e03dc16082e128e21c2c2ea93ad1679125e5dd840385c202e407b425780661bbc16584e900ea00cc05c93ad08061b7c12b804f08661184a73888910ee4ec44a88953285510ce4e989d12855095e94980b907d203dc9e482c12386212412b87c12365100e05c93ad08661f3494980b901ee013c01e93c709d20fa406990cb092e212412b85cf0806274ca154403a9ce22244258403189650aa24bc73109d219943bc889f0eda18d44eb845b079e125c1ff8c4b25e5125e22d884710962164444929d0dfd10ce9d6929305820b845dd8bb7167a4684478810d0db110062e892b0859701d491a80330df201d420084df0596125c36d8538859700cc21988490df201d44aa8c351876273c95080b923420434a128bb517260b2c36f86b51aad10ce37c803300ea100426f8433092e1b6c91a84010a73316461a8c3b13962fd48d08537296a14b4086845308ae30da219c033086601d224bcc59188110ce94991c309821344219805b18c910ce39889cf13964bca200d29318b230e21e4c7e30e99060e62b931117f1034602e82df04860dac55f8a3880eb0f240c180750cca00cc37c80d1120e24145528a990db600a429a84650a921394a5a94e70f3a2a1c443888923d648cc2ef88770d6a126c05384970e062a742e385cf25de152c54b40d1806603441f38191186a313401985cf08022fdc332928710fa296c5db44018db600cc4e889d309da030429f8835068a1cac166934b1aba50ac5db88dd188a002c2e4848129ae310a068c6650df21e746a48d4b26f200cc37793b908ca1be4332879d09da03040ca8d5d01a210cc200805d1cca039473e86b50e021d343a98fa30e6a07b203ac18307921da401986ef109235742528539120e24145528a99153a50ac29a848100ea2a1c39b92332676029ca3c93c1152d14e66ae803310920944068805d28f24abc2fe847b22a2189441281e281a300cc37784ed0182357429c80d12466029c4559287059a4a049e08bb681a31bbc27680c1277214d40688461110e214420093c1135e44f229cc03318820cc4a29932e8803317c9888bfa866331049888bf484af119c2328c3483070f240c187310066095c2a4877b242200a43a684c113a6274436986c72399095e6ae80330dde0cc4160840104ae2a644e989d1188a0304166942b22322edc442915b11a9095e200833100661bbc6ae84a50e624cec23294e7110a221c444888b22b6177c43b88b10a72241c482942b0a96171c2b78a750dbe1c0c35a87510c4e19ec31a8d5d0a8a578412b92328adf017484945398582151416688cd0a7223142b748d5801a1bd49cb9416918b0174121831b212637045dc456f818250ac0078d0d133a25d408495b902460ccc0328243030a570c114453982de05a41418285014e14e2200c331058200cc3778d5d094a1cc499d856f1532274c4e882cd285610045db456f85823574019853508ca539c44388510bbe2314166893b119a173c2b788d5122a50aa462ca97153a231406c89af876a3dba49dc46529ce22248f7884b10ee221c2ef82c1006638dc466856f11aa50ac48a88c501b203948fe491588022ed246ac6650df2273ca4194008adf199437c89cb0ade5002466cd5d13ba276c5dd942b0803037494b433180663574398933b032a1004198805d0b8e52b446689d313a2564a466c0330dde357425281950866241c482942b0a970174a5693b488671194a73888710a222148ad853507d2357401980c11156444c053811d020614b43168123086610bc0328021074e10742109349189e27543df433180661bbc6ae84a5119a2a644e989d1188a50ac88c88851112456c43b854b0e1638dc19986d706622eda466c1950802017401986ef1aba1294398846529ce2214444888b22b621dc45887050e161ad436b86df0ea2189c33d86350eea0ccc2a58907120a29d4849942a8a974b944558103234910062a585cf08011f0646691d7297a1bfea0f8c448a9700cc3778d5d094a1cc461a89cf139227344e58c39152e14d4232942b0182034400f91131156221405387bf22b648cc0838bf527861bd43e0440180661bbc6ae84a508022a646228c350a66119c2a59303115622242598877109647cc38244019aba1cc4019846529ce22244458877109622c4382870b0d6a1b5c25986df0ea2189c33d86350eea0dac5da92951775060e6ae8769094a1cc41e480330a7e1bbc42482510ef2227c46a874f13ae0b04a0e8c1f079e116cadb8885110e22242ef884b08021bfc47a8481030621c40608a9891eb1cc44ee89db25e5100642588770e621de43a686b50e9e10049e88703007a312c36b92f129d21db246ac0330ed21bbc6ae84a50e620f243bc92eb0e9a1d3c72f86b528f2307c44f89d708b656dc44488770e0e1b5c3b686871f39227e3bc873125691d2e087851e87930f2433280330e9615241f38029186a227c3bd9440913f313461a8b6324162a623a5cd5d00661be4252874b060a1bcc3e680a70dde22ac43aca6114ea47d454e47cda4660474abe810d0da61b1c0bb826d05051d2e33280330df2)) (q (ReplayFast.packedGroup 6 0x159420983ed021e147c1b293fb065209a4a1e45658a6a2f34316823b08ca36dc9f042cb8a6a2f8c316823b08ca0b2c84c86810d322f22256ce1902fe043c28f8bd314f22f5c88c82d30476222443b91ef12760d949fd832904d207ac2568bc5082650241f644ad88ce3ed4248908e87e302f454f43c9a50e0f221f5cab7250a32821e4c11b09ca00942a4815302fe0f2c29a854f111221dc44388510e6e043c07d86f9012602440458a9f26760fac15283f10826171c1f694790f3a0f249bc8dc504762fc21f6c5c70df245c4182915707da0a2a152c53505490fc65e8928514ed0fae5f39285108d0f2e5ed928514f100960a6802483071cc4aec8a38804b060c012815307d6139429a854f110e214439880fb0a92024c08d8091022e0f2c1f888490ef2227c47a874f095a275a1f8c53508ca18b4217841b0a6237ec7198db703e245d46cb43eb82a62a642a4815303061cc44e989d125e621240128bf70126046c041811701160f2c622933b22320fac44286ef2252456c00895b9066627a40c6940c830705340c143319c3642fc38090f88307054c01284e50a92159429a854f110a46a440b888710a214fc049811b0106045c04583f10e4a14ac39a873302e616d42d8848106624d240c18457083a33ec89d88290c5a0ecc0848849082626742f78a6a866313942b285350a9e22148d485b1110e214419883c508c20ed421690cd03f241622dac4e50a92159429a854f110e214437c856f268e494436a879d066212fc2518461195a0ecc89d818287e313942a485650a6a153c44291a9102e222443b83f10dde03ec37c83cb267616c44f180110b6a0cc42098807280a12ec2fb879d26e117de2e394790bee1ad4946874c8bef1c0c38286db10ae2a922dac4e50a6a153c443885108c256d41da81830856106ca544565a7722a621f8c9f11186560c442915b07e23f44a8243f198064e845e143cb8ade1b54a338750804b053401242a588c20ed42158e1f24c1009608787370a3e054c07d8d0d0a920f2c05380bd054a38649798849004a2a4454c88752782119454b8e7d0d6a44c41ecc05d021e0d9412193fb1a6a09c413a85f703cd0096272853f018222ac4e4889712e625bc5dd8bb7090244649e08465110a22244458e131cfa47bc45883bd07761ad435b86fd0e0203a489888710c4e009433d80470b6a1ef41ec86390ac90a9605e80a70e6e4a1c15243cb8a92054c08787370a3e03ec6868093010602440458a9f26760fc497988490de60f2a1f5cbb7188a1b7c16691192606222461a887707d6104a379ce19021e147c1b293fb0652099c13481eb00221bcc54c8a9d10ea18b467d818727fa2a6a379c6f30a6a11943169583110e22244288877085e10b420d841d2952313c5dc849122411bce5db8c450dbe0b342999303258630d44e68b628797152439b80fb1a1a043c28f92f31092386454f933b06ca4fec194826700220f2c54c8a9d08ca18b49e08f0f152e34d42cc959c8797152442484e51156272416086f317762edc1e584650c5a09dca8e910a87e31cdc99d9287054a230c52d89f10a920fc416080e5119e0fdc232884887e314fc2409119110a51c427280c110e2222443b92fb0e16171c1f8841313d5233e4f880e50de60fdca0e846113d50a9652d9119110e177c4f884e50df2152446793c128de0b0437989eb0d6a50741524a9f8ade1b54a339130952302e405e8a9c950f08dc95149e981221cec4f4801094e3231c1c14a6b8bc6160252dcbbb28a6317a4f8cc4d28a62eda4f5cbb528a631024f4c18d0451278e244918693c30304169952093b738fc442450789ca4a14283882483072a6c060818286632a5c060833093ab37ec0fa8d969337439482981f32105205e4f8934d133516c662f934d17f5141e3a886b511e10f2637c87550db61e741e4417f82fe0b1c27280cb06760fbe464956282ff13948ff82c70676205c35780cb11920e0c36f853f02fe153c88c85530a1a141c88e87eb10ee2054439870b05460fbc2c385b103464d4a0bfc2c706760e0c36f80cb110a22248ad881310ee4e8488e812905461c2c0828027046e16cc0bf49cda812104a4e4d4530dbe1394166928f260647bc44491190aa6317c61c845308be55b462749afa372077a4aad1191c55254627291190aa6077c53e845308be2f249428bdd2ada2f9a49dc0c1162124565408be30182510c588490587ca14cc46347d58faa20f2478c5330925235619b83e4919b13c420748c59352269c979487d89ca173c0ef846711124aac91b484794fa514c56648358daa4612412ca8f269a2b323f1d15b2a0a56e45d947c189a200ea0c7c18f04611da62ec83bf0dff20e444e42d585aa4b0a377c0b526091b662e393f284571bd40c2823128f608aa34cc5c72b3917262c0914124110d5637a83550ee50f861f088a48adf1b5405e944d0ea5152e1ed93b6892f178c20944738ba2220a219c45b21ea549a201c24324990b2e2e78dde84af01d4019853f0596357412b84e90806311c62284fb0d3211bc2ac8481189a312422984730db6310c1e7863f27aa4d9a12bc2cb0066095c8a380291869100e01482cb8a92095e01986ef04ae0b2c03a80330806013c2198075080600cc274853508c215344438851009e4a4c05c8497076a370c89e449793ba276ca15440389d2) (q (ReplayFast.packedGroup 6 0x48c0c183ef19be297a0c1ca9316b60b4c0b3c2370705048e0bf93470e6204940c184e50a6a153c4488833111247bc442915b07d206540b383ef0245059e2728a93137626dc61380c105a64a3c67092e50252041ca39412186620094152814d02fe054c063934701921cc409281830dea139429a854f111622c41f483330eea18d4090827908ca19fc52f894d12962d5c169949902ce2d5213cc73106661dd431a84e50a6a153c44491ef10ee221c2ef8851110a21645498c2707da0b4c9478457083a48041b684b309221c1a090c025054a0cc40a6817f02a6031c9a380c90e6204940c184e50a6a153c442915b04f211940908123920623fc068412186660b7c06082d30242048c03286f50eea19740b995ce84f326e44de80d08307139429a854f112220cc44491ef10ee221c2ef885107d21cc45d58a7312ce25ac5d782d3251e11940b38ba9083a52641b6863509221c1c38286d70cde123c3ba416788e255b2090c1210126020c7754125877a269c4d48c19182a446444588b11472034431a866116a64a2c60940c982fe1cc43bc874f25d64832063c17f0e6213941dd818302120cdc1e482790a6a153c44288871112456c40f88510bbe212c8c695b9017e12d425b80c9018e04940b393b3075629b41ec8a68824b13940bf83bb04f214d42a7888522b6463405f83372b72042455783cb2916498c09243cb82fe4ecc1dd4279866e042427283cb07d649e420f812503be2aec13c8b84883f0b4c1688a6487d70f2c27282df2b12459c88c81df19390f2e5538c71047627821e4c183066e05fc1dd86f50e6203ec27286f90a921de444f856f0eda140c31a83c90a6a153c442915b10b24634adc80bf096a538c9d2891125e50f2652b8731121a243c979418382fe0eec37a84e503060f2c1f585350a9e2244419841f07920b0416f838304762a4c3ef8b5a8793118427285350a9e222442588870bbe2144442915b0e621524ac484210b9e11cc1da83c906d911ce54782d306d628e4330847f2175108623085351526309c97283b50a2e0db220fca89181a0fbe169956287d713945458c1901820b4c1f743cb8e621d543bc889f29fa15bc3a6876d0d6a18d41e5853508c21c8c89e8c1c87971cc4462418382fe0eec37a873109ca0ccc3ba876f0c6a1de40c183cb0a6a153c442888b10b222c41f58461253a0fb433f866116a90fb636e8c2087d70ccc3ba863516a230345fe867e879730145a987e11831060e0bf83bb0dea1cc4199876f0ef21dd431a84e505be56240c185350a9e221442c83cb253a524489e93c10d6a1d44309951b26010f2e31a8a89133e268c6048c0d05a652643308c0683071cc437c8549151630144d389a918320b4c0c186610cbe119c2e7875108fe173486043bb8e6213941dd8109066e0f2c29a854f110a221c444915b103e21442ef884b231a56e425a84b70192031c4308a7702ce2a0453e83d9a6060b04ac443cb8e622f144bf898114f24bccadc89af17ad0eee39884e514e62e945d3896912da0b4cac1846125e622245d7884b0b9e4c0c43e84b3252a2eaa1d5c2d10baa04920b3c4610a6a13941da913d06da1adc28a83ab083e10840b383ba8793145c25743bd82fe2e9a198c14d06610eee29984e511e212541ff83fd0d72004c2e5433187920a9401284e50a7e0f2c1ec85350a9e2214444889122b646a48f7883306620fa423983eb09020eec392934b077a0424adc81271052019425643bb804a0a941e483cb09ca0f6429a854f110a456c8d4833108e60fac1f48891106622248f786ef07760ef4adc83ec895b106c20e934915890fb6492892301160fb21deca95138a270406082d312764b9497d81290706041c01082370f7d0eee27285350a9e221c2ef8851110a46a494286db28164d2c3af94fb0e4e1ca4ab788fd1202145431a80650192031cae68a8d08ae0db41de83bb00ce190c3d644738dde0cdc19f8e4b138e270c61480c105a64bec01e83eda12600421b6ce1b274610a2198c4e5004a0a940a983c907960f6429a854f110e214444291a922b60cc4392836d07d64d2c2398461076a024c04883c5085a43340ff908e86db009415283c907960f6429a8337067e392c75e8c2905a61f7c23083b506da024c1e282df217d0cc627283d90a6a153c4438851110a46a48ad833107d60fb42398461076a44f435a87510c4e10b2239cab32b7230421f6c4e50a6a153c442915b23520fac44385df10a24a14a05934b1512145423083b50852189c28343eb904a4a14adc8c28866313941ec85350a9e221c2ef86f90a920cdc19f8e4b1d7a30a423083b5227a1f7c35a836d0e9a1d4416f879d12561a54347833087b30fac2999119110a456c1ec83ed183656e455e43eda50a502c54543d9866e0cfc60d43cb8dde02f49a392510daa562425f84c31a3e128c14483ad02de0aa40418dd887930a94012814d196a13940bf83cb0a6a153c44291a90fc629cc7018a84854b053415242cb89a2113a152c3f1021e1cdc28f815301f6343401284e502fe0f2470c92f3054a029c48a8951110e222444585df23de22c449d8a7d14f24f04a37846514ee1ad48988e1914f20f642398a5c854b1cdc087851f02a603ec68683c925e63864012817f07e21394049809101164cec25685350a9e221c444888b10a221dc45882cb054a) (ReplayFast.packedGroup 6 0x10ba050cbe904d603042738991131a4a3c07780ab004205f45eb87cb19f601b203ec3d1177e2a7c3668bef00fa2a040a880b91bd200cc57c407d931e264c4d988c515f2042c08e80a1080e2fc41b1807d175d231654f86cd17de1ad41e88bbf131e264c46249b3953e1b345f786b507a22efc4c78993027e2be4462c9b317e21cc43bd88c50ed9235e06082d311ad2a7e2a48a9f0a5e042c3a68af90f162fbc0148bd6953f18445f88a9f175e055403ed35f17c62ae454084e107a22efc4c78993023a464405a8bef1c060b4c47091a90fde4e4457c807d226602fc9114ab982a2468254fc61117e2263c4c9810f23d63c243c58a8117de2ae454f8af89573043c09f811d06c6205a54fc3d1177e0b4c27680c119712a6e30e8424903f0534950431580ee0c521e8c15307a22fbc3c682f51b290f461e8837300122f5a1e8c1530f32451c5f78bcd0f26207c5eb83d117c609341da8b490c1217547c840cd8a022a6c027923f232603348dd4a9ba61203fa268c4d10821105e27e8416856b05bc0b582b49533044c39e836706512a5609c9132951f2a3c77a4a918db61d7a547ce5107f23bca546d05907f23a3a545c02500512a1e1b7807f0eea14ac297845109a604da53ccdab13e5039e073854e94db1e4c9024a6b8d9a0be49f649d7829e275a534c33b066e2ec2532c537214104c6085813081f302e407c4a5d819e21d252dc0b927b929562a28cca947b16549c049f182d605b411647658a8a1d94ac549eb89f6056c17549e98122021409749e193c251dc738902a93c33f3c7f781f31f79275e179959b243527462c0860322821b0c13493ca8dff004c2c383f909220f0437f85da880f1cc40858547027e48443bd84bb0982130c3b68407226527360aa8558939311942a849c586ae56c24e1c357102d208e3958109068a208a402c805070127063c580f0937722c443449b989f21e2c09f918e936f0dbc95d49af89f615624d3c0cf01720bec8dd497f88822212469c2e311a5231e27293371c050eae41583ab118e46a4254936292e71e24078496f89f225ae3c591d092cf0b148ca49518db60b4c8cb494da1ce3fc40fb90548b6b16d421088849297504c3ba4505899212ec282443389c60f3c219492b8d9e166438d4923ab4a3644aae8f62922b0d2c0b947738dd21dca45dc5931175244621383f5077d22ee24887a511761afa234c669086e11a23d7c6af013e1eba156c4c3055a135a189c9011ee60c241898f36921b3dec0fa8f4092030c241868f3889af170c0c9803709ad23fe1008f5491fb55e40b048f58d5e0972478c58b02c120a61488828919f06640b04555a1e63e2c2aa90f6918b576430848c3858a517a45ac14928a122b623c84f70aad0d6e1ad92a4915721442154875827644ca430c6e5147902b604f80ac90af066c0d6901690933aec1fc90d4908f11649104839aa82012a291c4710a451b560a491468d6f1adc36a4829904e4594ab0856304b920961ab83a088570ed4215481f82aa53b240bc11b01411f8e2c285b307f619cc2ec47e18b12058c1df88390ff91f462cb959e8f030d9c08987298e7a15146c0472782261cf489791e08e3b18840b94707821e318a382c54719f91c0e85a829121551bf637991ab1c051bce2728552888321648d4844086a70d4c92d40d18dd61b9c2c0915f01a1195e32b873116191b76280871c806300c40e280608dab3c4c78a81b91e3d1ae608581328d6f1adc0d781ab1ed51ade7a981b31e9118463988610894f1b94151443d915a22d442c91d70aa2154c28484a70879110e1b982568883110c22084b326c9141e03c85068d33134c097467b910a46a470188890db6031419e89de8cbf055c8c7465d827e445a2fbc73d0ed917b68d0923524a5173619f81268b97034c37682ef219516d6084872b257a154a2d8c50125ed049e8d4915b024d15962b28345066e315a2b2cbf9067e308a29fd2b32b71147e65a8b088a0f052494844b589b623c2257c4e514a9036626e80d880ab13fc02a44ad859a4b72255c4552315123e3748781247911ce9ca8772884304248d4915b0e56351220fc33f0c7e0eea1f7c36524ad0fb605d927e87d71ba41de43d98cc20ef21b6d36106d90f2e19f917e824f049c094851909610f2627184db18ed0ef61b293d88777456c8d4875d0ebe146469d43ab867e20ac41888c92352475ca3a84b086ef174c6ef436d910a1542198c18903c90c5e8f880e8854b17ec3e8426b8fb647bc8ad888904d509e68eb87ef04d752fc28692e48203139c06083470dca0a54344850d0201060e2c980170f5904962fc841282474f3c470412180864532068c5ed0e3503261ae818f04d5031e34480c109ca1b6ca8290ec804b054c2728025054a0cc40a680c7268e032408483370242034409185350a9e231c442915b2b720f945438a6c82470cdc091841f062e299498e8b8081a30cdc084934702fe1cc427281250a6a153c463888522b656e41f28a81123a247c0684125866e05fc0918125223225445078a1101a1049619b888522b656e453c890d121e0342091cc9d263a2aea090c0c702fe1cc427287790e9a1ad409095ab024614d42a788851112456c43b84ab2319048e9ac8376824311eca2d91c28193054c01282a50662053406393470e62139406481250a6a153c44888330242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c19d80cb1755277e4ef882c97574ddc99a4ac1859a031436f833d25be2b020ebc73103ad2ea6a61822c974f0f3c22e863f29a64d52548c6db05a648c45484ba182aa095a5cfc0c50dbe38dc98d8e3497330dbc6b64b958776468a3cdc4fb0f36197a5c9c727269d2e2603c887497070cf49b082c524dd2dbe21092d696d30ba4ab84b5ba48a1d725a9c81102c522fe1ab86b8856f0b7415b48bb8292450a45bc0db0dda4da2450c51310e52266a1d86048e431bac2f087209127094c41ec1530745209612488248ee7466c11747398b361ce206fc00d001e037ca7147398dd21dcc39c876e89570ed4255480d8d064e6a24cc10909311f8ea9486cb2a2249d23f0c15f291d1f5601083f9008e526c2ee460b8c2650d2003c60b000e189c5ac47a381ca004c02246bd8f7a0112003c6bd0036001c0f981f91eea3d2c7b185ab22c6359c0ca81d50382396c7bc8f2b0b66008c04a8f7707f61f8c44d88a1104e1f140c082911eba09d477d80e50026012235ec01b000e07cc0fc860b0c4e2d647ba8f4b03a2458a35dc5b30bb23fcc8ae401b800e07cc0fc860b0c4e2d647a5801b032a074c0ea81c11cb63de479585b307f2005c2c787e102c618b4a9e401b8c4e182c5ac800703f207cc7a591710f6a3de47bf86bb1df61e8c7b1826f1eba027c00d84910b1e1af43d294d910791e8e7bf87010d7a1bfe00d88ba8d7707e40f98f4b0f6a3dfc8b88f7904f609d47b18f5d0d761af61fc86bc8d771abc0fc81f31e961aec35ec08d1cb51aee380858f002e06f435e83bf0c5a1aec8c085dc8d7b20f444c86ba800f182c7888b5b07d21f5479d80071e6a3cdc0ff8f3103a21af413d8ef6800f182c7888b5b07d21f5479d858f0dfe1ed47a1917102ee3cfc2b387010d7a3bdc13a8f330d5e1aec45b88bf104e45943d180071e4e20341df8003002e23d472b828d2b1920363ea8f3b1e6e07fc7988427012a3cf235ed1711e7e006c35e46ff8faa3cec5ad83e90c163c440ca8f3703fe3cc40e981c11cae3c9c00b802316d2182c7888f3703fe3cc40ea8f3f03823c9c2d987d51e76074c72b81950dfe3d0a3d2c01b0f491f563058f110b56203472b8d670fa920365a98f350c163c448b1819516b60fa44068f43050209dc77b8f371e66004c07281ff013e3cc40e08f270046224a5a9c60b1e22458c0e887d4901b182c7889163101a3c9c0e087d4901b16343058f1122c606545ad83e900462d4c77b801301ca01243e388811e6e07fc79881d51e7e1c044064829813e20a25a9c58d0c163c448b1819516b60fa413a8f371e6607fc1488f3103aa3cfc38085b316a64c3a5adc60b1e222d6c3258f3a96c7209c45b4b5b8faa182c7888b5b03aa3cfc0e08f270b662d8c72b802303a23cd40ca801707f21bfc7a18b69850209dc77b8f3301ca027c449c04910521ef237fc3f90b0a1c0437f85db1dee227413a88932ae63cca5adc60b1e222d6c8b88f3e96b72d8c72b860b1e22458c79d80170b1e1f541fc8b6904f63cd40de8b5a96d32d8c72b860b1e22458c79d83f9002e1af477b4b67804616cc0d481808d7b458c79d858f0f6a3d0c24887a5107a226435f86bd0e021abc79a826f1e652d8e04687d59e6207fc79b43c38786006c24887d496bf06742d980272a7d2d6e04280951dae3cf4010953712212d667888f2103f23c5a5abc5410a8a1e72486c90d0c17080430546938d2607b25aac5b32ac12d4e7f985da969f02f468f4b499f4e4ef47cf47d58faa02c2596c28102391ebe3d78b2d1e8207c47bd4b2d83fe07cc79b47af9e623d540fc8f4a8a2b124400d87ae80b3016428a4b1182aa46424efc6df13bd2be650c8b2d06e62be412b4b0d82b6095a50cca1b14320f4a584c07100212be6012815519490eee19f83ba95a73b2c1fc90fc935f05444d74acd91b61fa439584b123192b1619f83bb24dd2afe25480ee957b02dc93f4ab9829a00ca28ac5010a2925fe4bf941e8a2b0c0c07f450989ca116c284953310b2217c44288df0a9a142c9a5450989ca1b6c28a850928910c9619283829503151c9c3950a9367014c0084447a6ca111a061c021018603a2239d49508e5105e2ff841693271e4c2ae498f829644d2462c50105f603f2388c78d23591ab69ce93ae899b043c3568d1880fb0f4403e84c113662be42668be902aa4842266c07d07a21ba44628bee87a32fc403e86d707a22efc4c7899313662be419f8ab9157a2fbc2508be30a664464a058885175e46a4ac38a810e6e043c26684c7029a4dc438880cc957b231455ccbe907a22efc0aa844323222fba54fc07710e901f603e8af91367263c4c983d293230ed484747cb8272269a38dc6cd0ea61d3449594190e35028636687310eee1d3203ec7cb13222f8c03e8bf10e62487203ec07d17d226445f1929315020f445df928501422fba4c8c7cb00fa2fa44628bef0a6603c43668baf0e9a1cc4a058bf08f9701f45f483d10f962fc43bb8bef131b009412b48c5804a0f4412b47cb80fa2fa41e88bbf0eaa0cfc3ce80a115020fb45f191190a662214a0585cd07762ebc03286350a021b3405c82fb22620a2c38f951d22e207540e3822c81430f445df833f00fa2fa434484a10d9a2f8c88c8533110a221ca0591b50b9a21445d78517020a041c898862701420b041678b49101e2f345f48bd708c2) (ReplayFast.packedGroup 6 0x1f2c4dc891a86fb0b0c11e837c896303ac1b4893d028623cc2588941001a003c2a08ccf27560cd41b983070af215cc4d7906908a6251433183710c7e1552258c7951c110da6075836911ca0eb425895291272446444291a911d2250449b8c55128924de19c895e91d3003c00687892582251495f8cef275512c607588e5075a12c447486e91b5602fc8c6915b110a446449b85512a52470c4f14937875a14d46808a1089630cdc07585b52816117c6838533096123a608483370a920eb4a948a21130523960a1836911e6042419b83ad0c8e54a42da8917124a330c92b80cb06d623ea1b4d32d028603ac1d695290f96249448b872b0672136c2998647283e518444288fb23522f744af84fd123e242c3c4836921de0ed4487464781d6117c683891e89630eb4a948a2c87a311ec678414392b60ce4395814301d61be41d683a5001e0034a9483d111ca24e42708647127a446444288892352212c8f7875d0eb64afc4af84b10c86190437093ab1282276449985fb007a010c49382a585da091415246478e56003c006896f27560b14197919487a30eb4a94895b067203ac4dc8da307a2238c44892bf12be191c3dd898b140213f45ee47bb875a54a44d54647875a54a44dc8da301d6191c22d85528c8f26e450f43d18f760eb4a94895b141a24dc1e889fd223222148d492bf239225f21e8c0eb014247241e845fb879e116c32343d186721cac1d695291372368c22d8553110a46a43ad86e10eba190432184b112be4afc444884b079e1be41d283d111d21e242fd86478c8e03bc1ff8589059e4d022fdc3ad008625242fd813b289e3e8a49bc95b141a0eb4a9480eb1372368c29d8937140212041e78a1d143f47244c54a1d818a4f9c95f4a0d8f7620cc1d695291372368c19c84fd17ba28344c582c522d928361d6952906721cac07580a113b20f4447091d72232154c4f1c45f14590f4695f895f07a1276627e83ad075e1e2468385f90aa61054442803d23521d6c25886d701de0b048d7495b828602841d683af128a256ca9484e1137228fc88c8889112247bc41989d9148e1e244f185f909fa10545ee803d1332031416280ee93c70eb409d8b131f2d27661f283331ad9050e07580a1066e472c8ad87f1110a238c2508b110286257c51f91191461257e395863f0eb9050e05083372396456c44284a11622050c6d1895f135744642a98d071459257e51a86cd05c61e249f6895f134f0b3ca9241438212260c9bb8143130d260e51f8a31295626624adc3ad2a5228c249bc3ad2a5228a2489c1092955050e88c898a81d703ac51281430142288a0a1c0eb144a050c50648b78a821cbe08789e28287269c489814313b20b4c5d79525135503ae0758541134e244c3978937018222dc511931112b522de075854112b603ac3c584f90e5e24dc9bb91d113051cbe075872f1372288a397c9a71226050c4ec80eb116e260c16280c50e5e13b409f810b244522de90380ea8e5f03ac0a189d923521cbc49b811313561cac19c8e03257e1d6c51189830dae13e45eb41138e6e044a397c0eb0a8210844ad40eb828627645d789ab134e244c50f8b7f144a2f8c50e8533118e288ca0589370e560ce488c888523524afc4c184b1111247bc17180eb059e22da075c10b134e244c27380eb014e1cba5f1c14313b22dfc5128baf13560ce439589a712260eb4a948a2312a30cbc4a84baf82862764079c0f31a192dfe67f80a11446287c49b89a702862a06012807492b734344d548b7916e256a506ccff126d269e5068a1f02a2269a536c10f06e1269e5408983134e24dc5bf8a2526ee29b2540ca0d2486287a4d3cb7f141a287c27d8541028a033ca7189a713061bb454049a796fe283450f814509f6033c2a0828d134e542a5bfca0d20d2287a506c14313b228345118b7f144a33fc55c893696ff283451183ad1a0228742999273126e0094a058a6da46a26aa510c0f3199d283628083ad1a02287429984db141a507c442915b1442289453689370a8e4aec3828ccf06661c94a30898294db14041d68d01143a2834a0f888522b6288451291a9028627649138421067e260c4d582ef199e0d746ee8b7f01363852510c14313b212241d7854519fe295439889e3126e260c081911c8227151c08989e287ab150468641438286244c510898316b2288c16683d51a1a0e1c0a98d2a9443501c1ea414387aa487c5128b591446050c0ae8937143e514c4c189d78692275a453c2f102ed0f561ea8d2914490f56510898313560f5450f87930cbe130c5d79377126d0f56510898313562d645118a6d144a514c45389370a660f5450e4a6d9442260c4d5835b254a1cc43be89370666487408494ab14392886510891313562d6451191b7126e030498891e3144928865108a1f13564a4c8f18a1d144a14cc8db940b126d288616e815714d928366838a2108ca28325acc2f5044d24364868b5897bb1bb45ebc54701b6538a180c3010d2d19262298cf913f1191e27192e28ac3191c2b08648979b0cdc61947a58b0e0fe43d244f389e60eb4a94484388aa0f3c2408537076a210c428913a8fc718fc7d444f389e61f8a5dfc27d2a1205da26bc1470a8e01dc18a952b296e091c5df85290986135426b85710b8257025dfc14700ee0c541239350977306ac80b4bb389862ebe1ab865c9757)) (q (ReplayFast.packedGroup 6 0x12bc0699483095a1cc42778635071628040198cff12650e2e1d685cf21f20e2c3ac94e5076a222443b8a390cfe261a3acc00f001a54c4a0f8a391112260443b867f8dbe0b1c8d944ef81a613bca7a847f095e520c07583ad001e00343ac85cf21f2441c3b5876721e20cdc19a838b0ee224d4a988981283e2f5c445850311624c5433f89588ee353949d3929c87170e2c5144759a9ea28044fe89f50cfb507c4dd888a89df53d423f9483221235542e789fd13ea507c44588b110d244242bc856d0cce18cc88644ada9ea11fc07583ad0af215cc331879d221e43fc31f8b12893b33fc50544598292034c00d948300ea355422c8cff127a2ae452b891a88b315e42b98a3501d628fc331879d0c7e444221fc0d301d628dc5218a2f08be507c4428891235220cc49b8a4919fe23544a14149803601d40a484ad087e116406984ef01d5116621f80d3290603ac2bc856d0c6608ec22c8a19141618b42e79153012a427a22cc23b1c0618fc46f88b1093a27d422c867c893b1174927443f81a603ac29d83ad1406290c52383cf09d2380c36d88dd11be238443b885f142a107422a843f00ca481c43a807d017e1f7442286b50902127451644ad8a92006c06984ad1282290c0148a14895b052403a80d301d612b4277ca07149224dc46f885f2312285a256c14901d62e84499894508ba4ccc49a4149803605542b687310ef6463c260946c803748a403a80d301d6006c5038a0109ca00cc4998cff1416380c47091d70f0a27d2019c0250065006e0a484ef01d6138c3c2888510b236d403291a922b614d403a80d3003612b44cb8335257e292467f939f128512b6256894301b621d2256d40b26b2292200dc4e30f0a22148d48e0310b236d40328889110e107422d801b10ea297426180bf01b614d467f88ab1462266425689248037138c3c288852352380c42c929d0c6a2244419888710a2107422d8535060e0eb42bc8759006625143bc8f9702e6006c2174759829a2a2c4a288f305a61cc43bc8771066645b2277c0eb029201d406984ee8a73415484281f321cd13be22d8a170de61bf44428af922b633fc9259359126a0ccc9cf8980848b02f425141499426034c0758a37005224f454f8a3709d214ec26180bf01b6262c36f88431b7e28a203ac07501a609144f284ef029224bc5d089ee8293254c4f780eb029214e43c189ed1ae64e1c2e889cf12ea13a41e7845d2762232c8a4929f07fa010c4838d71189514e60a4895313de0eb42b9856d001a382445a94ed120e273c3038061189617540218ec289df034c4f7824513ca27cc27785410a72033c27d92072a1514e607580d313de09144f289f309de01d44a985790ae615b4006890724f627b46b986030cc6174431f89cf00c2010c76944ef8db624bc586955f120d091606989ef01d609143ca84ef0eb214e23cac45713a51d6629a89d28a7327bc4f986db0e5613941838579289215341998885235201dc3ac86350c7e27b412595c0848b034c3ca89ee828313c46df407581a627bc03a8907048a24bc0a092a0848b053412b407581a603ac1d6807513da51e44e7824513ca274c4f784550a7249ec497453988fa0eb4060931113e61e0c9ab8c4b21fd09164f689ef01c2274c1228a81125d091629a89ef09da0eb4a3c89cf08b627bc183857919fe27cc0b986db048901d606989ef0f7601d44ba8539125e528c71b453981a627bc03a8975059a031436f8307001e15f413687bb0cca13b4075853b0fd2520c4e783cf0a724fa470b8dcf061237fa29cc33306de14e44f947e999fe1fa203ac0d313de472449780e100ea24bc012815513c91fa607580d30cca35cc4f2845f13de27cc395863f26aa23848eb94e713a51eee33280d313de03ac1d683af0b8e173c4e78d7300ba279420a84f113ba274c299841d1b3e27cc3caccff09df2634497434389de36fa122c72b2892549c1998343110a25d48d48245030a4b3c3ac455589b644f21d0cf7312023d7a0a1ca2d07a227f2069cb5901a6050c05089f281a7034c58881430e560e844f2890709ce155449791c912ea1b941a189e501d6274c29a94b913da0f444fc87ba8c8f22143c2455581a6050c1d08907162215544f243a1801e003432383a11ad24eac17482268743191c1d0879509ce03ac1a186e50e5635a449a87cb88ae1eee29a94488f2b191c5888d691279191e1d0810901822da49918b11131615561a2810909ce4b948ad87f1110a238c075895f0f750e863aa80d30af215cc12383a10cc61e5c6b488f30aaa23ec17493f08743034c1d088fb0aaa35a447945558686034c588891b0212032c1d686472a52330c48b43a1848e034c07582e906a2155431f891f0f2e054c1d0455581a646dc479834506a21e3487b412382464afa02fc05f0bfe3542069cb11028603ac18080d289630eb4a94893881a70eb44f2952913ba14cc06989cf19ea274c4f6841d1b3e31544f940d393ca0eb4a9489dd0a6612c48ad91a90aaa034c49745558a022f740678975257e29e2258c9e508b6551c4ee40d3a742502c4ba80d314f10da620e81090a764e443f487ed0e1a217c516918913f9050e0a1836909f212c42aa896b11f51556767836889630da42aa84b102863b3c14684f90a82037c374937712490da61b48143123615542588a2118aa369a2aac3690286) (q (ReplayFast.packedGroup 6 0x343200dc0eb01a601340968a43028228dc22f801b00ea250c1ad8a490c7e0bcc49084e70aa622148d48441257e019409a8996828303ac069804d025a290c00d807512860d6c524863f0af215cc3318793131e052c27b8a0729da28bc1d68f95076a285a03ac0d3009a04b400d80eb00ea28dc0ab834302ba1e4ca2889211a5229243958369142d01d6069804d021201d4524872b068a46d429a8a16825b013406980eb003605040968921049228dc1138d291491089e273939122b622143c28a16825b057451b822705ca04b44cb42e582ba28dc08483ad0682032c6618d01145d050602680d30282250a124d2130035089e22d8cf5140d01361248227009a006c3c88029242a284a124c227009a006c01287911f020c1c2bc81731e8a07c41248f5a844f0bcc026801b05ca089c48f80c126221df4523422781d60c4422f804d05ca006c379888522b64e8421082270efa2662113c2dd044d0c4618882e5009a0bcc48d80c100364c443be8a3e85cb0c44179804d0036034c075838b07ae0b9448d80c1262228fca0191e30d6a56044c542e5804a0b947d181952b410f5e48f80c12622291ca0191e30d6a01f49d093e30e110e2e18882f3009a006c075838b0ba20b940148a1285cb0424012845f0de622148ad842127420b9419992e511f6478c49242e5a54a0e744b282e513310e2e48f80c1262234a4523431180361e4c694801b009a055c069945129063e8c17980eb0af215cc3318fa90622291c2e78a0a86231b6c31f955f123d0bce00d82f30d2d013600d80eb009a0c441c5879b127a01d44a284230f220f5a211c45712690f5e1d68d0112721e6c49e853309be053c39586db2b6651221c5c01b1a520c4447984ed009a006c07589450e561b6c91483a9126a24f419987ca8623050402642fda0a240dc0fd8fc885ef412c81881fb1f85050600d8791027a2712026c01b009a055c0a082eb976644d20a0c94101a6006c02681570f265144a41824d02ae1e4ca2889330b9e0574479800d124e018463d413188be13941d6800f001a340449c941f111221dc20093ab025b0b9c34b40ed85fa1a5a026c0eb009a24f44a084e500ea2514395863f26aa23848eb8785126901d6694801a809b33fc183800f0afa006c8db826d027a042c06985730ada00340268603032601d498f8705247209ec07683890e8a0e4c35c80812b86225481e89610c5a2562076d01b0ea501d6113801a809b006c17891b701a6151c026950b027a01d4096942080eb04f445f404d803604f4a464033a6f603b200dc07502620134019801b01a603ac2bc857305d605046b9893d23b204ec3318a3f0f3a1f8a03ac131009a00cc00d80d300ea05060148d73142501d6098804d0036034c03a8d73131501d60698075003600cc026813105d605046b9893c8283050441591a91c0635cc67f8a3e85d735cc51a4141866a0f92098c1310066139403a804d0036034c075898d05d60504379878508be28520a0c3e9110a46a4701831102820bda188c8852352380c1d2800f001a0e2c18893ab19fe2662188c2d30a6612044488833111247bc43b88851026139429d86df066a38dc0628e35118621c48d8838329c20a7c0dd83d70622108c3df42f7927233fc51842eb80b6053452d8d8c826300cc2728075009a006c075898d087e04c409d8941128a24d422f873129ca222c458942c826303ac03a801b006610fc4c684e5009a04c422f8553111622c417591d9126a1cc4a1642eba70e2512098c9410262291a0a4c4ff05d63632026c033003601d4075804d029233d421f935909ca0bdc57c8785110a456c8e591c9128910fe37e88c708ae14cc9a38a1085ef243c49284570df905260268033003605241f3891b14260bdc51f91d9005224f217bc6db2abe472449e404d8066006c03a80eb05ee33d4026430f8a8e033c95d836f2a1501361f3898b1236013429d8a13083a031419a86df005224f467f8705147e1c94701924911b6237440a9347053e28a4187870c85ef00cc00d807501d6003c00684e502920bdc47d843f0aa61bf4442899922b6472c67f93aa887f115c4c0438b91e633fc49242f7858e1b7c27283ad001e0ebc006847b05ee20b4418887723ae1c2c88c87850b8e2334a9842f7866a0b1c8b6414999ea006a019c0d300ea00cc51b80eb003605244908141145e4464442915b2396250c8d482f714921cac8d391c9132d0bde0698075006628dc075801b029224840a08a2f223222148ad91cb05ed05260a08a2f09fe052467a8a42829328dc22f941f110a46a449b8a491a22265c0a482f799fe250a0a4c335122500ce069801b08ee35ca00dc07501a603ac00d814900660bdc1c58a37140e138c6b8892103be22148ad91a9239624dc4a18cff14910e2e0198d7100ea006c0a4803308b203ac06982f709ca117c2a980eb01a60bdc442888922b646a443b8e030716242c492843f017e12dc8d982c1058e0b4447d929711ed10fe8c68cff11e50e2e16991cb10fa127449942f79406290c51a84e908b635c448f86fd0aa6291c442915b239633fc4a040338292006ca7a847f00ea10fc25780d3290603ac29d83ad0066280c51a8a2d142a0f3c240941f0a664f041da913d110a222487c86fb0e02212c2ea8871217e0ffc4b080e305ee247a019c149003653d423f8075087e) (ReplayFast.packedGroup 6 0x2a405580ed08ae14d42a8889110661ba42a28d29275e495c4ce863506660dac0a0896d09fa4a6c06f805f129d03b601f804107de02a2055c0a901d6019c00d89bd22f227b422b85350aa2224441986e90a8a0d941de888d0c6a1c8c50184fd0156386406f40ab89fa0eb424483af0ae6003452a805b00be01f420a896103260cec38b82c3203221ec75340a981d6019c00d85790ae6198c05489bd148e02ac4f680ed0602247a076c0ab13da115c29a853b09ce0304964888522b646a45b4807d068e445437281290a2614643b088708157115c29a833f0aa20eac44285cd26c2019403e8a21123e06e44b08243049d02a631680eb08ae14d42a8888710a210742174067803603ac2bc8573125a250403391790cc6251431f878d00d1019e007800d00ce4eac00d892d126a03ac05480ab07d62512055c457015502a62bc8573003624b41f7866280cf2504075893508ae006c4968067125e02a431a843d10d102a622b8361128a18fc33e84b080d3391c68640678af215cc4a080eb08ae006c49682e9069245e433189450c7e1e341cd80a90739010601f80eb07a227e40208935126610742718785110e21441e889330a6a10ac258406193a60c04487404181d6006c01f83d113f2050c096853b02ae056c09a804100c2273c4e989f312ea0f3c27180cb068e1b943c2888522b621c4289930c80c300fc1e889f9003603ac29d83a500c2286c4778a0b133214d41e784e301960cec2a688851112456c409885923de2364986806900ce144c08288710dc603b44928121058a230c077801302fa1ea43fe87ab2a9a097c14d40ed9416138c50d85350a9a221c42883ad1a022c4c89d4061807e0f444fc806113ea25f429a836c80c303ac1e889f9075a1cb444288870b9a4d844288439130214d4a94842b130d010609a83d10cca049c27380c100c201041138553110a03b42e642279436282c3c283cf110a456c42c88d901db019465840418182010450d8a0b12ca14d402182cf2225010606084e7074a190c320833f0d12154c464827904d62214443888911c217341e588511096561c0348067087610e428681050dc206e44ac895711ce03b42fd80410f5a0edc1fe41b9859e059a030c0c109ce03842b6800d139e274c1e785350f0a2214444915b10b2212c12588d900ca32c44a9806102ee010c94f9113037206cc7354127824e45f44834127826a0f442b6800d1442242c492872d067e2214093824b06ba019412788f700c205dc11b8325211a421c34d829c82b70f444d489a5133a14d42718785110a22248d4884b23de092c96089c70c86190414a896d02b62884481415b867e138c4758665074a0304ac386e10bf600f4021894f030a0bb46984157891e1e5c1e88157165e26920abc53b079e138c0ab89a9138e1e14442915b10b236d40328301120603040ad833306a24b944b685130dca21c20adc2530af25702096c3d1028204d412488b3025a27d450589cf0a6a056c2a8412d8e4604b411389d284930f44124414387a227e400d80eb0c6a05040a18249926a1c8c499414387a2050c4fa863513f2006c096822702ae274a113c72d02b70eec442414387a227e4075814302af1e5c5974143894218d41e8866502ae056c42c88850f0a507c271814282b718d41e88665253a050c32c8b951415055e4e789dd253a4e9ca0f414193522694271929d10b2191a09ac6e90efe17da096c9a92332286a076d3410b12161421440d38c7e111a055c6e5125e2504258833d0c7e276ca0f40a98136443a026c73d0a8a1cba01fc01b137e00fc88f8943009a281c6c680ed00e9013602680eb007e285c00d89bf01520d94925801b137e03ac50b803f009a02a41b2873d146e138c1e783e90a6a192420e88ed0a760eb41d28a4308fe53943b88885110e222431a863d0c72216442883610eea54cc31589970dae01a403380cb10e6120c24294871c3902a651b84e3149202a4521863f0ee102a6125814d1492138c1e783e9083a14ec3c28885111222448ad8859106654cc94e80650c6a02a44cb80cb0dca228488a40a9949215cc2b68cb112c6181c0bb86b705820b9c4f7833f02cd013601f8a17003626fc07583ad0ae615b40ad804d1d46281c4a1845520d22924054899713d6258c30380ab08fa3a0c8fd8a2e8157292407585790ae6290c331863f0ba63e82054c04d140e0d1c9c98a4308fa26ba026ccf51ae500fe50b80eb003626fc1ea8a3708ae2484273803f140e01340a9813b0f0a27bc4a188851a1a15145248101067e107c4cb8a4306ba11ec70a404d9242006c4df804d00eb03ec686404d81d6139c3c2888923de006c4df83151286091c1a58399058247da01fc03f145e4e6401f8a2f079e0fa450b83d5146e115c29a892109ce23b41d2815302761e144f78943110a2224060915b10b246a48f788d9253a01a40338635009a0ee41db8075132e0d8452486410c860cfcac386e10eae46d408287ac80eb285c29a84e70676230c88e80a70a320984a3084c1077a2922026c92109ce1e14443885108ae14d489d403f879e285c1ea8a3708ae14d449084e7083a23b429d83a509020ed4026813b1c261e142198943015602a44428887111200fc071915b10b221442ef884b10e6236494e8429096a0ff435585af00ce183c2c687ac809b285c1da83ad1a6e)))) (q (q (ReplayFast.packedGroup 6 0x122107c48b091216649ff420b871e36a209bc3fb1b2d006600c82611a4100666c580191ade082c6c783750a52149c19484c9041a04dc67984c50a4a083c2288da1098e4754245848d051e09b40c282ad15ba2c3c58c81b30c7e366c6d4869d16290ab62b28d21086e026c6cb428f9b1e0dd416084c70992361c15c8309051e2e8a12dc3e907f20f146c942118042011a00cc487055a096c00c8211053b01246c540199b160064024c1fb1b0500660cc80190092364c00e8cf311fa3684109825a80931fe444087f70f8a066424382e51b2e0af46cd840d22aa33241f480150046012414e42e5890e50a46cd9241078a16cc6d283e90e02176a15ec4870c4a36742d986730bb2175c1f48701278a369200cc019090e0ab212dc48704b60ab62cb85911b2618946ce425b84b61ff43fa8019919e006414ecd050537046c690425b9b1e0a4c0cc848704b645943f9829b261e06046cd855f119e007400a8d93081a332214dc199090e000401188cf11e233242cb8d9b081a364a12dcd8b1b1e0a4c26382c1099205e415e81990a52149c245848d065209b46c387d70612158c12d4261872e36a2016c489091a00b212fc20103ea3672127cd0b01ca3342124ccc501ca340a113c4bb09790526213814883bf16dcaab81bf893e19120dcc7fb008905f6aab88010f9e01b20adc0251635055e9e08b7a829304841fa883b10c611a20a3c79d0e261d420a2c3f91d91050e1fc83c082830cfc1d5413986ce1c9a09ac0190fa104c619b85b4825b05a4aa741298f1213ca093c5930a2904862c789108227014c29140f38a6a1552064c9f1019103b627092d881d7045c95040df82762342069c0cb10c1033e27181de817f139c94740bd80a2100a055c33f1fa101d605e912c8093039402440698c4a53249f540679fc206a47d8404daa320134335866f1f3d01367aa86671ea5010603b8230807f448c26a91e080670dbc330807f08e62a1c3b1894a8037019c0268041003600cc01f88b3131a2792026c37300ea006a020c01b009a0104019803f0886019c034803f00122852034c0410036343407585790ae6198c6a1863f2036286c3168d4080cf0f5400d40618982485a020c01b009a010400d873700c222dc51a40618af215cc331804102a6006c01f80eb00c218fc1ea8a3e80c301a437c8b571a1901060198025007d006e0308153007e006c03389c70db6018402080330df203ac2bc8573015625b43c98791136a26f433184e508be18fc2a9888510b246a42208351048e4dac06980650a1626941188149030a240c16a894e8157271ca2987931369019e030877d00810186019803f0036095c0aa8257004a26d2020c01b00c20104019803f174226d2030c0410066263401f404182a6010400d8061136a03ac03389a508f612e44d44067807e006c03089b5006603ac0338903075a3e5c4d483b51a0226b2033c9a90182116c1e784e50a760eb43c28723110a222431a887723de351c033887312da1b6c1aa89c680c3484c020c03f003601840a9804080c3006c4de803f01d601844da84e502a626a43c288852352091c694839f138e0ccc0df406189ee197a020c9bd0df22694a419488806701043828731007e02ac00d80cf1206037c4ce82d3008201844da87050e4a04fc27680eb075a0ebc4e380ed098602fc06d855b12da356c4de833d234e029c31f87e711ba2a442e391ef00662692076c01b019e00fc4e38041021601844da813f01d61974097833300ca03b43c789bd108e26a2076c0410216006c03080cf136a04fc09780870ab9037e020801b00c2033c4da813f05d5033e0898040815701040558ea302720102055c04100c2006c4da90690ae600fc37c80cf0a8e13eca71857d0dee042c0678145270502a642e88dd174d01860208d6900820184089801b133a240c01f84e50152153c67f89c70cf647244b640a98a6a26a2033ce351c6e2e7c1fc8d3280c3006c0208113007e03ac06792bb152a0ccc0328067134a14240304067808213fc09c803f0df24e1c1874041808203ac01f801b125a019c49e842301521e4403a40a9927a139468c8627126a107429a94650f09019e03380eb128215e400d892d0ae601344a286630c7e01a2033c0eb008200fc00d892d00ce01344a0893d08be0eb46808939283e22148d488590df225143ce8ba70262053c4998629124d019e00d892d01d601044a0803f0df2019c02689450f3a18fca038d0d11e6003c00693ab059a0e1c6f640678af2006c4968573009a198a020c01b07aa24b201fc03f1622010202fc4f908fa2732020c04100be279401f80410f1a006c07889b480bf010400d80f313690106020805f25f2006c030cb99138d017e075803f0082017c00d83ad00ce02a4030863f137a0f444d2813b2a521e24a4289ac80c3115c29a841d2a4601843af833d12da2f7427e8723134902a6075801b08ae14d420e83ad133a051c054952300c21d7c1999529135a25fc03286b88153051c2a384890ae618d431f89bd06ae094c3cb8077296e209411884d505fe0ab2033d2f90081018622b8535095212cc2a693a72401017e00d92f91351010601f80eb0082019c02f8a1508be02a450d80ab13a60184442936116d22602030c55309ce0182055c63f075a2e54a948a108153006c1f789a880bf00fc020801b01d6) (ReplayFast.packedGroup 6 0x3b7411182ff03c3068c0f040998716094c18881ab2a1e0bcc1b986651cd20e840d5825306221e44a1980992a1e0e2c1798e6903760d24318836d05fe170c15186a700d2088c20992a509ae0d1c7df42a38c4e50cc129879108a611f423d84750d0e024c1d1839f05820ccc151438b84a60c443c881ab28660264a8783490c620bcc1b683730cca07c41c58e6f03760e8417f83a501263c5a1d2c5c304a61e44353822300d24a9426b8fe708260d1e5be8347167d0e860dd841902c50e2e129950f06e61994045808f01020e7c3538edf04460bfca8081e086db0fa41e3836d03e23fa41f983f91fd6023c737436d9f820fcc1fc82f7011e39a2179c31104a606ac1a486312a1e0db40fd81ef05e60fa41e3904907e60fe417b808f1d150bce3c89433035602641b681ef03f6094c188950f069219941c5847b0d4e0e8417985c304460e7c045806908250e860d7858b0392226c41395491dca0204745801507390e2e0d5825306221e44a1980992a1e0db40d781ef03f6162c1a486310cca0f1c824801d07161a9c1d082f3073a0724745889b0102209caa48ee487432cfc11192a509ae411c5be8347868e2b7a1c5c0931e6d0db60d5825306221e44a1980992a1e162c1a486310c4e19941b6838b06f600541d0845308fa11ec23a868701260f1c1d1839f05820ccc1d283f9073a0a8a1d2d07903ea40ba151cb7716e6298c5b88b3f083a14d4062842f109e204c15184a70dae485c5be43a184a60c443c881ab07160dec00a950f06da162c1a486310cca1a9c1d0839d05e6088c1d443a187d20fec1fc83c7211d0e7601185b3293d0e2e3c8831104a6543c1b683490c621994045808f01020e7c353822305e63cc42c581f51dce0dbc35d83e907e60f1c83c436d84a606740da82f306da0dee74b81f51d110db6045808f073e088c35340998f2206ac178809883c31064aa4409984a60e8c1cd81e103ce088c04c432b8e6e0caa0e7c0170fa906c63cf823e83571e44129836d02a60d0c1d14199836206ac0e7819920ea065c80e419983322ee20d8cfe51fba06dc0cf8e7b039e3eda0d5c1b11d5a06ac75041b183624fba1bac2f703e23f521b7d04b03de41ea1b6c25306221e441ab436986d20db40fa81fb1e610db678981f11e210da678b8f3703de3d2a1abca4f06ae0f348424357a8c607c47ee4355875e0ec4224801a869327841a4835503e207fc7e343559fb207e47dc434993c251dc1009034868707648b8432d875e0ec400d847527150c968ba8324865319542f186a686231e44459815306220c9638e874e86270bd49ba43118f22094c68e430f803a165c47e430986123f7c81f81ef20d50c26184902903f63eea184c1f503e23f32180c7330d8a1d3217fcfad1f5e07c47d942f385e6403c0f7901085e707ec0fa900c8033106400c42eb8cb6006c32741758a7605d2174c6cd288d0346280872122be034436e42e7800e3db2172c0071e810b5e38e8530857b043c194406180c2463a0c0c3a1062606041858f32857309a435942ad8e621ddc3a7429d8e7a0cb214dca6915f60cd4583429784b6455c147c2cf05862a0a130c8792689097e28082fb25c10976275884b23de4df41ff425b84b629848ab8a6e84b7096c59e82cd16d9096e16291571695083e36086b28417167c0ea860483db13f420841dd8046058c1fd801319b9076e72284a509b61384568418186263d720b0c5a52989049e17c85f4809318640f6402d8346552200cc5b70fad000614d8d8b03ba360c12d8d050032353c24386251b260004137827d1b0e049c6d2400184c2362c0ee8d831b120dec24386251b2600646a794f70002341426484bb1b4a01242488593153a00b407e40019a0a00646a781dd02d21224243848d098e132425d825f1b12000413b8da5009206046c984910b26076ca7b802d01fa54d456587011b36071c0b08ba8805b065400c8d4f02d200b4ac781c519e6366c6b787012a922d8c35f41db9b16077412d8d828303362c0ee8d83090e189412d40499b120394664808b1a4100066828d87051e00040ca825f1b12362c00c8d4f02d203946648d21005a07140ed8cf31ade366c14895490ffa45ac105829680030a3c0ca8d051b0e027c12f8d8906e601246b7829105ae206440d882722ca1f4c12e80ad0ac600040c04049851e361c682825f0032353c2948487098e132425d81c5038e332407e820f1b36004c024917b015a364c3ec9535023a04f42c488411562294c54583be851f097c00c8d4f0f6a0a1a12fc2f103ba360c6c580191a9e53dc12dc1ff1b39082e184820b1b1d03fe26484bb01fa046c07f420f890e131425d9177082907760488d208393162c0ce85b30bb105862dc820e8033006414e81378976025404885588093121c12d40198032362414e8137039235bc0ee8d9b055a33240248595002a0a3c5a98160826f36a414782ad1992005412f80490b2a0a7400c8d8902c21fcc3fb88270f8a0ae46b782bd1b3608346798021012a04dc02342bd8a4e131c38b869d23aa1e7215cc02302c6366c38b869d0c120fa402342ad811a0a72147c29d055a366c0da828e855b36a412f829d0032362429384c70e2e1a743ce91d51ade066c147c08d1991097e14e801904be3622024cda5009209863a48da884bf0e44690404984be362a00ccd8b0032)) (q (ReplayFast.packedGroup 6 0x4e6c22387c682cb3fc42c58ebb210a06b400a884904221ef43e38357104e2204016955b204e086487441218b321a4421d409f813e0234231409f9d760d542318ced21c204840ca81a9037a1ed48b19027217243ac86a820304de09ec1d38017041a41548568f0d1de20594031809f0f4a0084a1f412199da05a475d90e70242024404a8413075a45dc27887b125dd048604a808521ba3bc4010812088c714e4220cd1906490486325844121aa005ca9b812088671bbc00843bf98a2127c1df4355a1ce3fc42198ff11d76439c0fb905506aa066c2314355a1ce3fc40fb90551d760d541f481f720aa08248748015040e3bc401080470f7a209caab84638406409a1aac355012a43721aac20921d205b487384530cd211041aa846321aa0f1498c86a101222de405e92ee88c7110487490e70cd2109c5b8825118e11176333955888b34d1c8bb444d8b4a359a223c8812ab643a2220c3fb07ea438498c90d4887f3bc40418f80887b022c7c0443b8c6618641ab443981263e02219c1fd210910362068a528857085c1ab442990924382211ce8518f2118c64b4419801232ea206d19d1561101e13b82ba81eb03d45ce4345880e0d145e68c68880f2c5459c833916090d1619f834517fd100e0148cba880302447c043ffa2621d4438e834887fb001c7bd43eb83423eda1f0c39307223e021ebc4c9098e2e4a1eac6df058e1c2a1e8c70120f901fe23a807e879f1b7c1638ae686fb1004426837c879b1e3c3bd8b38878303144ef43bf8b6e191217bc3551be5049e367812680ff01fc17b42e98f120ba2147c2d1051d0a5e1b982968293005c0a441438b12050a030c77b00c10ae639f82b8841f1b9c1074121802e04821ded3af0c9a194432b801b22bd0ee617c871a819b053406643b78e6e1c1a0c8c0e1032106960d288288757162c5af43a98e8213321d2c3451599077e1b98ab8831f0bac0c783a4831710dc0ef411184ce044209cc3af076204e206ec0dd03160aea1d2c2eb0ee50e8e3c48a6a87431bb4171871e873f112c00d438b8bc21a9a1c0c16b02da08a21b7c01b29850db619f8b6e80971774a4d804a86c70ce41f2435f8c7e2f7a1add0b506f243221a9c6c71be90d362d18412868f49c47ad43039df63dd42488f7e85e7198400d91c48297151495b85cb199e0dac39c814a81ef0b8407b42d583c6569c0f240cf8486033a15bc46508c2320a0aec52b0e99052e17786ed0db904f636d82d48273114400d40cf83ca56140f140c7a10a0e547a540a9827a305406780a91652284450789c3263d02a6054814f26ba02a60a98ab70152326c09c8ca1027a30541a280c7193e1e340808f8d06a22f4a09ec15d1422283c09e8b29069a205c98f413d856e327c09c8ca10152326c09e945313ae2f4a09ec1390152326c09e8ca1156e04040a542b782ba0bd4388813d827a054c622413d86062ca41af813d02bb0dbc622413d97a604f409c8ca10152326c080814f156d04f609e8b28827304e4594839f1a52311209cc139182a0d6c067cc45065e033a09cc36702ba479409e84d5027252ba0aec3811889052e15b8bd28153052c594838b188a02a404c8c9c8153052c594838b188a1e4c0ae8ab701820e84650853d0fc2057c3cc88ad192a463c64f8c6d0c7e11741e784d90db602a44398511068d052e1b1814b06da0bca0a5c15d156e0b4c1668c4517a61e4c0a5835286db0e8465086db074505761d08ca102ba31141b68bd306062ca4954878b193e0b1c3c78c9d0dca0e8e28386d5192a31b4a6880a887431dec1d08e09156d0e865088a0f07421e1c6a691e3243e2ca464f8bd3182a560435a861087433114181840716510e061818b291422283c1e940cf86062ca40678b991941033e0678c1506df0c0c97c8b28819f1cac1818b2902760e8463680cf0702326c1b78c9500f22e2452e80db156e259c5e9436f8e560c0c594845b0e5a22148d491a706dd0e061818b2904760bce93d8c9c819f0e846368303165204ec0678c9b06062ca42838c950e560ce41c08b5b105618fc8d48c9d1c0622ec64f40cf8e560ce41818b2909c60e045ad88310c6a475c0678553193a116c17943a186062ca409d872b1422283c8ee8ab712ce0dbe9c38bd286070dcc1c58c9b073e328419f836f193a0e841818c15084204c4415846708be0e046368c95131a08f464f92ff17010e861978c1506070c0c9438bd286df0c0c5e9838b1936284450788d306de327a181c38b19360e7c6508a11141e0404a298ab7193e140497b838b19360e7c6509361110a20aca298c9f02022adc19f8c9d2536033c5c08c6d0606446c366880e873f0e2c64d836f0142327a1c5cb11193e0dd61b98ba086df0dcc4c6436da4862adc1b68b11193d0db61b6920716510db692e80c117024c447068c1486c726e464f42f385e632520cec19d1cfd0d1e28793888623194c1f042ff88c21cb217bc3630cb6533a073c4e701cd0bce03c8475089a2294296869884a73d0c79181ef1eb1056617b815903ea0dba0acc3751fd5026604c815904a61e4490c422180b613fc9858a3b2af506ae11081e48133094c3c881ab01324bac0bb82f10746024c04582530d4e0bc46b194a685470bc4a7b409981320bcc0a982531e25026617981ab04a60c443c8950f06e619941c580990116023c040839f0d4e) (q (ReplayFast.packedGroup 6 0x1906006942a8c7b0034a594639801a577a315c00d102d18a600693088c370034966460d801a44a2303c00d111d181600692ee8c0700348f345fb801a1ab22fbc00d25a917d600692f68bc7003498345db801a457a2ebc00d24591606006913e849b003445c415f801a1602008c00d002100ae909815f0a821e4c89a84bb26f209344c9809500562efc27c45d5810e44ca2e5c1f1286d0cb684f832d20e516de2db900303ea418a2dbc20103f23f1221dc5b71fda10ec83e45b78b6e07ec100909e8b6f400c0ff8fd68af307c4734456d843602722a6c1c102ed14e629e82da89ff357c6b08530853b043c0b6816f0539135e042809509ad124e113855889131cdc3a543b1827e52921d7c0cb0676136c2db439f818a0b342a6432d8e02428a00dc349072e2432007c2dd04d900361d883af0036541c19685790ada18cc00d854307621224007800d09261ebc0498083073d124e68495c2872708047ee42ed872614e481d81f9214909961d984950926029c35a811d0c4a4b4a115c14d09fe547a093c2ed06d606148b486f505be049c121822b04ca471a1bfc141067e0dfa284c0a7062e030c454818383061252283c07901bd11f628380770036135c06a847d0a1115562aa81968b8354143ed893a8b6f232494d45b5a38208648f444318c4e10c21b3c07125dd00fe09f8367007d16be0ff81f3209a414c380903e872714e40f881ff20cd09064a68241201207e47e5424183ea08048334229848208a2063c393072a031c21cc43903f623fa21ccf1303fe3c82063c439018d08ae179822a8b23167c8ac457d8afa2b521b7c07b06dd0cc62f483308867480ca8642b5856a10cc306405580aa467a2c7c67320f9015e02b87b08b1b0a2c051828486c31b7c444942f06c1161629a8ecc817714d429980a880ab02ec02a4573985a2c0c0148c1680ab015489f45119eee19e47bc43eb8a2215cc72a81bb1e3d065e0cb858510ae0faa0cbc5851cf6065c74345859d42215c7ee40f581ea2b8a05fd577017d15f60048aba8ae714440d781ad1cc1159629992c28ac7139c06087e5297d0c5e27380c1062e52fa12fccef0d9a097c373950d24ee563c46245558e2e2252287c16f2531048e091807c89f30c941ab44d189a211942aa44d19576117c55a43e18bf22d821ebc36707ad031e1f080c6807f00fc2878a9886c3222443b82cd0db238da115c3610455037e1cf80de899b0b3427c40e1859e0382211c42309a1117624684cc824306ec09043818b0a1172189c78d0625083e399820e831f023c040839f0276035209cc381031d032609c80c8873b06a41ce422199f20882068c78901a107760d481dc8abf1d049fa4229a62e061498982288aab115c5614551800e3e222a7c54700f9050619f81408a9b53544aa8e348a8f4cdc95f453d903a1f0a286c5c10d4d142e16984ee828320ac0a0915b235214342858d3c8a3f446456444dd80f65732255c4db2ae912462488f4e84570dac11543a780260e9a164c4dd095502ae28f80aa81c3038444b82c9178114ee5b6825715b9148e5288257154514560728e588a2715a4a6345119cb23d4c0da8f128a13025485740ab8156565c5e140ab81561422287c21f295d142657f8aec89f31b7c8b9429d86ca0a72279d38700f913be19c8c24895714dc25544eb9cb23d3c1fc8f5289d327342618a9e89b3225c12d44d7827e4cac2ac44d5800e398a25ecd1d06ad12c625884bc8287005c0a144d1993232246518455195d13360868530897b435c75983f92199108ea96842288b7042c536439f875e0ec41cf40fd899203f2223c4470b8906fe307845b037d12e626a87c0896f039478544b581223dea017c02f228912ce0458f7a849f093c6ed41f7a07e42d40fb8fde896312c486783fb1d6112c61f983f51d69128e25190de895f39bc75b81f71d15123e24790d8895b411c7f381f72191129626084d089473fb40fb904c8337066c0c5449f9bf612762008f76891f412c0fb8fea890b045c30d84728907394c89384a288ef0ed4867431182d20c4206ac0d5226511ce212840088d3131c293876c80eb01d48bb44638c1e062a223c4bf0e3110fe7058df70922342a219c18d086510ee0fe90de88733c5c0fe8f7a82430fe4090442b87d20fd498c90d0881350e420041bf8b6e06fcab34401822e14c21d6c16d22821c721d3c0e501590d560498f7a80db008403643118b520baa052c4090c95027e04f843d08020292106c02102cb56b402340a59d76029421c820d2b3a10e486e8ebb041a43841fd90850cf253dc40f81950b4a05a432590d5002e16241ce9027038642e40b286132736170404c83a304c2281c48582d3139d059684290e121d2059421f420da9ee06542d290850686071c85c9027004620348748c5110021f147c0811b0f463c320b2cebb21aa2124090c0170b1202de108949b2ab502968428ebb1c1e38447f88015035a048486e820d21c219e41fd858b073a409c0b5816508260eb431285a300d2134c1ee83df100e44fc05b87b70f4e0294358858082cb08348708ebb1fe2005409090dd07f642140d6858b0cf20e7481393eb02ca10ac778420d8b32383c708835702da18648ba8633021e0cb439b8531287201ec188826082433aec8428ff1035a00540438ef1024243842c581650b464fac1f4847b0422) (ReplayFast.packedGroup 6 0x4ec1b340b382da08aa027c14d009e160408e80b3002105be0b786b102bd10869f593470c4909ce36687890ea60ba4287827288373354241413986ba04e220cc7330ca50dee32985f70e9d0a5e1978a2684b70dec73540e189b20a5c12d80e115450e6e1cd8e98880700ec00843ed8b7e14321f0c3f307f63a340fa8e7283ef07dc1f08fbb0402410a1f0c1f503f23f8a1e8c3d11aa635940ff8d5887a30f440fd82011b790f4670281fd1b5d0f362ed82b887730ee484c43c1816a00421d4c3c1079a0ea473543cd83fa07fc73743c19d3e39e40fd8eb6877308047ea43a984023a5a1d0c1fb1ff10e6e0fd8e72872f07ec7fb436d8046337462840fd897603f2115c5b904550d1627287011b9a5392195c445153505f6013817c865311d4a65431388c2115c58e42fb86de0bd60c282430459052e3bb814a85bf092c27e85f908f60f8419486310c5e197a15ec4e70a7d097e39b82bc825f04bc12f908b03e2415a12fc1ff0cf904be864904703e641da091c6812a2e154a06fc07701bd036e2e2815e81a716241f985ad0ed102be2c483f9073901e603c8a59123a0f4a03cc07915ae034c0508ad5015e1b4c30880da815f01e456b80d301422b54057863501b601e456b80a115aa1dec308935f115a2ba435a8ac9155e2b0c5228aba815f01e456b80d301422b54057877b01b7263400440af80f22b5c06980a115aa2a843988545123a22bc90b846900fa13042eb83a915260cbc05788a3001101e603c80db00f901e69438a9300f229649bb842100fa221412f82f5223225bc00440db80f229649b0888501a62a843aa805502fe0b7a03cc07925f22a4a03cc13b05f6042c03c812f01b601f495f88e123ae4e3428f407995760bec29a810b00f24e14091407980f2134217dc75500a90b7e56a84a10a3d034e48e80d30f1a0b7a069c0d30a920dcc2be42f98d9a44c217ac2f51542034c2a4857c85eb2b543aa8373131a015212fc75501e22b2412f85491aba054c093425fa6be0022093c56f09421e72078c0f1024e146c078c0f10a920152078c0f10f3a036407880cd0f3903c6704809f01e200242b7927301d6097c6348c5b162a55a45ff425fa4e603ac1978c3103be2c12078c0f101724ae417d825e85a319ec88c405580122c4402a42c98c9e0bda06cc16f02d202e417d828280ab00240aa800901a6015465f8c67228e323c6538d5d196e0ed41e282c9166e3dd41978c312466029c06c886726c24a1c03e42c994820f4a02ac2d108fa0152071c16902da52041a4405584ae015452c83cd162a038c9af8b3281c71b6c16984ed1656451c591893f0c820bd44178b3108aa0ed429b8481059244ec4278853245e21ac07180d885eb0ed429b841b0a5614b408e80a701b2299443686b510aa10c43a842d184ae451ca7682f505a20f14591948516550bd6451855d09861752168d4ed166628ac301855c81a700ac004ca3301a60b446518373001232ec16fc3b91b760c4c17a85e3224a2262168cca301a60dcc3c6841884e724ac366820f8bee1d320a7d1eb04e60e6a093c14f0bd9037627e83a081a7318406e8b9b05f22cd451980d3041e30ac4d380cd159d034e63080dd13622e6c17c8b3501a632ec1688127159e549446b8c2b1c3232f2093cc6119760be40ef8b3481bb0be459a80d318c23834615832f01ba32ec76081df159d037606986ed18c23834615832f05f22cd416f86ef1466049c65e882304aa037400842f9a392034a107d28701a7034c59a8a3307a505d609d80d481a701f40ba8c61159e0b148618c61159e0b14065833b1466043c1a2823513620db465e8bab281e129c0698cbb02f20954195820f0d9a0be40f58607050e079405a865086db0d9492b8cbb0052328a1a2cc61060e0b1419d8b83070632f41e0836524ae32ea0bacca3080628cc066c2fb019903ae0a6923480ab49cc02a947d1629015602a89b7029a03ac91a8b0481d701543bb8731029a24fc05c9293275a00345998b2b26762c8c3dc8609065e11da02ac05524e62ce202ac3730eaa053402a879d24e62cd405c83ed166614cc26d923322de153c582405580aa02e41d84055829a1d541b9893f00aa2ccc9219235234201f41a28b050f16040c39592bf166e236c16384df0fce2cac07581750f7211b45984055a44a340402a932486170cbc1b642e796160cbc58041ef80020b9c0f881ef1ab10b9e6d781f51aa50b963a4811905ca0bc44ae42e58ad6003e087810d001d001e3da94f707a21d4c6dd817722e215a434c8397071a44c40b982e705ca0ff400385511f3e2d241858b5d037a023426a469982ee15a4898817302a61eba34bccb7186232fcab48b368cff42d438090de8cfb07e481643d184f609f40bb8bbf0b4a0e549dd432d865a19f40fc899b07a241aa33ed03920521c048194673823a53dc0bb85a925a5199e86c8feb03fa41ea21cc4391ef63c5c0fe8f4a8457187c0af400d801a08aa331c00d16110d9e006836680ab003402a42b5801a0ad232fc00d25a10eb600683ac81ab003406a4139801a04e232ec00d2a89034600680d084c300341304657801a47b2329c00d2595194600694c0877300341dc464f801a4efa326c00d10f1192600689b28c8f003455e40cd801a03322d8c00d0b610f4e00683d28c8b00344e84643801a57622e4c00d0b91))))) (q (q (q (ReplayFast.packedGroup 6 0x38c31480f885bb05a40b683488577199c1dc81ff03f6400215bce750ede184c2eb42b18ea21d34329879c82230f040884139849604e2153c77b29fd08ce15382a904650a6e3d38472850b1cdc38e424f895e0f3c10081f51d250926898875101560dc439a817305dd069e0d381bd1ccd07060e0829b162e0d045e041c1853630020d5c61f0c260d220a1c10b0c56047209bc23b061503fe3ce8d491a964de207ec0fd02a614a408e82b105ba53da07ec08d05fa03fc09b8ced02d2046c0a180fd03f200041018207080503f609b811b19da03f414282fd090e053c8bd8e271bd638ec6738d1507f203945554143850a0bf4243814f22f637dc668824f1c020fe4555413781fa0ac40d540fd849604dc07e82fd028633b46f3414385fa11346668487029e45ec6f085a5050a149426283f91902025430584491956378a07ec2bb089a0a14243814f22f60adc17281bd01fa039468783f902862dd461c883703820b144138b55049103f617e844d01fa0a14243814f22f62b1c555807908ce0fe404a8e1e85cb0aec172844d1982121c0a7917b19ae171c14282fd098e12ec3a4871f19d20c3437f8cb71966119c04a83f6856f113415b8ced19c50ade17e844d057603f41728627050a08d4243814f22f633b47118749090e131c25d871f1a2638f407283c315962b1c15b807885771134313828505fa08d4243814f22f6131c26494f7050207540e0827505760c241c383891c4635e46718e3d1ba2005c14886af11822f8403e82b7856e0d121c4c4c709920bf415d8285090e053c8bd830d0e0237547148d7d07f20a445e443879bc233346e48def1bce1abc2c988bd02850c261428487098e12ec17e828129ee075438f84c9038209d415d844d0c4e08d40a7917b196e31746428cb317ca02e4271846715960b140918de107f23332172c28505fa121c26384c906120b946f894f7050207540e082751c9239046bf82bb1bae1c041488be486130bf426384bb25c10b9617e844d01fa08d43138285090e053c8bd81db1a2e33ac71682e515962b1c55580790b9e0fd409142e59be203946754285850a14a41724285850a53dc08d82dd889a07040b484c509921904042803a850b0b7413b828485bb0b74184430d999a1c04674430985620e1c0008ced05fa121c0a7917b071203f41c68e271bd634546e98e3b19ce0fe40728309061a2a221c6c1f906110e265258286870f05a41018173040e15a46b38402861333b417e8487029e45ec26384c91bb610fc6fb8dcb1c0216a43da8a4b0a9a1414668824f057635d41fc829114ed0bf6294827b05cb024408e42dd8a52149c663414f829e121c8bb42b185020a162938750829f05a426284bb029e021c0478403082a096e0e39170835714a408e414f898a12ec208958f081d006e123801a8133104c312806907be1812017ce7703ea3a4200dc02f0356006c1c39174803700bc1c4814f0546006c3158099290106ae017814f02360a8c25e403184b607ec018414f805e06ac28e9175021e525c9198395029d094e6b581fb1b89079e7918f5903f63dfa0d5c02f054606ac017839506ad06ae01782f129ee0da2018c5791cd500be0f3850f006244946d9802f0b4a53dc9cd85f70e9a0e3c0d59233023a57842c041ab9b6600bc0f380310a1e44942d285f70e9a0e3c13a83b7273653dcaf08640805f06ac6d9851d03ce143c29081ef06ae1d14017810b0a62180c28394ca835736cc01881e7071a143c892874d0bee16941c691eb06a210ca018c1e71126091c01895390a3a0aba018cd6928fa49940a988930d2a1a14347824703ce00bc5a794f7283a00c404081aa80630274018822c83cf1d240c0c2471079055e0ab87a71b7207c46cc4157800207c46db401b80361d2401740f5aa1e19e433682fd01ea4202089c7a70c6503d60fa8fda805f1e440a9824704a600aca3e81ef0a42006c89294810ad61e343be87451aba19040c0830907320a2c14280a702320ac43d38531005e18cc06a85990226543c35b81e70e0203d45c38157172d06060a9801b048e52043208d5d0e8a1df43c6856b224a00aca3e81ef0a420b041c484a305e20b7413882e5218a029c41f86f7030200bc2b983eb01762b6c05f8a5e805f014c281802e85630ac437b44a385ca0472247c4bf23a5120e7688eb503f23a42240cf3d1eee07d478e447d8ad248cc0b944779e3a3e6c1008f7685af342416b4403899213142468402886312fc261803a88333c547b682011ec50bbe17784ac87db123c1f681f904023f0a1f6d06103ea40021e7ce6903f239e21c5d041216607d4a7b8fe082bb185c915815c86f716dc2514227844e155a177c2ef03f207d47fa42ef9f7e080482b42eb85d60e7c2f0865507da10c2175c6c10d920dec175838a81a30bbc068439f8e9a10643a9429f818a0e0c1e7882b105a20c4409887723de475c14f870b0b0e0e7a19ec33d070620ac41891a923ae51d48d3447584320d22068c5010f12034439085690aee0dea236c09324650356a1c94cb069101de03b80d4877b1dfc39883bd0e9911a639887770bf61d3222ac5351391111e0459232888b030419f8383248e20ac4168519235247bc55f875a879b15fc1e640d38cda034a093d35f024d10c6375844685bf1e2416f436786ba16d2114c351045102be00b80ae8457) (ReplayFast.packedGroup 6 0x834180c69d21cd083683f836d060101360ca804d1fde0c3486f85f10bfa0afc1e390d921a2165c00e84b31d6e0fd47bd8083041a3bba186c4b30b8e0a4c7778251009a0d247f7907f05ba3adc0f1819f0432024c871812121a252c40c38604857f1a6c873404d809a07862598eb6809b0c3486f8665009a434405782bf20450136194830d04a20b7433291770c960fa423d84f10d46015c0098eef01061812009d0df20fe06540f090230386086414d8013047e3c2c4048281063e01342ee42bf861a437c128907f065a021c8738eef0d1a0afa196c017061a437c1fc832904a241fc0ca86650d460a6c1128eee86530c34128907f0cca058c81181c3216a0de47bd90c90126088c3514163807a437c0ca81790b6602bc0b181e521a2200c325888107d209f42ec858721c90c36128907f032a17f4ac781c726323adc81190d10046005c873868b0d36438c86c8c5107ea3372180d0e30d16439a15fc12121c50a6e11f954104210a4e0418f7a851b0854864419f802a436433290df0d460fec2c5839d051900660cf829300310a3610c902284db132c2a18dfd082e108a0afc5a302be18cc72f86950601025e2d0809701b703d43194097812e0a043a4816d06ad025e04b82810e920d5a04bc0970c32193204bc7470502168404b826d0d0e1a4406d8329284d036e2ba8571098e123475f80da84db1d24a6d87490e8e0a042de8357276e046c119d4390451089e34a86870d22023c0e8d0d5210a3bc487090e902423aea07ac61901ea000404a83690af607440868011021e184caf094f683a3006c0e880fb0f4d0746000857b010e023c04a8619091a100c0f78011030e53da07ac0930003185c30a800103a203d4a7b81550af6047405e858083a3046408d849281eb185430b800103a21d2407a828883a3157408b822681eb00040e886150c2e150422e933f0a92184c30c862f0aee15ec0aa89cd0c820f9c030855d2466144c02a82ab04da0aa407a820b810a023421841d18c2a185c000854108ba184c30c857702b2074408781170aba082c13682ab010a08ca105c00103a2045c2ae87490511074630b86190c2a13fc4ea82bf0f4d000630b861300024f4c00d86190c2a03ec0e881170536053c04881ee83a3074400093470c4a185430b801b01f61174317857b0022201c02981ed24da56720e8c6150c2e006c07d845d0af602f400841579df214547a440018036185c309862f0c2a15ec07d845d068a127c000857b0c5e184c30a86170036186407d845d068a055c08b8f3d0af61854317861300360004a7b856901f6185c22e834502ae043c08b81710ca200141a0819527d615dc2b881f1065a1d247a8820b0a9a0744143826d051a3e647c7830d1e590cb6196909c82af18640ab87a68683185c30c86150232509c0abc0fd02ad00061a7857b0c5e184c30a86170ad2006c30c80fb08ba0d141a0811309fe07d4000434f8af618bc30986150c2e006c30c80fb08ba0d146fd840109010d1616484228683045c240432d812a02447ce4327812610e2088c0710222198a178d163082505be2cd83ad02de0c9a16bc0d901990abe125907e85470e54003427185ca10e20d3c401087106762fb875080cf069c7558067033a39b2033c1b500cd09be26093d68453160ca138d1b1a4a07ec69641db8d8a1b440af402b83fe07e477f400f8056003a0dccf0303e23c1a0d2d0b51e1642ac8118eb7034a004c01186bc836706cc33b858e8367435c33a907a814b41fc86f866f21c50136196802b0b5e172c33f400f9336003c851402b933607fc0f89064801f07e481c4007848e00ac1cc81b3000e14ac8b08cdb04de031a003c247001e349c0d98d25000e046416b402b800e091c0078d251a4e06cc48a86210c46509a003c247036600ac138800f1df205b43c88007277648cc08e819505e209dc989858107323d2410a83511e8e3d5c00f8f292a9a0a443fe807d0fa601341d3958f1cb100ae12383410365003e15181b3048e003c1578439068a0e642b682470366003c1578439068a0e6448a856902ee15c4a3e802b054605b422980870c0606e41a78229042a0d640f280a50d36106c3c681da869f003ca504345914e15a4a508172837308e421c8399122a15a430f8177009a02940e383451f4a3e4c73193271e5e559c00b81b8868b07fc3358f7c83b7076c03c800900fa1a5c1b086f2801f046415181b302da091c1e0800f22c245d40b9871d08720d142b4827b0a6205dc1cc821b1b8d003e08c81b3048e0d2c1cc800f1a450d1669f81ff1a590a8e0d982470546031c21c91750a3a1d1466d434188720abe9199174854706cc12382a3114e09ec23e42a384e2563c1b98399122a15a430f8177009a071415181ff1f3e3cbc10d81e11db50a8e1cc89150ad205dc0e2958f04e2187c02683731ef23cac10d81e11db109c628e82a3073106ce123801b0f5d031e0a98247018e1d2421c40c78036031a007c271246604740b98577001d031e0638247069206cc18e82ae8367091c1a483d1039645840b9871d0aee54341a884010731036e262848b01b5069e75581b3034d0c3600b83f90613008c66e8b6685fb17fc1a741b9804606e2177d06d20e20fe474a42e5a2c21c742004151a4d21cea07ccf751efa396c7bc8f4b02423b62071c4fb02a2156c4d7808f012a)) (q (ReplayFast.packedGroup 6 0x35ea4e8380816f06341e2408985c2248a037c47f01121142026d43b0e2a179c107403788460fb200dc03700b9001e05b80070302013405b801a809b013491d818080370e4400d805d81ae01740378ff080bb01748de40d7a10a017485240c9a9ee1eba063c10f165902de05b834b009902de026810f016e09dca4b40b7803644c2057c6070662195c1e640a586be2fb204bc73d056d01be0fe800280db0d241e881cb04e1013600d804c805700ac0018f0103e63c12035d03f03e641aa015c02b0371018e5f9802515f901360268062800f001c08d82a3018e0a0a031c247064a0bb2026c2a3009a36ca02ec1ff072501361c7800680970b3c1618a7a808f435c82f81f51ffd0106020905d03ea3fea020c20103f23f0201cc7150e2e1d4a01bc03506ae45d46f2803700721a9c32d94391a11004e08d8013051100e601a804b0d0e023c0268087032e089c02390951fba3ba480b830f214d00d601c835722ea18640b6801b0d06166401a91eb012e1974919810f010605340648304806b0d5c8ba91eb06ae45d401c86190b3205b4130804b29f2066417486830036025c141831d04620104041803480970d5c30c816d009616642df826080970d5c10b82190d4e023c026804b03a1013623d93ea80970d5c10c86a7011e085c023835704321994313909528d23f748538597003a023c2d68ea1036a0fe4a5d403986ae45d430c816d007206240c382610b420f0414482670021011e0fd8ffd1cf6401c80581211dc500e68ba861902da00e4a6e804700a2194413083c104ce1684144404782c2098201cc691011e078a01bc2531c1d00d61a3853a805b436c3078eb321b640841df907a804f038c03c401986f20062009c40106420b92001c4b50006438c83f802d00260d2400190e320fe0a4c7778035004e12cc75b803706aa436404e843702a6011c01c8c532b9a10ac61e40478026009c01b835521b23fbc2598eb7002a065400190e320fe408c215836c807308540e6835a806f004c7f7802709663adc00a81950006438c83f82931dde437c2c5830d016d009e0098fef0006438c83f82931dde00d401390df035e0d5486c8437171e57342278b79097e2e141fd84611d6e00240458558804f000c01384b31d6e0d5487182931dde00d486c8437171e57342158b78804f004c7f7907f035a0782009c013204641fc00190e3004e00b63388308804f12cc0138343216a00e47bd4027806e3ada009d07f04b6437c00981bb03c1004e001825b014a437c1498eef20fe438c00980271d6e048432590d0804f00d404781c521b22de48b183f321a1004e001825b014a437c871907f05263bbc01a95cd0026458c5c790d1086e048486c808f1d6d004e1f48003014a437c83f803500ba070c0c28eb7216a01f400982c7059a20e411f40138096177416281b08007000c811802704b6437c83f80032046009c7bd808b1d6e06ec01a82232192024c86c867907f6004c1bc90b503860bc45bc4013a1be009c7bd808b1d6e024c86c83fb20fe19e40dd815305263bbc01a801316d5009e00184752045000e7bd809320fe022c75b81a121b200b42dc8003069206ac0b9821d2192009c087816e804f3fbc0458eb705263bbc01390e5008e42ac14c817b102228f2023cfef21ca16540458eb7002a059413483f5016616748684003a0fe022c75b81a1005a16e40bc82dd0686167c85a80470476000c78580e5034a09dc0ce40038b3e06841498eef004e00d4140827521ca42ac148817b0ffa1ffc400916b103a1f1447a82d900061be4a898210808f00b41a190b50073022c75b8035029a046c25b8078806f437c05790d102c6458a016cf7b21be00b40458eb6805b41fc7bd82931dde00b44018881034616cc04990d903ba19e41fd8f0b075617647f785870502439201ac2af09663adc01a90d1006e43641fa8017008e01341498eef00c600e487340639d6e008411a90d121b20fd400b866521be104c35181bb0422088c10c86590f7a43248278b7d0f92018c14d833f00d500e601086650d16438c21b81c904221ef43e387c50f9221fc432880b00de01b42b0846b047e018c1bf8379051a413a01bc03521a212cc75b82bf21ce437c34f868d20fe438c0908eef01123dea01ac24b006a437c2598eb7008e05ac026907f0376035c01b83550d521a8c15182252b46088c10c8659055243241268323207a555201bc4b3006a011c01c8037027211ec04983c50c960d240c6c3c70ad24e640b941399d6e381c09c40d789663adc01a8047009a381c06b8039006e0d5409cc1391fde067c1a441398c9645dc13787a081af035cad181930d46159c23d83c681af05ac8b180110b1a126c1318282806b0a4c25982bf0b3a439c34e8e051c0e011c98c804d006a565434585f90b7e05ac04e801101ae101437882b302720b941174035857e439c34e907f0d16438c98c85f921b212cc75b804702d60134005803505ee3bbc04e8437031a07245c88b43041a42d4163815316c90836151814d060907260db81ad216a0d0c7f74047a046078402381a1035241fc18090de808f01340e4804707d20834868931921be0c361fd830986aa4362106c665015e0fd486f82bf21b1072600b801521a2458c7f740478046199402387c71102083486f81c9073a0c247f7858721ca09f413b8702841b) (q (ReplayFast.packedGroup 6 0x3ce4ff84688097001c08f86f9131a00a4025844281db4a1c5e540e7829a013c89540df821e1ca205fc0bf18f227dc5888c6b18fa00a458e80cb8c0613a205fc9f7017e0f4c58e40bf817e301c06f8c7f281614d463540bf817e2aa406f8c7f0202032a06fc0070142263463e40bf821e037c63f80bf18fa00948d040df89ea02ec1e4829501974a1c5e340bf93ee11a205ac00713190296162833c8137032c27382c51c85019e7ac84911df1018e34786910085013683d8e9707ea41e2025c15518e6056c637403182b2543c1fd80310961010e86a8ebb07ea4372006c04324e6012c578804301c6012c57b892914762bd4299814d0172003457782ff01e611841da88870d6a279a021c007014a012c06f80bf00ce04ec5268043060a001c0aa813b15ee2bec0268aeb0136018c055937f052d026e494863900fa026c57a887d268e2bba04dc23d01d9013657d89290e6e0fc457a85332232222444888771066013457e928906a601f411e85d10aca46fc1c194570dae1ad419980a70eea44c48f582ab0b4a0bca026c7df15de04f403e824b0a9611ec5798af1046e115c8374043800e012c033813b149a055457b84e7125202fc05280df009a026c05381150d9a028413984a100fa2bd411e9119008614cc443889101ce177c419803d092a0e0c1d9833301564ca42af81668137012c033813b24fe2bd4026815515ee293449480bf014a037c366828b2232010c448883322e202d2026c06702aa012c09d8af7149a24a405f80a501be128457a9119110e22442ef88330136010c02680b480872bdc88c888915de010c07e825d076a2bc207ecaef15ee118457840b5800e028416f807d047a0e0c05582f9088e11b4ace409b8a66139c49480df014e09ec0738495007a010c1d98aef09fa0134a7784130b86026c2aa4067800e02fc052804b01be019c1828b111aba03f405380b502620f4c2448989130a08dc0768968826324a45268af715ea4eac27385332232039c443803d0086177c577826509fa0f7c20a804d8e2e013207ed3cd24662bdc57a8aeb046e03b6197927c80cf02fc03387cc817f029402580df059e23e41e98a4c80cf029406f82371e92001c025824b00fa019c0b480fd04ea53dc14080fb07a64b4c8988af115d6460c3d94067849601f402580df00ce07dc04a808d010a03d4a40869302ea0e2c04c85d315dd019e10184190c3202343498066814b001c025897107a62bb2025c007009602945de8b1102aa095c5e040a58096037c05280ed175a02fc0a689a714fd02fe00380a5009603b45d680df04ae2fac4d380be81db001c052811f01da02ac1b880df01c62c440aa828f060a3d92076c04b25b6028407640a58096029476383ef01db2fac0148bd4814b001c06f80a501c62c441f38ba1051e2a0c5e78bf3046e010c22240a58096037c5f680a517d6077c92e8a7e814b012c06f823712e601f405280bf85ae29fa052cbed059e111456280430c6a029426e8bca809703b40b0813101be0b5c0a984890e6e08dc025816302ca139c0608e430666495c12f8bdb03d614d405f8563014e00f4021927f08da2f4499d841305be059e2f985e70c8905962348a8482c7037c16783ef1509012e06f816101da04c416b8153046e0cfc0a0838305820b3c25082f904e6058c53e862700fa2e541bb863f0c6a29dc26e804a82a7001c08f8a73014202ac16784e7018223240b34123867e054a076c16105ae001c0b080ed09422eea076c00702622e8c0b080df01da25cc03e40ed800e2edc53a9583111622c444491ef110e2144060853508ca059409180a7088e11b411c862d1106024474d86cd06ee171c216909b037a03b45da412389ce02fc18b88a9036e06f435a885b024505962329583111622c429a92331106029c05f81bd062d05860038161131a2f020b0c0070262037c0b28305000e2634147816117e62ec4541928900fa2f6411e84650a6a02fc053923308da02448374165826205340ef923517610586003833f028226345d8810f02c205348d04161851e059a098c00701be0584098898d02ca502c29a8bd882cb058406f81312816058e25080ba82c3028406f8007131a2f044ca811f060e0704084863900fa08f40b08a3b120a2f920b0c0071782047c541828f28aa491a098c007026226345f9413182c2001c5e1811f24aa04240984161800e08dc5e14131800e2f0c25082d717ce2a1429982cf14e103863bb937281bf251c06f83d315b1037e00380e101be01f45a38b3d128e26345a58469169a050419f813102c22d0411a845508ca0e0c316888511160b041dd85cd083e22c431a806516861a04366844f0b8e123a0b0c007128e03845a380df131a2d2c2348b4d02622cf403e8b4108aa119444283bb0b9a107c31a80651686102c2278b3f07c6191c5a283c504762642098c00701c22d1c06f898d16962cf403e845302622cec2368b41014e115444283bb0b9a107c31a80651686573459f93c1168a1b2ca9493eb2261037e00380e1168e2cf44a3824b0c722d3406f8ad9131a2d2c3c4812905be0bac5a28b3f08a604c45a08b3b275203ca06fc60301bd054e0a0838281c3001c59e815315b248a403e80e313720384182894707ce135c115818f167e18241e2823b05dd054e0038b3d162205542218b4a827303947a5811b1e09) (ReplayFast.packedGroup 6 0x38c03f8027011213bc163938714ed022603f850b00e101fe03280290eaa48a402a4065800e01943328755024e030c03f9119014a2c7a03fc00700e201943328755024e030c03f80650112139c038806f004e267c4d18c09160214cc88c833f04d609e43448b95236a221444388e10eb618dc31d8103020a041c2e685df0dc2142408e40c380de04c4003807100ca19943aa812700fe44644fd83d280ff2244419836280cb01c42a4807f018628141e980c300e2152403f8c8f00ca2c92061c007018601bc606808909ce009c3aa8127190655a42998b230a8e13ca061c06f014f092c091408980e2152403f806f004e02240538a89156201e43c4832f1f01029e04480710a9201fc03780270eaa03c493980a7067e0194003878901b2034448c40a7a4e601c42a4807f126216c45924089811201c42a4807f014e49cc49880cd1649029e07f8089800e1994037875501122a24ab481271555022603886650a9201fc037802701120294ab4853309b6303c14a8d85174902960388141067e01bc1f28c088113001c3aa812680df009c91a939900de2aac0448a53014a00a4a358533052a35da052c0270a924644206406f80e201bc11d8089004e02948c8928702790296038806f047602240139233014e4e6401484e7250e02945778bc912f625dc19f80c104d609e43448533223222a45ca80e911c246d444288870c6e18ec3ad8105020e17342ef86e10186060a037c08900de009c91980a700e22c8c07e8c8f23224a1c014810100f90226013831480df01c49148108804f01c40378027046a0224914810902471e241d18db129ee13e2044c08900de2704091408980de00a40918089027604fc5918101025104fe038823b004d048e0138071024608ec606412382aa009c0388029027608ec0378b232ad212846414089829a009c0448071047601e2044c06f00e248a401484a1021202240918a892ad22aaa091c06f0a0203642fa408982760534529402780de009c0ac8122804f048c038802700de128409f81530052139c0528bc9223214cc442888710a204ec577833f0d120f2c5e2851708ca022417c415382462704037413f80de048c0758a77138201bc250812301d62aac014946b0a660a5409d8a52804f01c40a99229027e009c591815b170601f20adc12302b201ba0a9c12300de01c401480eb09420424641807909c20294094c15900f9048e09d814d00de01c40a99229005204a409182c104e504a6003807102a648a4014806f12620b9c5298b0109ce0ce4402853302522c7a0a9c00700e20554014815305ce294c58084e70672201429a8b1a82a7001c038815500521d5419f830b0246303454482cf058a09e43448b51174a238409381850eba090c60486350c7e14cc88c80bf236a221403d81070b9a0bd4602817d0c5a45d480a406f80e201bc0aa807e80df0554003875500e200a40a98c8f0f3a08ec09d8b250616303c68c91eb01f605742d08c7326f24e6c23284c500de38e20a9c06502762c92032c0710eaa01946078029281614d46394027a452009a09ec13d164a2e0c5e7413d80e2235c5608aee80e3001c03889cb07a501c60038b0b027a054c62084a1000e01c40148c390a6612aca05829517ea2ed40acc6ed06ba0b8c15a4153800e01c4014898d187d04f6003807100522c2c4c680a1187d01c60038153188204f403886e512de2ed2038c00700e22c2c0ac8bf501c62a5c0a9955f188105664e0813d800e30d40388b0b01c604f454b4153800e30d40388b0b01c62a5c050813d832230fa038c0070762272c03883c0812f0d943bd82a70c22168404b407f805201fc0ef814d24e624c451d8b1f0a66231c91a8b0080ff001c014898d00fe03fe48483d314a501fe0149285027a01fc580928707e22bbc1688b1e80ff001c09e86f90eaa01fc09d83d30cca03fc4d0413d8052231c29a8aa70e560ce44a8407f823e01fc098c9a107a501fe03f92f91645042603f928912e6019203fc6f9251201fa079c281087101fe0038065005203cc03f8109000e00a403280f300fe263458d853501d6294ca75867b250e2bba079c06525f2001c01480f30213263459340f38052001c36d80bf09ca26340758a5305a62c6c29a83130f0a10742c288870d6a214489880898c4e10ba032c029192628140798b2500ca28ec0a680bb190a136c14a8bcf06ba092c044406580522c945588101179e0194167810880cb0cfc014868904f223843ae863502022f3c0918c732b0622142e68065196208dc5bd4115858a2ac2084ce0d16f503ce50283d281db0cbc4d083bd181d00a60768b21005254ec64540ed81da44dc6b64029800e30ec0768c0b01e600a497c8b2081db27fc0768c8d021211a46454109800e0424590804b187504260768b99191903b64ff80ed07a62c82076c007187603b46458e0303be238455687ef239503b600381090e5630ec19c875513fe0b5c55680ed2a4a0cbc4d3830b26ee0e9441182c116ee08ec5e5882104aa00243778319050e0a0c0f486c306220bea076caad014e32340148c0b23961fac8f780c1067e49ac254849901d20b3c01e8b770052302c64693771796472c3f888e31c06322c8ad882b067e0f941528008805304545568c8d0052002411d8b8301d9045616b81df191500a6637802912e6322a07ec33f0b81)))) (q (q (ReplayFast.packedGroup 6 0x49041ff404983d6072c1e886a30cb6031a010d171004201240368439016345c402481cb07a205b40aa81170106046c04981eb017602c434580c70197229416484d31af5031e39b847281770d9406f83d90eca0b2a058c0610e260ffa024c68f009100861b483490a4207bc08b868f0b32044a00ac0150cee19a48404015a0f619ac86d4001812202547bb80851db2023472d824b002a33b478b800100060ff410482031efa3cac307866903350056048808d1cb6021476c8021012a3ddc0608f7922c6026c1fd890d1e2e000c10481b5002a035c7be40ad857607f4050c3f51fd1000600086928137168c0008632812f3c5c0d78f788053016c02983e929ee10f40468081011e022c01e803707ce08ec11b8f771e2e0da40b686050c4a3dd400e8ae5136201e43a4802901760c5c37f81e6803b00742cb8ed907d21a1434793431efa3de4aad843701a622745338ae1171a2e2c29b8135062d019e7bb8f7507e63de2031d3eb0c4a014c302402780c6009a032c01f0239013e77e81ff1df5007e16e810f0b0205cc2b48177018a007ca1480bc803f046408781730ad205dc06281d905ba16040c38195003e4c4c02781571e523d3c77c8e591eae553400b87fd0fa602b40588f4704ee019a027c10f02e615a40bb80c503b2296c085804f004a17f42ff8065264e07fc063406580f208ec04d404f85ba14bc0878581262605cc2b4857102ee296c06281d900ca1d5416e8581030e04341b782310972025c306804f25a5019605081ff00ca031e7b18efb01ca396a050d32700cb0fa405e80c700f2180411d80a100c9031e34d874e818b043c0b9856902ee0b742c0818703ca09f496940c382d20dbc086811d02d201cc1e040c1882612c401240bf8a7a011203bc0c7226100de03b816d02d20da4085938d02da05a44f4808d012a021426b84c309a604cca02824b042652042278036801f53dc0bb85690da644c40b9800e8173412482583f507e63a2c826958f0d1e02aa05ac4f7081d02ae0468348800f001c17e40a7800e0922052c0070561026e0038522812f001c22d4089800e051a03fc00716ad01c60038c4880df001c5b54065800e2a92030c0070f39017e08b87ae806b1a3c01a405984a20b7402c82dd0bca17da02cc6a30caa17da02ac00701f5013e13e8406806300c420980248097001c0558371025d00fe35187490d4d00ce326839e8053001c12b402788521a542584025804e00a49638029004a009c49886388053012c0128b231732009a012c04b004a00cc6068071066e009c39880290142038c308877b191e01e435a81d705a6540c06091cb007a1fac43b8815007e01f4266870902f206a45bc82d5046a548201fc02926b6009a014c04b0066009c01480a1191d00a605a80288067001c0138025113e1de43988071006600a42a2898d29fe03b43178e0f08e63e02019c12b004f001c013804f0052038c5598c75007e00cc0c88c92809f001c013804b1922092c01f802502462634649403f804e01545934033804e009402580a71921009601f8025021201c2012c04b004a323c0138c910a8a0382012c0330096009c648803f005211fc211804f07ae2c8c0128d38809f00cc02580271922013c3c08b228067012c0138c91021e013c0198b22809f001c01f898d005100fe003804f0096009c648803f164602845d08c8e809f017c003802710de31d40718ab319260644013927b164d012e0258061009e0a744d0404b809649cc02c806101d62c02025c04f014201840258059009e01940378b0114a6025c014805900fe115458d407f80b20184580804f00e22c94276823b00961b7c14f833327f60954062810f0e7a19944428889102621dc8f782a107aa03bc0bc85c70f7200f4067406f8276018401391390285019603882c702290186032806f0052055402c804f12621844321806080df0194038804b066a016402780a1164a139416386df00de294c11d829e80df01c4197805900ca013c0508b2509ca01c4025833506fa207c56f404b8096016457780659732013a02cc04f009601c402c8065005202841ba8bce80cb001c0258059131a2f3c025897908d2013a02cc07100b205fc032806f1562281451d8c85075e207c5bd406f8142013a032c07100b20cec11d809a80b3013c01480a120d201c408f840d058a016402780a100e20194a928c0e80cb001c5d0802880b300a4763804f804e012c5e88a0900e208ec0328b27067601bc014809b156605fc0a68a3b009e324c643862900b20ebc5be406f804e0194593806f00e10196013805594120f4a025c02700aa012c9438c1080970154013804b23922c9a025c07100ca00a419b8055004e28240258c9301ce2acc13c883107c9019602a802700e20194037c3751622324a032c02700aa481c59340559c324d6c8ec807100521cc41b5908924ae02fc22f8065164a303c19b82bd00aa2ac2032c00726b600a43989089017e117c8ec8071131a1bcc032889114a620cc169823b05ce0e1202ac14d0296281402a4065829a24c402ac0b9009e03da013c00700ca009c014919100de01544d08c0f04ae0f4c580405580ca00a407180710eaa009c23780552322022403f850b081901fe03f808980ca00a40139191140a02240658b248113009c032802900e21d54237813700a901fe03880650052) (ReplayFast.packedGroup 6 0x443a880210012024423b4011811a025400e9175050a081466d82030c32081c104816d021e024420192330146004417b947f099e132c01d401d80120254125808d003a03d434980db0136169401b401d811a025400483ed003a009c01740378002011c2098036804f010c012864b004d00de1fb802507f22a340fa8ff6804f009c000402fa0be44140fc90d6803b33b41f6401980f611c401b40098012114c12580192902007430c809104120a140b98203040a48cc66d80a300220d1410589cc803b007400c8009004a00e42cc85a3011a000401e802f07ea3fe40fa905a805f00bc000403d87c2000201cc0190496036a00ec24329ee00660048025003a00e4325801922e2023400b4039804a02ac000824f07ea0fec1bd9319008100660ea81d3002f000400b848300320fd40fc905a803b007414287510043090c3da401d801200940468085041200041428751264a008412582850e9e1c4c12186088013114c125808d001203d401e400987ce114c0468043009a0244018824b268e01149fc8039003a1d0c030890d011a12941048008809b110412040398d9a07b401c92d307be143c30d4045a68e104c99d92412a5e1cc400e80dd014d010e6768459082500f63198693069900dea4091250ad60f6c205844b2736473c330852b0b46168497680b509fa0292018c13b006d00b62de85b9089d00ae1fa80299fa607fc7e981fb1ff5008e0119104804f2a340fc8023828a43ea010c02107f60fcc73982011d89008600c82011ff2401473b81491dc1006676883f52201005e1fd83f31d8a07e474640158826009454783fb07e6393a009c0610d9644c2001d08f07f2425a000c0010005002610287748003090c000400380061084001800901b6166404f800d0182024c06d85990b4a5204a0a86408013000c013802508f6125c092802d28f203046d6801a8007000c01180170c960304004809e8007008c009809f001a0f9c00a800325fe0f6c97e8060802b09b403f400385ba008c009809f0442005403c800d0032053c010811b0062000c14284088007000c014802b01ca01aa018c07503b2030200cc3d10692035414281a6802b008c0098003013e00341f38015036617fc003801d05ba190a009c0230032004c35286a30bfa0032009c0310692072c1e8801900460b740d58173043e02742a586552872004c06085ef075a1212009c10f0026169c2e440318032008c16e814f005a45dc8b185ab04fe13c42fe80550d46015c2c08a9b00b214c2016c0c128f245c200cc023004a005c32580190085005e01283a90576005c1fd93190875008e049802308f600b41a4801b016e0062016c02308f6024c32580191f01008e049802d013e008c6968d2f0f5e10e403280c5006209d40a8403180c20be401e402d805a11e4012809300620c9a016c0931f02008ea148093001a008c16e869b001a50a404980870a8a0c9c0e38009080611e42ff801d00ee0a0401e805f0239008e01180090871008e23c8006802f0ea400180ad009900260068019001200b4049808705ba0d0c0e38017103e100c03c8f6300060d0c01181f300aa03940278f37050244c401e4023827241aa00bc00901263d2c2cf83430032000c335801700d642dc2c880b326261c4c38782b8802f000c33581f30b3e0064004802d0126005c0728f7d009e3cdc2c880b30c3e0a0438782b902e5005e001866b047607cc00681c700320024016819500a64124828900f002e164401180450df214e2029c0030cd608ec00681c7003200240168093032a01dc0b993130a26409486986f90046005c05f82da805b024c72d4009803200940068003009a07f40f9800919a2334c7378eb11d663a2c1a184270cee3a9440f807100f20de41628e5b1d5e01f41ae82e48013000c012804d03fa002405082ba80130094001804d03e6016c00c800d05ba0d0c2cf8009005a0052004c59f06860094001804d03e6016c00c800d05ba0024016c5910c3e02bc9894009801a00640e38025000601340f9805b032a014c0048285005a433486981bf203d016e82483f52095014e0aa80218186027200cc665004a00340ca800305ba014c34d868b0be2179402685f703fa07cc05c8021005a43348698fe90c1e0d0c0e390b1203e00640c590c704363bb2016c00307ea37f46fd82bb038e00b421a9439093900860fe81951cde071c01080831cb5014e060808701261a3407c403da3060b9400f40318c96396c7bc83f91ee900a674b81f31d1500867408eb91d66118c726401d80c21cc43a8400d80020084006808b006205b4034843900c60004006808b006200840b6806908723c5c7a58097011e14447bb8037010200f47ba8067004a0f9c02d80530052181400e806e80d3022c0478f7729ee05dc8b180030b523dd40338245084e0094054805307820c0a018c0c906d100360008021001a01a41b48349012600c404cd59d27d501a6a7b916307fa024c060400d800200840b680690006031c8b195cb0182044404980871e96396c7bc80651eea3b6407c8675037609ec346821d06ce2b9403781cf1d520032034c16d0c3245d40348d2d1a5e026434a8087224a34240af832b01f10266060809927d501a608d8093018201a49f5862507ba076ca2640c780da10e41e8810f02aa020c08d8093018202ec024806124fe)) (q (ReplayFast.packedGroup 5 0x7c4002800f002205b40064011951a0fcc1fd8e8c801f0004004800303e2104c012812d001a417c82d83f51d2100360048619050a003c3a694f70c9a062416a40058016022c00080090126000c0f88413004a020c0038745002218bc3428005025a004c00a83f51c5e38c4006905e802b020c0498e231c4a003482d4013811600040f880830126338c672800d1d210016045800103f607c40498413004a020c00a800519b20fcc1fd8e7319ae3a340b4800d801a45d2002c0830116024c5698a8d000a04840b691751c42387c006c10f0236032c239400388260094006801300063a6a009c3f307f63a62006c413001a0092008c0070016022c0498009001e169406d400f88260094000800f004200441fa8e9d03f639da008c3a12121003e20980250002003c00883fb072e000a008c39b0001003e1f983f907ed003684b8e9d07ea4242003c011000e009400581550012024c04581170002004c0b8800d001e001400181ff0045003e00480250026003416e801708820a143a886b50d9a09dc007827d03ca086401f834500c212340a8401385760ea41fd843a8023001c012800b0012024c04580012632004415d802b075100460058083022e022c00482dd0b3e096c8b8840300aa00442f285f70e9e1d44298868b0c9a188c1164011868620d402a800b0116002416e808304b6100c8b8859f0126001c0aa814d0062004428986010a0600b42dd842508e618346848731050a012a008c2ad1b6217a42fb8088800f0044005815500120b7408b80830026053c2cf825b22e201542f585f70e9e1d44298800704ee193430e81510459004e0418117012605541e8834900da017405d80070161004600581550012024c04581170106104c00683ff07a20d24036805d248202ec0248012801b45dc03a88348017002400587af0012002c008811d001a007c21c400d802248cc0b985710ad20474086800b050a1d443a7800905ba023c31e86490ce6003412c8025078e0aec01483f30875004600582850ea20024079400b8032000407a800b0c66168c2cc80110012006c01284eb004e07ec00e401b8032002400d9175050a48cc008831b0465007672a83f91e35006600d917524660a1407a800b0c66168c2cc80110012023c114943900320094033801d004e0fcc7a781fb1e35009e78f81fb1ea500867ff81fb212d007678e81fb1ea1006e008800906d1002e008800906d20044004801b0d0a1a543a2816d22ea48cc320800b059208ca008c0f502d253dca8d80550c8201440089175050a043c03981872836100ca3f401182d2190407a94f72a360024ac886870179002604a801d050a) (q (ReplayFast.packedGroup 1 0x42cc800302d253dc06d862f0d1e179401940038002001c0048599006a036a000c0070016024c04580990016022c0008093000e002420980250006) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35665 : (runProg 6 (evenMask 217) (s35665,get4 s35665 0) p35665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h64 h70 h72 h78 h87 h90 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7475,(R u1 Z3 1)⟩,⟨(R u22 Z1113 22),Z4604,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1862,Z5714,Z1862,Z1862⟩,⟨Z2675,(R Z6582 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3739,(R Z7657 u94 94),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u90 Z1353 90),Z4998,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5802,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),(R Z6797 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z617,Z4079,Z7823,Z617⟩,⟨Z1458,Z5259,Z1458,Z1458⟩,⟨(R u107 Z2278 107),(R Z6172 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3067,(R Z7218 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z960,(R Z4484 u102 102),Z960,Z960⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5391 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6400 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3297,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7533 u94 94),(R u1 Z89 1)⟩,⟨(R u87 Z1191 87),Z4660,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 Z1899 45),Z5734,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),Z6632,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R Z7681 u64 64),(R u65 Z434 65)⟩,⟨Z1384,Z5017,Z1384,Z1384⟩,⟨(R Z2204 u110 110),(R Z5827 u102 102),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2887,(R Z6828 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z738,Z4112,Z738,Z738⟩,⟨Z1510,Z5280,Z1510,Z1510⟩,⟨(R u109 Z2320 109),(R Z6242 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3103,(R Z7303 u16 16),Z3103,Z3103⟩⟩,⟨⟨Z995,Z4518,Z995,Z995⟩,⟨Z1676,Z5414,Z1676,Z1676⟩,⟨(R u113 Z2553 113),Z6438,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,(R Z7389 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z156,Z3641,Z7592,Z156⟩,⟨(R u87 Z1232 87),Z4710,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2020,Z5760,Z2020,Z2020⟩,⟨Z2801,(R Z6686 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u43 Z519 43),Z3854,Z7754,(R u43 Z519 43)⟩,⟨Z1413,Z5037,Z1413,Z1413⟩,⟨(R u107 Z2229 107),Z5962,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z2973 126),Z6863,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u72 Z808 72),Z4240,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1584,(R Z5355 u102 102),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),(R Z7328 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1016,Z4549,Z1016,Z1016⟩,⟨Z1755,Z5669,Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6484,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3353,Z7416,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3686,Z7619,(R Z191 u66 66)⟩,⟨(R u90 Z1281 90),Z4942,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2060,Z5779,Z2060,Z2060⟩,⟨(R u87 Z2833 87),(R Z6774 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z565,Z3885,(R (R Z7790 u64 64) u94 94),Z565⟩,⟨(R u90 Z1442 90),Z5201,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2246 43),Z6008,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3011 43),Z7077,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4300,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1611,Z5373,Z1611,Z1611⟩,⟨(R u49 Z2495 49),Z6328,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3237,(R Z7348 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z1037,Z4570,Z1037,Z1037⟩,⟨(R u107 Z1827 107),Z5693,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,Z6542,Z2659,Z2659⟩,⟨Z3436,Z7448,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7485 u64 64),(R u1 Z18 1)⟩,⟨(R u87 Z1178 87),Z4618,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1875,Z5719,Z1875,Z1875⟩,⟨Z2679,(R Z6592 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u72 Z388 72),Z3760,Z7662,(R u72 Z388 72)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5003,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5807,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2870,Z6806,Z2870,Z2870⟩⟩,⟨⟨(R u45 Z634 45),Z4086,(R Z7836 u64 64),(R u45 Z634 45)⟩,⟨Z1467,Z5267,Z1467,Z1467⟩,⟨(R u45 Z2299 45),Z6188,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3076,(R Z7257 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u87 Z969 87),Z4494,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1658,(R Z5396 u102 102),Z1658,Z1658⟩,⟨(R u49 Z2525 49),Z6410,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u126 Z3301 126),(R Z7373 u16 16),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,Z7568,(R u1 Z101 1)⟩,⟨(R u87 Z1195 87),Z4676,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1964,Z5742,Z1964,Z1964⟩,⟨Z2737,Z6646,Z2737,Z2737⟩⟩,⟨⟨Z463,Z3823,Z7693,Z463⟩,⟨Z1388,Z5022,Z1388,Z1388⟩,⟨(R u43 Z2213 43),(R Z5834 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2892,Z6842,Z2892,Z2892⟩⟩,⟨⟨(R Z749 u16 16),Z4206,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1516 u94 94),(R Z5286 u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6252 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),(R Z7308 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z999,(R Z4524 u102 102),Z999,Z999⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5656,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6446 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3323,(R (R Z7396 u16 16) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z165,Z3653,(R Z7598 u94 94),Z165⟩,⟨(R u87 Z1236 87),Z4728,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2043,(R Z5764 u102 102),Z2043,Z2043⟩,⟨(R Z2812 u23 23),(R Z6710 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u43 Z530 43),Z3861,(R Z7772 u94 94),(R u43 Z530 43)⟩,⟨Z1421,Z5043,Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z5978,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2983 126),Z6870,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u72 Z812 72),Z4268,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1599,Z5359,Z1599,Z1599⟩,⟨Z2435,(R (R Z6290 u16 16) u64 64),Z2435,Z2435⟩,⟨(R u126 Z3195 126),(R Z7333 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1020,Z4553,Z1020,Z1020⟩,⟨(R Z1781 u66 66),Z5674,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2633,Z6494,Z2633,Z2633⟩,⟨Z3382,Z7420,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z318,Z3708,Z7633,Z318⟩,⟨(R u90 Z1287 90),Z4946,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2072 u8 8),Z5785,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2843,Z6780,Z2843,Z2843⟩⟩,⟨⟨(R Z587 u16 16),Z3926,(R (R Z7795 u64 64) u94 94),(R Z587 u16 16)⟩,⟨Z1446,Z5207,Z1446,Z1446⟩,⟨(R u43 Z2250 43),Z6022,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),(R Z7117 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1615 87),Z5377,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2507 113),Z6340,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3244,(R Z7356 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z1042,Z4574,Z1042,Z1042⟩,⟨Z1837,Z5698,Z1837,Z1837⟩,⟨Z2663,Z6552,Z2663,Z2663⟩,⟨Z3462,(R Z7454 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3559,(R Z7503 u94 94),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u87 Z1182 87),(R Z4628 u102 102),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1885,Z5724,Z1885,Z1885⟩,⟨Z2705,(R (R Z6600 u64 64) u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),Z3764,Z7668,(R u72 (R u70 Z393 70) 72)⟩,⟨Z1362,Z5007,Z1362,Z1362⟩,⟨Z2175,Z5813,Z2175,Z2175⟩,⟨Z2878,Z6813,Z2878,Z2878⟩⟩,⟨⟨(R u109 Z657 109),Z4094,(R Z7847 u64 64),(R u109 Z657 109)⟩,⟨Z1473,Z5271,Z1473,Z1473⟩,⟨(R u45 Z2307 45),Z6212,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3085,(R Z7294 u16 16),Z3085,Z3085⟩⟩,⟨⟨(R u87 Z981 87),Z4499,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1668,Z5400,Z1668,Z1668⟩,⟨(R u49 Z2529 49),Z6420,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u126 Z3305 126),(R Z7378 u16 16),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z7572,(R u65 Z117 65)⟩,⟨(R u87 Z1199 87),Z4692,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1968 u6 6),Z5747,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u126 Z2771 126),Z6656,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3829,(R Z7734 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1399,Z5026,Z1399,Z1399⟩,⟨(R u43 Z2221 43),Z5853,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),(R Z6849 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z773,Z4218,Z773,Z773⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5294,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6264 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7320 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z1003,Z4534,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5660,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6460 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3327,Z7401,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3672,(R Z7602 u94 94),(R u72 Z173 72)⟩,⟨(R u72 Z1246 72),Z4927,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2048,Z5769,Z2048,Z2048⟩,⟨Z2818,Z6742,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z547 107),Z3866,(R Z7778 u94 94),(R u107 Z547 107)⟩,⟨Z1431,Z5048,Z1431,Z1431⟩,⟨(R u107 Z2238 107),(R Z5994 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z2989 126),Z6874,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u78 Z816 78),Z4274,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u87 Z1603 87),Z5364,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6300,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7337 u16 16),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1026,(R Z4558 u102 102),Z1026,Z1026⟩,⟨(R u43 Z1792 43),Z5679,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2646,Z6514,Z2646,Z2646⟩,⟨Z3412,Z7426,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3716,Z7647,(R u72 Z331 72)⟩,⟨(R u90 Z1336 90),Z4951,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u72 Z2082 72),(R Z5792 u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2850,Z6785,Z2850,Z2850⟩⟩,⟨⟨(R Z591 u16 16),Z4054,Z7803,(R Z591 u16 16)⟩,⟨(R u90 Z1450 90),(R Z5250 u102 102),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2270 107),Z6112,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3041 107),(R (R Z7144 u64 64) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z883,Z4474,Z883,Z883⟩,⟨Z1621,(R Z5382 u102 102),Z1621,Z1621⟩,⟨(R u113 Z2511 113),Z6356,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3261,(R (R Z7361 u16 16) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u22 Z1097 22),Z4586,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1847,Z5704,Z1847,Z1847⟩,⟨Z2667,(R Z6566 u64 64),Z2667,Z2667⟩,⟨Z3467,(R (R Z7460 u64 64) u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3581,Z7523,(R u1 Z43 1)⟩,⟨(R u87 Z1187 87),(R Z4646 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1889,(R Z5728 u102 102),Z1889,Z1889⟩,⟨(R u113 Z2714 113),Z6612,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z397 72),Z3774,Z7674,(R u72 Z397 72)⟩,⟨Z1371,(R Z5013 u102 102),Z1371,Z1371⟩,⟨Z2179,(R Z5819 u102 102),Z2179,Z2179⟩,⟨Z2882,Z6822,Z2882,Z2882⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4102,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1490,Z5276,Z1490,Z1490⟩,⟨(R u45 Z2311 45),(R Z6232 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3099,(R Z7299 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z991,Z4512,Z991,Z991⟩,⟨(R Z1672 u94 94),Z5407,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3309,(R Z7383 u16 16),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7576,(R u65 Z130 65)⟩,⟨(R u22 Z1214 22),Z4705,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2012,Z5755,Z2012,Z2012⟩,⟨Z2790,(R Z6670 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3843,(R (R Z7740 u64 64) u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1409,(R Z5031 u102 102),Z1409,Z1409⟩,⟨(R u43 Z2225 43),Z5859,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,(R Z6853 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u78 Z804 78),Z4232,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1576,Z5309,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6270 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7324 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1007,Z4538,Z1007,Z1007⟩,⟨Z1744,Z5665,Z1744,Z1744⟩,⟨(R u113 Z2602 113),Z6472,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3337,Z7411,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3680,Z7612,(R u72 Z184 72)⟩,⟨(R Z1275 u26 26),Z4933,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2052,Z5774,Z2052,Z2052⟩,⟨(R u87 Z2822 87),(R Z6767 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z556 107),Z3881,(R Z7783 u94 94),(R u107 Z556 107)⟩,⟨(R Z1435 u26 26),Z5196,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2242,Z6004,Z2242,Z2242⟩,⟨(R u43 Z3002 43),(R (R Z7059 u16 16) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u72 Z820 72),(R Z4284 u102 102),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u87 Z1607 87),Z5368,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2483 u110 110),(R Z6314 u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R Z3232 u64 64),(R Z7341 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1030,Z4564,Z1030,Z1030⟩,⟨Z1807,(R Z5684 u102 102),Z1807,Z1807⟩,⟨Z2651,(R Z6532 u64 64),Z2651,Z2651⟩,⟨Z3420,Z7430,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3722,(R Z7653 u94 94),(R u72 Z335 72)⟩,⟨(R u90 Z1343 90),(R Z4994 u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u72 Z2093 72),Z5797,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2859,Z6789,Z2859,Z2859⟩⟩,⟨⟨Z613,Z4074,Z7818,Z613⟩,⟨(R u90 Z1454 90),Z5254,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2274 107),Z6132,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3052,(R Z7176 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z936,Z4478,Z936,Z936⟩,⟨Z1630,Z5386,Z1630,Z1630⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u126 Z3292 126),(R (R Z7365 u16 16) u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u22 Z1104 22),Z4596,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1853,Z5710,Z1853,Z1853⟩,⟨Z2671,(R Z6576 u94 94),Z2671,Z2671⟩,⟨Z3496,Z7469,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,Z7479,(R u1 Z5 1)⟩,⟨(R u87 Z1175 87),Z4608,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1863,Z5716,Z1863,Z1863⟩,⟨Z2676,(R Z6584 u94 94),Z2676,Z2676⟩⟩,⟨⟨(R u72 (R u70 Z381 70) 72),Z3756,(R Z7658 u94 94),(R u72 (R u70 Z381 70) 72)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4999,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5803,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,Z6800,Z2867,Z2867⟩⟩,⟨⟨Z618,Z4080,(R Z7826 u64 64),Z618⟩,⟨Z1459,Z5263,Z1459,Z1459⟩,⟨Z2294,Z6178,Z2294,Z2294⟩,⟨(R Z3073 u64 64),Z7223,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z4488,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5392 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2522,Z6402,Z2522,Z2522⟩,⟨Z3298,(R Z7370 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z7535 u94 94),(R u1 Z91 1)⟩,⟨(R u87 Z1192 87),Z4664,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z1905 45),Z5737,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2726 113),Z6634,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,Z7683,(R u65 Z440 65)⟩,⟨Z1385,Z5018,Z1385,Z1385⟩,⟨(R Z2206 u110 110),(R Z5828 u102 102),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2889,Z6833,Z2889,Z2889⟩⟩,⟨⟨(R Z746 u16 16),Z4118,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1513 u94 94),Z5281,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6244 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3104,(R Z7305 u16 16),Z3104,Z3104⟩⟩,⟨⟨Z996,Z4519,Z996,Z996⟩,⟨(R Z1677 u94 94),Z5653,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2554 113),Z6440,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3319,(R (R Z7391 u16 16) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3642,Z7593,Z161⟩,⟨(R u87 (R u72 Z1233 72) 87),Z4712,(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z2021,(R Z5761 u102 102),Z2021,Z2021⟩,⟨Z2804,(R Z6688 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z521 43),Z3858,Z7755,(R u43 Z521 43)⟩,⟨Z1418,Z5038,Z1418,Z1418⟩,⟨(R u107 Z2230 107),Z5972,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2976 90),Z6864,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z809,Z4244,Z809,Z809⟩,⟨Z1585,Z5356,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3185 126),(R Z7330 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z1017,Z4550,Z1017,Z1017⟩,⟨Z1756,Z5671,Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z6488,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3355,Z7417,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3691,Z7623,(R u1 Z206 1)⟩,⟨(R u90 Z1283 90),Z4943,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2061,Z5780,Z2061,Z2061⟩,⟨Z2834,(R Z6775 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z567,Z3886,(R Z7791 u94 94),Z567⟩,⟨(R u90 Z1443 90),Z5203,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2247 43),Z6010,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3015 43),(R Z7081 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4304,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1612 87),(R Z5374 u102 102),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2496 49),Z6332,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3238,(R (R Z7353 u16 16) u94 94),Z3238,Z3238⟩⟩,⟨⟨Z1038,Z4571,Z1038,Z1038⟩,⟨(R u107 Z1828 107),Z5694,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2660,Z6546,Z2660,Z2660⟩,⟨Z3437,Z7449,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R Z7487 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z1179 87),Z4620,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1877,Z5720,Z1877,Z1877⟩,⟨Z2680,(R Z6594 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),Z3761,Z7663,(R u72 (R u70 Z390 70) 72)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5004 u102 102),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5808,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,(R Z6809 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4088,Z7838,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1468,Z5268,Z1468,Z1468⟩,⟨(R u45 Z2300 45),(R Z6198 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3077 u64 64),(R Z7261 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z970,Z4496,Z970,Z970⟩,⟨Z1659,Z5397,Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R Z6414 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u126 Z3302 126),(R Z7374 u16 16),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z7569 u94 94),(R u1 Z104 1)⟩,⟨(R u87 Z1196 87),Z4678,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1965 u6 6),Z5743,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2746,Z6648,Z2746,Z2746⟩⟩,⟨⟨Z474,Z3825,(R Z7701 u94 94),Z474⟩,⟨Z1391,Z5023,Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z5839,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2895 49),Z6843,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z750,Z4208,Z750,Z750⟩,⟨(R Z1517 u94 94),(R Z5288 u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),(R Z6256 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),(R (R Z7311 u16 16) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1000,Z4528,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5657,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6448 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3324,(R (R Z7397 u16 16) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3654,(R Z7599 u94 94),(R Z166 u8 8)⟩,⟨(R u87 (R u72 Z1237 72) 87),Z4921,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨Z2044,(R Z5765 u102 102),Z2044,Z2044⟩,⟨(R Z2813 u23 23),(R Z6712 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u43 Z531 43),Z3862,(R Z7774 u94 94),(R u43 Z531 43)⟩,⟨Z1422,Z5044,Z1422,Z1422⟩,⟨(R u107 Z2235 107),Z5984,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2984 126),Z6871,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z813,Z4269,Z813,Z813⟩,⟨(R u87 Z1600 87),Z5360,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2456 u64 64),(R (R Z6292 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7334 u16 16) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z1022,Z4554,Z1022,Z1022⟩,⟨(R (R Z1782 u66 66) u102 102),Z5675,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2636,(R Z6498 u94 94),Z2636,Z2636⟩,⟨Z3384,(R Z7422 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u23 23),Z3710,(R Z7643 u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨Z1293,Z4947,Z1293,Z1293⟩,⟨(R Z2074 u8 8),(R Z5789 u102 102),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2844,Z6781,Z2844,Z2844⟩⟩,⟨⟨(R Z588 u16 16),Z3930,(R (R Z7796 u64 64) u94 94),(R Z588 u16 16)⟩,⟨Z1447,Z5247,Z1447,Z1447⟩,⟨(R u43 Z2251 43),(R Z6026 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),Z7131,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4471,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1616 87),Z5378,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2508 113),(R Z6346 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3246,(R Z7357 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z1083 87),Z4575,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1840,Z5699,Z1840,Z1840⟩,⟨Z2664,Z6554,Z2664,Z2664⟩,⟨Z3463,(R Z7455 u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3572,Z7507,(R u1 Z37 1)⟩,⟨(R u87 Z1183 87),(R Z4632 u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1886,(R Z5725 u102 102),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z6604,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 (R u70 Z394 70) 72),Z3765,Z7669,(R u72 (R u70 Z394 70) 72)⟩,⟨Z1365,Z5008,Z1365,Z1365⟩,⟨Z2176,Z5815,Z2176,Z2176⟩,⟨Z2879,Z6814,Z2879,Z2879⟩⟩,⟨⟨(R u109 Z660 109),Z4096,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5272,Z1477,Z1477⟩,⟨(R u45 Z2308 45),Z6214,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3089,(R Z7295 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z986,Z4500,Z986,Z986⟩,⟨Z1669,Z5403,Z1669,Z1669⟩,⟨(R u49 Z2530 49),Z6422,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u126 Z3306 126),(R Z7379 u16 16),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7573,(R u65 Z118 65)⟩,⟨(R u87 Z1200 87),Z4694,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1969 u6 6),Z5749,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2783 u86 86) u102 102),Z6658,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u78 Z486 78),Z3830,(R Z7736 u94 94),(R u78 Z486 78)⟩,⟨Z1404,Z5028,Z1404,Z1404⟩,⟨(R u43 Z2222 43),Z5854,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R Z6850 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z774,Z4220,Z774,Z774⟩,⟨Z1572,Z5299,Z1572,Z1572⟩,⟨(R u45 Z2330 45),(R Z6265 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7321 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z1004,Z4535,Z1004,Z1004⟩,⟨Z1731,Z5662,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6464,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3328,(R Z7402 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3674,(R Z7603 u94 94),(R u72 Z174 72)⟩,⟨(R u72 Z1247 72),Z4928,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2049,Z5770,Z2049,Z2049⟩,⟨Z2819,Z6758,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z548 107),Z3868,(R Z7779 u94 94),(R u107 Z548 107)⟩,⟨Z1432,Z5050,Z1432,Z1432⟩,⟨(R u107 Z2239 107),(R Z5996 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6875,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u78 (R u72 Z817 72) 78),Z4276,(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨Z1604,(R Z5365 u102 102),Z1604,Z1604⟩,⟨(R (R Z2460 u16 16) u64 64),Z6302,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7338 u16 16),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1027,(R Z4560 u102 102),Z1027,Z1027⟩,⟨(R u43 Z1793 43),(R Z5681 u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2647,Z6518,Z2647,Z2647⟩,⟨Z3413,Z7427,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u87 (R u72 Z332 72) 87),Z3718,Z7648,(R u87 (R u72 Z332 72) 87)⟩,⟨(R u90 Z1337 90),Z4991,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u72 Z2084 72),(R Z5793 u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2852,Z6786,Z2852,Z2852⟩⟩,⟨⟨Z608,Z4056,Z7805,Z608⟩,⟨(R u90 Z1451 90),Z5251,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2271 107),Z6118,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3042 107),Z7152,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z907 u26 26),Z4475,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1625,Z5383,Z1625,Z1625⟩,⟨(R u113 Z2513 113),Z6364,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3262,(R (R Z7362 u16 16) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R u22 Z1099 22),Z4588,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1849,Z5706,Z1849,Z1849⟩,⟨Z2668,(R Z6568 u64 64),Z2668,Z2668⟩,⟨Z3488,Z7463,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3582,Z7526,(R u1 Z44 1)⟩,⟨(R u87 Z1188 87),(R Z4648 u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1890,(R Z5731 u102 102),Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z6616,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z399 72),Z3793,Z7676,(R u72 Z399 72)⟩,⟨Z1381,Z5014,Z1381,Z1381⟩,⟨Z2201,(R Z5823 u102 102),Z2201,Z2201⟩,⟨Z2883,Z6823,Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4104,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1492,(R Z5277 u102 102),Z1492,Z1492⟩,⟨(R u45 Z2312 45),(R Z6234 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3100,(R Z7300 u16 16),Z3100,Z3100⟩⟩,⟨⟨Z992,Z4514,Z992,Z992⟩,⟨(R Z1673 u94 94),Z5408,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3310,(R Z7384 u16 16),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z139,Z3635,(R Z7577 u64 64),Z139⟩,⟨(R u22 Z1216 22),Z4706,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2015,Z5756,Z2015,Z2015⟩,⟨Z2792,Z6674,Z2792,Z2792⟩⟩,⟨⟨(R u78 Z498 78),Z3845,Z7742,(R u78 Z498 78)⟩,⟨Z1410,(R Z5032 u102 102),Z1410,Z1410⟩,⟨(R u107 Z2226 107),Z5863,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z6855 u64 64) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u78 (R u72 Z805 72) 78),Z4234,(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1578,Z5352,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6272 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7325 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1008,Z4539,Z1008,Z1008⟩,⟨Z1748,Z5666,Z1748,Z1748⟩,⟨(R u113 Z2603 113),Z6476,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,Z7413,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3682,Z7613,(R u72 Z185 72)⟩,⟨(R Z1276 u26 26),Z4936,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2054,Z5775,Z2054,Z2054⟩,⟨(R u87 Z2823 87),(R (R Z6770 u16 16) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z557 107),Z3882,(R Z7784 u94 94),(R u107 Z557 107)⟩,⟨(R Z1439 u26 26),Z5197,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2243 43),Z6005,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R Z7064 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z821 72),Z4288,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1608,Z5369,Z1608,Z1608⟩,⟨(R Z2484 u110 110),(R Z6316 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R Z3234 u64 64),(R (R Z7342 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1031,Z4566,Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R Z5686 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z6534 u94 94),Z2652,Z2652⟩,⟨Z3432,Z7431,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u87 (R u72 Z336 72) 87),Z3733,(R Z7654 u94 94),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u90 Z1347 90),Z4995,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u72 Z2094 72),Z5798,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2861 u64 64),(R Z6792 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z614,Z4076,Z7819,Z614⟩,⟨(R u90 Z1455 90),Z5255,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2275 107),(R Z6136 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3054,(R (R Z7179 u16 16) u94 94),Z3054,Z3054⟩⟩,⟨⟨(R Z957 u23 23),Z4479,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1636,Z5387,Z1636,Z1636⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u126 Z3293 126),(R (R Z7366 u16 16) u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u22 Z1106 22),Z4598,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1856,Z5711,Z1856,Z1856⟩,⟨Z2672,(R Z6578 u94 94),Z2672,Z2672⟩,⟨Z3498,Z7470,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,Z7480,(R u1 Z6 1)⟩,⟨(R u87 Z1176 87),Z4610,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1866,(R Z5717 u102 102),Z1866,Z1866⟩,⟨Z2677,(R Z6586 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3758,(R (R Z7659 u64 64) u94 94),(R u72 (R u70 Z382 70) 72)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5001,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5804,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2868,Z6801,Z2868,Z2868⟩⟩,⟨⟨(R u45 Z631 45),Z4082,Z7833,(R u45 Z631 45)⟩,⟨Z1464,Z5264,Z1464,Z1464⟩,⟨(R u45 Z2297 45),Z6182,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3074 u64 64),(R Z7229 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z4490,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5393 u102 102),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6404,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3299,(R Z7371 u16 16),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R Z7536 u94 94),(R u1 Z92 1)⟩,⟨(R u87 Z1193 87),Z4672,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R Z1939 u69 69) u102 102),Z5738,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2731,Z6636,Z2731,Z2731⟩⟩,⟨⟨Z455,Z3803,(R Z7684 u64 64),Z455⟩,⟨Z1386,Z5020,Z1386,Z1386⟩,⟨(R u43 Z2211 43),(R Z5831 u102 102),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2890,(R Z6839 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R Z747 u16 16),Z4120,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1514 u94 94),Z5282,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6246 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R (R Z7306 u16 16) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z997,Z4520,Z997,Z997⟩,⟨Z1678,Z5654,Z1678,Z1678⟩,⟨(R u113 Z2555 113),Z6442,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3320,(R Z7392 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3651,Z7594,(R Z162 u8 8)⟩,⟨(R u87 Z1234 87),Z4718,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2025,(R Z5762 u102 102),Z2025,Z2025⟩,⟨(R Z2810 u23 23),(R Z6700 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z522 43),Z3859,Z7763,(R u43 Z522 43)⟩,⟨Z1419,Z5041,Z1419,Z1419⟩,⟨(R u107 Z2232 107),Z5974,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2978 126),Z6865,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z810,Z4252,Z810,Z810⟩,⟨Z1588,Z5357,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6288 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3186 126),(R (R Z7331 u16 16) u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1018,Z4551,Z1018,Z1018⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z5672 u102 102),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2626,(R Z6490 u64 64),Z2626,Z2626⟩,⟨Z3357,Z7418,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z300,Z3696,Z7628,Z300⟩,⟨(R u90 Z1284 90),(R Z4944 u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2063,Z5782,Z2063,Z2063⟩,⟨Z2840,(R (R Z6778 u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨Z579,Z3906,(R Z7792 u94 94),Z579⟩,⟨Z1444,Z5204,Z1444,Z1444⟩,⟨(R u43 Z2248 43),Z6012,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),(R Z7098 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4312,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1613 87),Z5375,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),Z6334,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3239,(R Z7354 u16 16),Z3239,Z3239⟩⟩,⟨⟨Z1040,Z4572,Z1040,Z1040⟩,⟨(R u107 Z1830 107),Z5695,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2661,Z6548,Z2661,Z2661⟩,⟨Z3439,(R Z7452 u64 64),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,Z7489,(R u65 Z27 65)⟩,⟨(R u87 Z1180 87),(R Z4624 u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1879,Z5721,Z1879,Z1879⟩,⟨Z2681,(R Z6596 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3762,(R Z7666 u64 64),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1360,Z5005,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5810,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,Z6811,Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4090 u102 102),(R Z7839 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1471,(R Z5269 u102 102),Z1471,Z1471⟩,⟨(R u45 Z2301 45),(R Z6200 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),(R (R Z7264 u64 64) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z4497,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1660,Z5398,Z1660,Z1660⟩,⟨(R u49 Z2527 49),(R Z6416 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u126 Z3303 126),(R (R Z7376 u16 16) u64 64),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7570,(R u65 Z115 65)⟩,⟨(R u87 Z1197 87),Z4680,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1966 u6 6),Z5744,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u22 Z2750 22),(R Z6650 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3826,(R (R Z7704 u64 64) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1394,Z5024,Z1394,Z1394⟩,⟨(R u43 Z2216 43),Z5842,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2898 49),(R Z6847 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z767,Z4212,Z767,Z767⟩,⟨Z1518,(R Z5291 u102 102),Z1518,Z1518⟩,⟨(R u109 Z2326 109),(R (R Z6258 u16 16) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3124 45),(R Z7314 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z1001,Z4532,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5658,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),Z6456,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,Z7398,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3656,(R Z7600 u94 94),(R Z167 u8 8)⟩,⟨(R u72 Z1244 72),Z4925,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2046,(R Z5767 u102 102),Z2046,Z2046⟩,⟨Z2815,(R Z6739 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z542 107),Z3863,(R Z7776 u94 94),(R u107 Z542 107)⟩,⟨Z1423,Z5046,Z1423,Z1423⟩,⟨(R u107 Z2236 107),Z5990,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z6872,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u78 (R u72 Z814 72) 78),Z4271,(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨Z1601,Z5362,Z1601,Z1601⟩,⟨(R Z2457 u16 16),Z6296,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7335 u16 16),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1024,Z4555,Z1024,Z1024⟩,⟨Z1784,Z5676,Z1784,Z1784⟩,⟨Z2639,(R Z6500 u94 94),Z2639,Z2639⟩,⟨Z3385,Z7424,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z3712,Z7645,(R (R Z323 u8 8) u23 23)⟩,⟨Z1306,Z4948,Z1306,Z1306⟩,⟨Z2080,(R Z5790 u102 102),Z2080,Z2080⟩,⟨Z2846,Z6783,Z2846,Z2846⟩⟩,⟨⟨Z589,Z3962,Z7798,Z589⟩,⟨Z1448,Z5248,Z1448,Z1448⟩,⟨(R u43 Z2252 43),(R Z6028 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),(R Z7138 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4472,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,Z5379,Z1617,Z1617⟩,⟨(R u113 Z2509 113),(R Z6348 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3258,(R Z7358 u16 16),Z3258,Z3258⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z4576,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1841,Z5701,Z1841,Z1841⟩,⟨Z2665,Z6560,Z2665,Z2665⟩,⟨Z3464,(R Z7456 u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3575,Z7508,(R u1 Z38 1)⟩,⟨(R u87 Z1185 87),(R Z4636 u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1887,(R Z5726 u102 102),Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z6608,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3767,(R Z7672 u64 64),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1368,Z5011,Z1368,Z1368⟩,⟨Z2177,(R Z5817 u102 102),Z2177,Z2177⟩,⟨Z2880,Z6819,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z698 78),Z4098,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1483,Z5273,Z1483,Z1483⟩,⟨(R u45 Z2309 45),Z6218,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3093,(R Z7297 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z989,Z4502,Z989,Z989⟩,⟨Z1670,Z5404,Z1670,Z1670⟩,⟨(R u49 Z2531 49),Z6424,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3307,(R Z7380 u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7574,(R u65 Z126 65)⟩,⟨Z1201,Z4696,Z1201,Z1201⟩,⟨Z1996,(R Z5753 u102 102),Z1996,Z1996⟩,⟨Z2787,Z6664,Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3831,(R Z7737 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1407,(R Z5029 u102 102),Z1407,Z1407⟩,⟨(R u43 Z2223 43),Z5856,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R Z6851 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z775,(R Z4224 u102 102),Z775,Z775⟩,⟨Z1573,Z5303,Z1573,Z1573⟩,⟨(R u45 Z2331 45),(R Z6266 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7322 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z1005,Z4536,Z1005,Z1005⟩,⟨Z1742,Z5663,Z1742,Z1742⟩,⟨(R u49 Z2587 49),Z6468,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3333,Z7406,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z176,Z3675,(R (R Z7604 u64 64) u94 94),Z176⟩,⟨Z1254,Z4930,Z1254,Z1254⟩,⟨Z2050,Z5771,Z2050,Z2050⟩,⟨(R u87 Z2820 87),(R Z6764 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z551 107),Z3875,(R (R Z7781 u64 64) u94 94),(R u107 Z551 107)⟩,⟨Z1433,Z5051,Z1433,Z1433⟩,⟨(R u107 Z2240 107),Z6000,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z6877 u64 64),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u78 (R u72 Z818 72) 78),Z4278,(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨Z1605,Z5366,Z1605,Z1605⟩,⟨Z2481,Z6304,Z2481,Z2481⟩,⟨Z3211,(R Z7339 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z1028,Z4561,Z1028,Z1028⟩,⟨(R u43 Z1801 43),(R Z5682 u102 102),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2648,Z6526,Z2648,Z2648⟩,⟨Z3417,Z7428,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3719,(R Z7651 u64 64),(R u72 Z333 72)⟩,⟨(R u90 Z1341 90),Z4992,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u72 Z2085 72),(R Z5795 u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2853,Z6787,Z2853,Z2853⟩⟩,⟨⟨Z611,Z4058,(R Z7811 u64 64),Z611⟩,⟨(R u90 Z1452 90),Z5252,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2272 107),Z6120,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3044 107),Z7158,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u90 Z924 90),Z4476,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1626,Z5384,Z1626,Z1626⟩,⟨(R u113 Z2514 113),(R Z6366 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,(R (R Z7363 u16 16) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u22 Z1100 22),(R Z4592 u102 102),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1850,Z5708,Z1850,Z1850⟩,⟨Z2669,(R Z6572 u94 94),Z2669,Z2669⟩,⟨Z3489,Z7464,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3585,(R Z7530 u64 64),(R u1 Z45 1)⟩,⟨(R u87 Z1189 87),Z4652,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z1892 45),Z5732,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z6629,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z404 72),Z3794,(R Z7677 u64 64),(R u72 Z404 72)⟩,⟨Z1382,Z5015,Z1382,Z1382⟩,⟨(R Z2202 u110 110),(R Z5824 u102 102),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2884,Z6824,Z2884,Z2884⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4106,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1503,Z5278,Z1503,Z1503⟩,⟨(R u109 Z2318 109),(R Z6236 u16 16),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3101,(R Z7301 u16 16),Z3101,Z3101⟩⟩,⟨⟨Z993,Z4516,Z993,Z993⟩,⟨(R Z1674 u94 94),Z5409,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3315,(R (R Z7387 u16 16) u64 64),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z7584,Z141⟩,⟨Z1219,Z4707,Z1219,Z1219⟩,⟨Z2017,Z5757,Z2017,Z2017⟩,⟨Z2793,Z6682,Z2793,Z2793⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3847,Z7743,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1411,(R Z5035 u102 102),Z1411,Z1411⟩,⟨(R u107 Z2227 107),Z5865,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6857,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u78 Z806 78),Z4236,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1579,Z5353,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6276 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3147 109),(R Z7326 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1009,Z4540,Z1009,Z1009⟩,⟨Z1749,Z5667,Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z6478,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3351,(R Z7414 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3683,Z7614,(R u72 Z186 72)⟩,⟨(R Z1278 u26 26),Z4940,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2055,Z5776,Z2055,Z2055⟩,⟨(R u87 Z2828 87),(R Z6771 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z558 107),Z3883,(R (R Z7786 u64 64) u94 94),(R u107 Z558 107)⟩,⟨(R u90 Z1440 90),Z5198,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2244 43),Z6006,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3007 43),Z7069,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z822,Z4294,Z822,Z822⟩,⟨(R u87 Z1609 87),Z5370,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2485 u110 110),Z6320,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R Z3235 u64 64),(R (R Z7344 u16 16) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1033,Z4568,Z1033,Z1033⟩,⟨(R u107 Z1818 107),Z5687,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,(R Z6536 u94 94),Z2653,Z2653⟩,⟨Z3433,(R Z7433 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u87 Z343 87),Z3735,(R Z7655 u94 94),(R u87 Z343 87)⟩,⟨(R u90 Z1348 90),Z4996,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u72 Z2095 72),Z5799,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2864 u64 64),Z6794,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z615,Z4077,Z7820,Z615⟩,⟨Z1456,Z5257,Z1456,Z1456⟩,⟨(R u107 Z2276 107),Z6156,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3056,(R Z7184 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R Z958 u23 23),Z4480,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1647 u64 64),Z5389,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2518 113),Z6394,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u126 Z3294 126),(R (R Z7367 u16 16) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u22 Z1108 22),Z4600,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1858,Z5712,Z1858,Z1858⟩,⟨Z2673,(R Z6580 u94 94),Z2673,Z2673⟩,⟨Z3500,(R Z7473 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R Z7482 u64 64),(R u1 Z9 1)⟩,⟨(R u87 Z1177 87),Z4612,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1867,Z5718,Z1867,Z1867⟩,⟨Z2678,(R Z6588 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3759,Z7661,(R u72 (R u70 Z383 70) 72)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5002,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5806,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,(R Z6805 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z633 45),Z4084,Z7834,(R u45 Z633 45)⟩,⟨Z1466,Z5265,Z1466,Z1466⟩,⟨(R u45 Z2298 45),Z6184,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3075 u64 64),Z7234,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),Z4492,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1657,(R Z5394 u102 102),Z1657,Z1657⟩,⟨(R u49 Z2524 49),Z6406,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3300,(R Z7372 u16 16),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3601,(R (R Z7538 u64 64) u94 94),(R u1 Z100 1)⟩,⟨(R u87 Z1194 87),Z4674,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1955,Z5739,Z1955,Z1955⟩,⟨Z2734,Z6638,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3818,(R Z7686 u64 64),Z459⟩,⟨Z1387,(R Z5021 u102 102),Z1387,Z1387⟩,⟨(R u43 Z2212 43),(R Z5832 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2891,Z6840,Z2891,Z2891⟩⟩,⟨⟨(R Z748 u16 16),Z4192,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1515 u94 94),Z5284,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6248 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),(R Z7307 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z998,(R Z4522 u102 102),Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5655 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),Z6444,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,(R Z7393 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3652,(R Z7597 u94 94),(R Z164 u8 8)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z4720,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z2038,(R Z5763 u102 102),Z2038,Z2038⟩,⟨(R Z2811 u23 23),(R Z6708 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u43 Z525 43),Z3860,(R Z7769 u94 94),(R u43 Z525 43)⟩,⟨Z1420,Z5042,Z1420,Z1420⟩,⟨(R u107 Z2233 107),Z5976,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6869,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u72 Z811 72),Z4266,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1591,Z5358,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3189 126),(R Z7332 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1019,Z4552,Z1019,Z1019⟩,⟨(R (R Z1780 u66 66) u102 102),Z5673,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2628,(R Z6492 u64 64),Z2628,Z2628⟩,⟨Z3359,Z7419,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z315,Z3707,(R Z7629 u64 64),Z315⟩,⟨(R u90 Z1286 90),Z4945,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2066,Z5783,Z2066,Z2066⟩,⟨Z2841,Z6779,Z2841,Z2841⟩⟩,⟨⟨(R Z586 u16 16),Z3910,(R (R Z7793 u64 64) u94 94),(R Z586 u16 16)⟩,⟨Z1445,Z5205,Z1445,Z1445⟩,⟨(R u43 Z2249 43),Z6014,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3028 107),(R Z7109 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4469,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1614,Z5376,Z1614,Z1614⟩,⟨(R u113 Z2506 113),Z6336,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3242,(R Z7355 u16 16),Z3242,Z3242⟩⟩,⟨⟨Z1041,Z4573,Z1041,Z1041⟩,⟨Z1833,Z5697,Z1833,Z1833⟩,⟨Z2662,Z6550,Z2662,Z2662⟩,⟨Z3460,(R Z7453 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3555,(R Z7492 u94 94),(R u65 Z32 65)⟩,⟨(R u87 Z1181 87),(R Z4626 u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1884,Z5722,Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3763,Z7667,(R u72 (R u70 Z392 70) 72)⟩,⟨Z1361,Z5006,Z1361,Z1361⟩,⟨Z2155,Z5811,Z2155,Z2155⟩,⟨Z2877,Z6812,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4092 u102 102),(R Z7841 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1472,Z5270,Z1472,Z1472⟩,⟨(R u45 Z2306 45),Z6206,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3083,Z7279,Z3083,Z3083⟩⟩,⟨⟨(R u87 Z980 87),Z4498,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1661,Z5399,Z1661,Z1661⟩,⟨(R u49 Z2528 49),Z6418,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u126 Z3304 126),(R Z7377 u16 16),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,Z7571,(R u65 Z116 65)⟩,⟨(R u87 Z1198 87),Z4684,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1967 u6 6),Z5746,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 Z2762 126),Z6654,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3828,Z7708,(R (R Z484 u14 14) u26 26)⟩,⟨Z1397,Z5025,Z1397,Z1397⟩,⟨(R u43 Z2219 43),Z5843,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u49 Z2902 49),(R Z6848 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z772,Z4216,Z772,Z772⟩,⟨(R u22 Z1521 22),Z5292,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2327 109),(R (R Z6260 u16 16) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3125 45),(R Z7316 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z1002,Z4533,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5659,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6458 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3326,Z7399,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3671,(R Z7601 u94 94),(R u72 Z172 72)⟩,⟨Z1245,Z4926,Z1245,Z1245⟩,⟨Z2047,Z5768,Z2047,Z2047⟩,⟨(R u87 Z2817 87),Z6741,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z545 107),Z3864,(R Z7777 u94 94),(R u107 Z545 107)⟩,⟨Z1430,Z5047,Z1430,Z1430⟩,⟨(R u107 Z2237 107),Z5992,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2987 90),(R Z6873 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z815 78),Z4272,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1602,Z5363,Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),Z6298,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7336 u16 16),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1025,Z4556,Z1025,Z1025⟩,⟨(R u43 Z1789 43),Z5677,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,Z6513,Z2645,Z2645⟩,⟨Z3388,(R Z7425 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u23 23),Z3715,Z7646,(R (R Z325 u8 8) u23 23)⟩,⟨(R u90 Z1335 90),Z4949,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2081,(R Z5791 u102 102),Z2081,Z2081⟩,⟨Z2847,(R Z6784 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R Z590 u16 16),Z3970,(R Z7802 u64 64),(R Z590 u16 16)⟩,⟨Z1449,Z5249,Z1449,Z1449⟩,⟨(R u107 Z2269 107),(R Z6108 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),(R Z7141 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4473,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1618 87),Z5381,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3260,(R Z7360 u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u22 Z1096 22),Z4580,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1843,Z5702,Z1843,Z1843⟩,⟨Z2666,Z6562,Z2666,Z2666⟩,⟨Z3465,(R Z7457 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3578,(R Z7511 u64 64),(R u1 Z39 1)⟩,⟨(R u87 Z1186 87),(R Z4640 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1888,(R Z5727 u102 102),Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z6609,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z396 72),Z3773,Z7673,(R u72 Z396 72)⟩,⟨Z1369,Z5012,Z1369,Z1369⟩,⟨Z2178,(R Z5818 u102 102),Z2178,Z2178⟩,⟨Z2881,(R Z6820 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4100,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1489,Z5274,Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R Z6230 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3096,(R (R Z7298 u16 16) u94 94),Z3096,Z3096⟩⟩,⟨⟨Z990,Z4504,Z990,Z990⟩,⟨Z1671,Z5405,Z1671,Z1671⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3308,(R (R Z7382 u16 16) u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z7575,(R u65 Z128 65)⟩,⟨(R u22 Z1212 22),Z4700,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2006,Z5754,Z2006,Z2006⟩,⟨Z2789,Z6668,Z2789,Z2789⟩⟩,⟨⟨(R u78 Z492 78),Z3842,(R Z7738 u94 94),(R u78 Z492 78)⟩,⟨Z1408,(R Z5030 u102 102),Z1408,Z1408⟩,⟨(R u43 Z2224 43),Z5857,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,(R Z6852 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z776,Z4228,Z776,Z776⟩,⟨Z1575,Z5307,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z6268 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7323 u16 16) u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z1006,Z4537,Z1006,Z1006⟩,⟨Z1743,(R Z5664 u102 102),Z1743,Z1743⟩,⟨(R u49 Z2588 49),Z6470,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3335,(R Z7410 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z177,Z3677,Z7608,Z177⟩,⟨Z1267,Z4931,Z1267,Z1267⟩,⟨Z2051,Z5773,Z2051,Z2051⟩,⟨Z2821,(R Z6766 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z554 107),Z3880,(R Z7782 u94 94),(R u107 Z554 107)⟩,⟨(R Z1434 u26 26),Z5053,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2241 107),Z6002,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R Z7055 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z819 78),Z4280,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1606 87),Z5367,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2482 u110 110),Z6312,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3222,(R Z7340 u16 16),Z3222,Z3222⟩⟩,⟨⟨Z1029,Z4562,Z1029,Z1029⟩,⟨(R u43 Z1802 43),(R Z5683 u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2650,(R Z6530 u64 64),Z2650,Z2650⟩,⟨Z3418,Z7429,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u87 (R u72 Z334 72) 87),Z3721,(R Z7652 u94 94),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u90 Z1342 90),Z4993,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2092,Z5796,Z2092,Z2092⟩,⟨Z2856,Z6788,Z2856,Z2856⟩⟩,⟨⟨Z612,Z4060,(R Z7816 u64 64),Z612⟩,⟨(R u90 Z1453 90),Z5253,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2273 107),Z6124,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3047,(R Z7175 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4477,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1627,Z5385,Z1627,Z1627⟩,⟨(R u113 Z2515 113),(R Z6368 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u126 Z3291 126),(R (R Z7364 u16 16) u94 94),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u22 Z1102 22),Z4594,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1851,(R Z5709 u102 102),Z1851,Z1851⟩,⟨Z2670,(R Z6574 u94 94),Z2670,Z2670⟩,⟨Z3495,Z7468,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3589,(R Z7532 u94 94),Z88⟩,⟨(R u87 Z1190 87),Z4656,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z1898 45),Z5733,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),Z6630,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3795,Z7678,(R u1 Z414 1)⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨(R Z2203 u110 110),(R Z5825 u102 102),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2886,Z6825,Z2886,Z2886⟩⟩,⟨⟨Z724,Z4108,Z724,Z724⟩,⟨Z1509,Z5279,Z1509,Z1509⟩,⟨(R u109 Z2319 109),(R Z6240 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3102,(R Z7302 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z994,Z4517,Z994,Z994⟩,⟨(R Z1675 u94 94),Z5411,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,(R Z7388 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z150,Z3639,(R Z7588 u94 94),Z150⟩,⟨(R (R Z1226 u8 8) u23 23),Z4708,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2018,Z5758,Z2018,Z2018⟩,⟨Z2795,(R Z6685 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z512,Z3848,Z7748,Z512⟩,⟨Z1412,Z5036,Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z5870,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6858,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u78 Z807 78),Z4238,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1582,Z5354,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),(R Z7327 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1014,Z4544,Z1014,Z1014⟩,⟨Z1754,Z5668,Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z6480,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,Z7415,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z187,Z3684,Z7618,Z187⟩,⟨(R Z1279 u26 26),Z4941,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2057,Z5778,Z2057,Z2057⟩,⟨(R u87 Z2831 87),(R Z6773 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z559,Z3884,(R Z7787 u94 94),Z559⟩,⟨(R u90 Z1441 90),Z5199,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2245 43),Z6007,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),(R Z7073 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u72 Z823 72),Z4296,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1610,Z5372,Z1610,Z1610⟩,⟨(R u49 Z2490 49),Z6326,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3236 u64 64),(R Z7345 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1036,Z4569,Z1036,Z1036⟩,⟨(R u107 Z1819 107),Z5688,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2654,Z6540,Z2654,Z2654⟩,⟨Z3434,(R Z7444 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u87 Z346 87),Z3737,(R Z7656 u94 94),(R u87 Z346 87)⟩,⟨(R u90 Z1349 90),Z4997,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2096 u102 102),Z5801,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2865 u64 64),Z6796,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z616,Z4078,(R Z7822 u64 64),Z616⟩,⟨Z1457,Z5258,Z1457,Z1457⟩,⟨(R u107 Z2277 107),(R Z6168 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3061,Z7215,Z3061,Z3061⟩⟩,⟨⟨(R Z959 u23 23),(R Z4482 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5390 u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6398 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3295,(R (R Z7368 u16 16) u94 94),Z3295,Z3295⟩⟩,⟨⟨(R u22 Z1110 22),Z4602,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1859,Z5713,Z1859,Z1859⟩,⟨Z2674,(R Z6581 u94 94),Z2674,Z2674⟩,⟨Z3503,Z7474,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35665 ok35665)
