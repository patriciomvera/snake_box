import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32660 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206093) (lf 16376746007560) (lf 3589)) (node (lf 10280714512909316) (lf 13424770706476) (lf 8177093236006972) (lf 10280714512909316)) (node (lf 49641133) (lf 8952244107526168) (lf 49641133) (lf 49641133)) (node (lf 130783) (lf 23373840430) (lf 130783) (lf 130783))) (node (node (lf 4757210232804084740) (lf 214327) (lf 6626363069977612) (lf 4757210232804084740)) (node (lf 5372024290913567754) (lf 17068651507770) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 101959) (lf 17479744648220) (lf 101959) (lf 101959)) (node (lf 64872167) (lf 12806270252086) (lf 64872167) (lf 64872167))) (node (node (lf 14177456166022) (lf 207203) (lf 11429486808100) (lf 14177456166022)) (node (lf 14911036943) (lf 12528165338128) (lf 14911036943) (lf 14911036943)) (node (lf 32132931271) (lf 7049677465744414) (lf 32132931271) (lf 32132931271)) (node (lf 62772911) (lf 8951425916250184) (lf 62772911) (lf 62772911))) (node (node (lf 21649239689) (lf 26212317208) (lf 16799269709932) (lf 21649239689)) (node (lf 12806297306258) (lf 33317492752) (lf 12806297306258) (lf 12806297306258)) (node (lf 102039) (lf 7893279647489068) (lf 102039) (lf 102039)) (node (lf 65399529) (lf 29977296946) (lf 65399529) (lf 65399529)))) (node (node (node (lf 83595) (lf 213273) (lf 6909074462504968) (lf 83595)) (node (lf 31050257063) (lf 13424771230766) (lf 31050257063) (lf 31050257063)) (node (lf 17062196783) (lf 12804386476060) (lf 17062196783) (lf 17062196783)) (node (lf 6381115388755739682) (lf 8951422426589230) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 3938827) (lf 202053) (lf 8386818638116876) (lf 3938827)) (node (lf 14642600491) (lf 17069305270339) (lf 14642600491) (lf 14642600491)) (node (lf 14114132489) (lf 33317492764) (lf 14114132489) (lf 14114132489)) (node (lf 61197993) (lf 8951011183467574) (lf 61197993) (lf 61197993))) (node (node (lf 9575653213215756) (lf 205711) (lf 13079022697510) (lf 9575653213215756)) (node (lf 23802498703) (lf 11980286482448) (lf 23802498703) (lf 23802498703)) (node (lf 13040393745) (lf 8739901728136222) (lf 13040393745) (lf 13040393745)) (node (lf 62759601) (lf 9639002118152) (lf 62759601) (lf 62759601))) (node (node (lf 15482395) (lf 26213891100) (lf 7331290688813092) (lf 15482395)) (node (lf 64843431) (lf 6062590089247768) (lf 64843431) (lf 64843431)) (node (lf 65385173) (lf 7893829403307052) (lf 65385173) (lf 65385173)) (node (lf 65922747) (lf 14523476500522) (lf 65922747) (lf 65922747)))) (node (node (node (lf 37032581) (lf 198949) (lf 6202226456402956) (lf 37032581)) (node (lf 14105727525) (lf 52512328) (lf 14105727525) (lf 14105727525)) (node (lf 13150432353438) (lf 13767268129820) (lf 13150432353438) (lf 13150432353438)) (node (lf 28627557) (lf 28502960186) (lf 28627557) (lf 28627557))) (node (node (lf 10346568203) (lf 221517) (lf 16239308625934) (lf 10346568203)) (node (lf 14645746189) (lf 17070935568468) (lf 14645746189) (lf 14645746189)) (node (lf 31329718921) (lf 11840976345118) (lf 31329718921) (lf 31329718921)) (node (lf 62773995) (lf 17479744657466) (lf 62773995) (lf 62773995))) (node (node (lf 11416121877) (lf 210303) (lf 12942925920304) (lf 11416121877)) (node (lf 8385998717799566) (lf 17478134029328) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 42515) (lf 44079144) (lf 42515) (lf 42515)) (node (lf 125557) (lf 14521858017292) (lf 125557) (lf 125557))) (node (node (lf 10069198377858070) (lf 30115938332) (lf 8175715893671974) (lf 10069198377858070)) (node (lf 8471737907) (lf 7471064494922776) (lf 8471737907) (lf 8471737907)) (node (lf 38427) (lf 7895066353897516) (lf 38427) (lf 38427)) (node (lf 33349183) (lf 16247776401468) (lf 33349183) (lf 33349183)))) (node (node (node (lf 37556871) (lf 207147) (lf 14315162738700) (lf 37556871)) (node (lf 31319216805) (lf 13770115551286) (lf 31319216805) (lf 31319216805)) (node (lf 100933) (lf 66649116) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 54041676) (lf 62245541) (lf 62245541))) (node (node (lf 10607664651) (lf 217431) (lf 11428946791444) (lf 10607664651)) (node (lf 31859235493) (lf 22559078416) (lf 31859235493) (lf 31859235493)) (node (lf 14651005509) (lf 41451550) (lf 14651005509) (lf 14651005509)) (node (lf 121579) (lf 33317492800) (lf 121579) (lf 121579))) (node (node (lf 14430743) (lf 83472) (lf 15968193531964) (lf 14430743)) (node (lf 10699422554935312) (lf 24981304336) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 61017) (lf 7472853348814888) (lf 61017) (lf 61017)) (node (lf 33353271) (lf 16246153205772) (lf 33353271) (lf 33353271))) (node (node (lf 42286232) (lf 15419376713758) (lf 6697973597108272) (lf 42286232)) (node (lf 33738815147) (lf 8949632767390744) (lf 33738815147) (lf 33738815147)) (node (lf 113245) (lf 8953896059334700) (lf 113245) (lf 113245)) (node (lf 201607) (lf 6624438387743752) (lf 201607) (lf 201607))))) (node (node (node (node (lf 9739) (lf 211217) (lf 6626087655197704) (lf 9739)) (node (lf 15691170269858) (lf 26217584684) (lf 8389848737566780) (lf 15691170269858)) (node (lf 8740697647) (lf 11978407427100) (lf 8740697647) (lf 8740697647)) (node (lf 30257029793) (lf 17065815605294) (lf 30257029793) (lf 30257029793))) (node (node (lf 4758337233298133508) (lf 198973) (lf 6626775386841100) (lf 4758337233298133508)) (node (lf 31587130027) (lf 42768448) (lf 31587130027) (lf 31587130027)) (node (lf 54366919) (lf 28476211228) (lf 54366919) (lf 54366919)) (node (lf 60657319) (lf 8949636793922614) (lf 60657319) (lf 60657319))) (node (node (lf 7259959083209862) (lf 202089) (lf 12941315307556) (lf 7259959083209862)) (node (lf 8468059663) (lf 17063668104208) (lf 8468059663) (lf 8468059663)) (node (lf 32132402831) (lf 13765120655390) (lf 32132402831) (lf 32132402831)) (node (lf 66969295) (lf 17070110579788) (lf 66969295) (lf 66969295))) (node (node (lf 42283669) (lf 51195928) (lf 6626366291203108) (lf 42283669)) (node (lf 93751) (lf 17482429013008) (lf 93751) (lf 93751)) (node (lf 25473621) (lf 25009615916) (lf 25473621) (lf 25473621)) (node (lf 128635) (lf 31730778220) (lf 128635) (lf 128635)))) (node (node (node (lf 6836920372497540) (lf 211229) (lf 8386818101245960) (lf 6836920372497540)) (node (lf 8104935923207842) (lf 15416559452206) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062194719) (lf 14591099686940) (lf 17062194719) (lf 17062194719)) (node (lf 117443) (lf 25012237366) (lf 117443) (lf 117443))) (node (node (lf 37558923) (lf 206151) (lf 7331837223405580) (lf 37558923)) (node (lf 8199099917) (lf 28496930892) (lf 8199099917) (lf 8199099917)) (node (lf 28104298181) (lf 17070915889180) (lf 28104298181) (lf 28104298181)) (node (lf 61196969) (lf 8741141899952182) (lf 61196969) (lf 61196969))) (node (node (lf 6040083) (lf 202101) (lf 16377557605414) (lf 6040083)) (node (lf 25681548967) (lf 13766999693328) (lf 25681548967) (lf 25681548967)) (node (lf 13040390673) (lf 8951420279105566) (lf 13040390673) (lf 13040390673)) (node (lf 61186737) (lf 12112906444808) (lf 61186737) (lf 61186737))) (node (node (lf 49100435) (lf 99868) (lf 8597928093448228) (lf 49100435)) (node (lf 8668436843023510) (lf 7470652178059288) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59093657) (lf 12804928074796) (lf 59093657) (lf 59093657)) (node (lf 64346813) (lf 15349720840234) (lf 64346813) (lf 64346813)))) (node (node (node (lf 39131781) (lf 207141) (lf 6202638773266444) (lf 39131781)) (node (lf 23800925861) (lf 55674452) (lf 23800925861) (lf 23800925861)) (node (lf 17480430476446) (lf 15416541862940) (lf 17480430476446) (lf 17480430476446)) (node (lf 30726757) (lf 52465728) (lf 30726757) (lf 30726757))) (node (node (lf 10346576397) (lf 216399) (lf 6626088460504078) (lf 10346576397)) (node (lf 31856089771) (lf 17484854656096) (lf 31856089771) (lf 31856089771)) (node (lf 8177644761352328) (lf 8737565265909790) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65920747) (lf 7895892866672698) (lf 65920747) (lf 65920747))) (node (node (lf 9716662896962052) (lf 203137) (lf 15966582919216) (lf 9716662896962052)) (node (lf 90673) (lf 52465680) (lf 90673) (lf 90673)) (node (lf 108179) (lf 34135407656) (lf 108179) (lf 108179)) (node (lf 65399539) (lf 14523468636172) (lf 65399539) (lf 65399539))) (node (node (lf 25677872795) (lf 11841668929566) (lf 6626779413372970) (lf 25677872795)) (node (lf 8471209515) (lf 25004373016) (lf 8471209515) (lf 8471209515)) (node (lf 113363) (lf 15416273442860) (lf 113363) (lf 113363)) (node (lf 17557085600958) (lf 5990982246471688) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 43851399) (lf 216367) (lf 16789063919628) (lf 43851399)) (node (lf 46486153) (lf 15417633194038) (lf 46486153) (lf 46486153)) (node (lf 13578312261) (lf 24447577116) (lf 13578312261) (lf 13578312261)) (node (lf 118375) (lf 66649164) (lf 118375) (lf 118375))) (node (node (lf 10611335695) (lf 215387) (lf 12940775290900) (lf 10611335695)) (node (lf 8315629705185420) (lf 24979716112) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14649952781) (lf 28495620126) (lf 14649952781) (lf 14649952781)) (node (lf 121517) (lf 17482429013056) (lf 121517) (lf 121517))) (node (node (lf 40185479) (lf 26221245456) (lf 13494560786494) (lf 40185479)) (node (lf 46489261) (lf 17479744648208) (lf 46489261) (lf 46489261)) (node (lf 36375) (lf 17065010305064) (lf 36375) (lf 36375)) (node (lf 65400503) (lf 12113708605454) (lf 65400503) (lf 65400503))) (node (node (lf 58802840) (lf 17068644167710) (lf 8316454725253168) (lf 58802840)) (node (lf 8809175004828826) (lf 17062862815256) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 24422989) (lf 28499814446) (lf 24422989) (lf 24422989)) (node (lf 206083) (lf 11015016163336) (lf 206083) (lf 206083))))) (node (node (node (node (lf 75397) (lf 218385) (lf 6626362533106696) (lf 75397)) (node (lf 85543) (lf 15419380383788) (lf 85543) (lf 85543)) (node (lf 8740695583) (lf 21223193628) (lf 8740695583) (lf 8740695583)) (node (lf 15491736379552) (lf 7895066622332974) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 27022135941) (lf 213313) (lf 8174887770284044) (lf 27022135941)) (node (lf 8245948290520738) (lf 30115938368) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 54365831) (lf 26863505436) (lf 54365831) (lf 54365831)) (node (lf 12674634408839240) (lf 7261748993757238) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 6581132809) (lf 199021) (lf 15964972306468) (lf 6581132809)) (node (lf 14910508559) (lf 22565376016) (lf 14910508559) (lf 14910508559)) (node (lf 8389164252630158) (lf 17063668121630) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288291503) (lf 8740320487450702) (lf 34288291503) (lf 34288291503))) (node (node (lf 56967833) (lf 13770107686936) (lf 8315216164049956) (lf 56967833)) (node (lf 10915272581729302) (lf 11565283686424) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25473609) (lf 27693980716) (lf 25473609) (lf 25473609)) (node (lf 32298555) (lf 32807665780) (lf 32298555) (lf 32298555)))) (node (node (node (lf 9703941) (lf 218397) (lf 8176261622958088) (lf 9703941)) (node (lf 86569) (lf 17478143769646) (lf 86569) (lf 86569)) (node (lf 34275686071) (lf 45111324) (lf 34275686071) (lf 34275686071)) (node (lf 118467) (lf 28501911606) (lf 118467) (lf 118467))) (node (node (lf 40705675) (lf 214345) (lf 11291506264078) (lf 40705675)) (node (lf 6588484109) (lf 33337176140) (lf 6588484109) (lf 6588484109)) (node (lf 31325523593) (lf 22590017566) (lf 31325523593) (lf 31325523593)) (node (lf 61182633) (lf 13768879804474) (lf 61182633) (lf 61182633))) (node (node (lf 4938833749578622995) (lf 203659) (lf 12942120613930) (lf 4938833749578622995)) (node (lf 32128196267) (lf 15416273426448) (lf 32128196267) (lf 32128196267)) (node (lf 30253883081) (lf 23129511976) (lf 30253883081) (lf 30253883081)) (node (lf 32005791920) (lf 14526151952392) (lf 32005791920) (lf 32005791920))) (node (node (lf 8194894349) (lf 42762268) (lf 6204154091426854) (lf 8194894349)) (node (lf 65360537) (lf 7048714587756568) (lf 65360537) (lf 65360537)) (node (lf 8741146621743256) (lf 8738529217639468) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 33618516156) (lf 15971283161130) (lf 33618516156) (lf 33618516156)))) (node (node (node (lf 51718789) (lf 202023) (lf 8384069859026956) (lf 51718789)) (node (lf 46486183) (lf 58820192) (lf 46486183) (lf 46486183)) (node (lf 17070641) (lf 48788508) (lf 17070641) (lf 17070641)) (node (lf 30722597) (lf 58769472) (lf 30722597) (lf 30722597))) (node (node (lf 4830535840238408708) (lf 206161) (lf 6697969033705486) (lf 4830535840238408708)) (node (lf 25412589197) (lf 20408446992) (lf 25412589197) (lf 25412589197)) (node (lf 20748875) (lf 6556271619103774) (lf 20748875) (lf 20748875)) (node (lf 61707947) (lf 8953897938382906) (lf 61707947) (lf 61707947))) (node (node (lf 14588969297028) (lf 42743824) (lf 13080633310258) (lf 14588969297028)) (node (lf 6589010449) (lf 58769424) (lf 6589010449) (lf 6589010449)) (node (lf 6128138514200037396) (lf 13766462832680) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65399509) (lf 13075512851468) (lf 65399509) (lf 65399509))) (node (node (lf 25677346447) (lf 42810398) (lf 6697972791801898) (lf 25677346447)) (node (lf 25685227187) (lf 27688737816) (lf 25685227187) (lf 25685227187)) (node (lf 128735) (lf 7895478670761004) (lf 128735) (lf 128735)) (node (lf 33354337) (lf 6694669693491208) (lf 33354337) (lf 33354337)))) (node (node (node (lf 6977933276680327) (lf 203057) (lf 6696319497816076) (lf 6977933276680327)) (node (lf 8174891678910600) (lf 25007259706) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5840189336935760900) (lf 17479207775260) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 34145369166) (lf 27577895) (lf 27577895))) (node (node (lf 4866634042318787590) (lf 213345) (lf 16239310198804) (lf 4866634042318787590)) (node (lf 89647) (lf 27669313552) (lf 89647) (lf 89647)) (node (lf 106063) (lf 6556821374921758) (lf 106063) (lf 106063)) (node (lf 17074802255) (lf 14595394672712) (lf 17074802255) (lf 17074802255))) (node (node (lf 48053911) (lf 51157008) (lf 16244145182788) (lf 48053911)) (node (lf 91699) (lf 30089969680) (lf 91699) (lf 91699)) (node (lf 114393) (lf 8951009304419368) (lf 114393) (lf 114393)) (node (lf 66973367) (lf 14525081352212) (lf 66973367) (lf 66973367))) (node (node (lf 26147) (lf 26216529960) (lf 7331431348993084) (lf 26147)) (node (lf 8740173357) (lf 17062862821400) (lf 8740173357) (lf 8740173357)) (node (lf 115421) (lf 6556823522405422) (lf 115421) (lf 115421)) (node (lf 215971) (lf 11703821554696) (lf 215971) (lf 215971))))) (node (node (node (node (lf 75399) (lf 202005) (lf 6626774849970184) (lf 75399)) (node (lf 5299825134215644166) (lf 17480964701228) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062723103) (lf 14589757504540) (lf 17062723103) (lf 17062723103)) (node (lf 54887) (lf 7895478939196462) (lf 54887) (lf 54887))) (node (node (lf 13766479907972) (lf 220481) (lf 6909074999375884) (lf 13766479907972)) (node (lf 88621) (lf 14183106911304) (lf 88621) (lf 88621)) (node (lf 11966648901) (lf 17481623703580) (lf 11966648901) (lf 11966648901)) (node (lf 12674634408824872) (lf 14592978753590) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 10876099081) (lf 209261) (lf 11704633152550) (lf 10876099081)) (node (lf 25682075307) (lf 14591099686928) (lf 25682075307) (lf 25682075307)) (node (lf 13040393805) (lf 8950595645378590) (lf 13040393805) (lf 13040393805)) (node (lf 62773969) (lf 8952252160589908) (lf 62773969) (lf 62773969))) (node (node (lf 8141339) (lf 15419375140888) (lf 8315628480913444) (lf 8141339)) (node (lf 50163367) (lf 20421031960) (lf 50163367) (lf 50163367)) (node (lf 23368217) (lf 34136456236) (lf 23368217) (lf 23368217)) (node (lf 128699) (lf 14525085546532) (lf 128699) (lf 128699)))) (node (node (node (lf 18094597) (lf 215327) (lf 8599298724896776) (lf 18094597)) (node (lf 6587436553) (lf 32803) (lf 6587436553) (lf 6587436553)) (node (lf 25683648159) (lf 45636636) (lf 25683648159) (lf 25683648159)) (node (lf 124611) (lf 48791610) (lf 124611) (lf 124611))) (node (node (lf 53302923) (lf 212301) (lf 12940773718030) (lf 53302923)) (node (lf 14642600461) (lf 17070110579779) (lf 14642600461) (lf 14642600461)) (node (lf 31325522569) (lf 6415396690745374) (lf 31325522569) (lf 31325522569)) (node (lf 28628523) (lf 8950599403475002) (lf 28628523) (lf 28628523))) (node (node (lf 7400970914441363) (lf 217465) (lf 16240655521834) (lf 7400970914441363)) (node (lf 32123997839) (lf 12530312829968) (lf 32123997839) (lf 32123997839)) (node (lf 30119664840) (lf 8737704047041576) (lf 30119664840) (lf 30119664840)) (node (lf 32303731) (lf 15352396292104) (lf 32303731) (lf 32303731))) (node (node (lf 9998691925767180) (lf 51157020) (lf 7330466323521574) (lf 9998691925767180)) (node (lf 33333792920) (lf 8737564460603416) (lf 33333792920) (lf 33333792920)) (node (lf 48667) (lf 17477865603116) (lf 48667) (lf 48667)) (node (lf 32811104444) (lf 14525088692272) (lf 32811104444) (lf 32811104444)))) (node (node (node (lf 3936775) (lf 197931) (lf 12116139466764) (lf 3936775)) (node (lf 61166247) (lf 66684542) (lf 61166247) (lf 61166247)) (node (lf 36419) (lf 54041628) (lf 36419) (lf 36419)) (node (lf 61196997) (lf 28506630216) (lf 61196997) (lf 61196997))) (node (node (lf 45161098) (lf 217429) (lf 8316450161850382) (lf 45161098)) (node (lf 31856089765) (lf 14588952195088) (lf 31856089765) (lf 31856089765)) (node (lf 61707915) (lf 7893277768440862) (lf 61707915) (lf 61707915)) (node (lf 25028547102764) (lf 15420031537216) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 77335) (lf 22591328272) (lf 16379168218162) (lf 77335)) (node (lf 8737020433) (lf 24447577104) (lf 8737020433) (lf 8737020433)) (node (lf 7755433910044820) (lf 15415736565800) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 126583) (lf 14526153000972) (lf 126583) (lf 126583))) (node (node (lf 7824008820896910) (lf 26213908510) (lf 8316453919946794) (lf 7824008820896910)) (node (lf 25416259227) (lf 34131213336) (lf 25416259227) (lf 25416259227)) (node (lf 128715) (lf 8740315924047916) (lf 128715) (lf 128715)) (node (lf 51572699200) (lf 8313150821636104) (lf 51572699200) (lf 51572699200)))) (node (node (node (lf 5509489161) (lf 205107) (lf 8596275604768780) (lf 5509489161)) (node (lf 7931188747) (lf 14593536337978) (lf 7931188747) (lf 7931188747)) (node (lf 14595424355460) (lf 14181197181980) (lf 14595424355460) (lf 14595424355460)) (node (lf 62771943) (lf 33344778336) (lf 62771943) (lf 62771943))) (node (node (lf 23529856647) (lf 220075) (lf 6909076073117716) (lf 23529856647)) (node (lf 8468586023) (lf 11566088993808) (lf 8468586023) (lf 8468586023)) (node (lf 6020685853485732878) (lf 7471615056047134) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12886153764576302) (lf 8739907365280840) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 9857674860046344) (lf 33317488144) (lf 16245755795536) (lf 9857674860046344)) (node (lf 10774259140674578) (lf 14595394670608) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108231) (lf 8953895522463784) (lf 108231) (lf 108231)) (node (lf 31779433) (lf 29975199786) (lf 31779433) (lf 31779433))) (node (node (lf 91811) (lf 17065021599784) (lf 7331843665856572) (lf 91811)) (node (lf 11122667829090332) (lf 8951007156935704) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 65119) (lf 12805193364526) (lf 65119) (lf 65119)) (node (lf 206089) (lf 13078211099656) (lf 206089) (lf 206089)))))) (node (node (node (node (node (lf 5639) (lf 197903) (lf 16789062871048) (lf 5639)) (node (lf 23264053893) (lf 12804950881324) (lf 8317830725410876) (lf 23264053893)) (node (lf 49640620) (lf 8953893374980120) (lf 49640620) (lf 49640620)) (node (lf 114335) (lf 14179586572334) (lf 114335) (lf 114335))) (node (node (lf 4758337232222555140) (lf 210235) (lf 6696731814679564) (lf 4758337232222555140)) (node (lf 5372024291182003210) (lf 17479754382394) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20746823) (lf 26862452764) (lf 20746823) (lf 20746823)) (node (lf 62770887) (lf 7260786921075766) (lf 62770887) (lf 62770887))) (node (node (lf 14179603649670) (lf 209251) (lf 11704364717092) (lf 14179603649670)) (node (lf 8468059687) (lf 21223193616) (lf 8468059687) (lf 8468059687)) (node (lf 32132931215) (lf 7471889933956126) (lf 32132931215) (lf 32132931215)) (node (lf 66969319) (lf 8741144315871304) (lf 66969319) (lf 66969319))) (node (node (lf 42283671) (lf 13421544225816) (lf 6626091413294116) (lf 42283671)) (node (lf 16655125669538) (lf 34124371984) (lf 16655125669538) (lf 16655125669538)) (node (lf 126615) (lf 8737704583912492) (lf 126615) (lf 126615)) (node (lf 65399513) (lf 28369305660) (lf 65399513) (lf 65399513)))) (node (node (node (lf 99979) (lf 214297) (lf 7331286930716680) (lf 99979)) (node (lf 31052357287) (lf 13425308103726) (lf 31052357287) (lf 31052357287)) (node (lf 17062196767) (lf 22565376028) (lf 17062196767) (lf 17062196767)) (node (lf 118501) (lf 8741140826210350) (lf 118501) (lf 118501))) (node (node (lf 11278859) (lf 204101) (lf 8597924872222732) (lf 11278859)) (node (lf 8199099941) (lf 17069324955720) (lf 8199099941) (lf 8199099941)) (node (lf 5912387943877872708) (lf 34124371996) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33481412265) (lf 7895892329801782) (lf 33481412265) (lf 33481412265))) (node (node (lf 9575653213215752) (lf 209263) (lf 13491339560998) (lf 9575653213215752)) (node (lf 32124526247) (lf 45111312) (lf 32124526247) (lf 32124526247)) (node (lf 13040392777) (lf 8951007962242078) (lf 13040392777) (lf 13040392777)) (node (lf 62247633) (lf 14518635730952) (lf 62247633) (lf 62247633))) (node (node (lf 41760403) (lf 22591328284) (lf 8175715625236516) (lf 41760403)) (node (lf 25683650215) (lf 21246262296) (lf 25683650215) (lf 25683650215)) (node (lf 56994457) (lf 8738254339730476) (lf 56994457) (lf 56994457)) (node (lf 65918651) (lf 15348110221354) (lf 65918651) (lf 65918651)))) (node (node (node (lf 39129733) (lf 199973) (lf 6624438924614668) (lf 39129733)) (node (lf 14103628297) (lf 54085198) (lf 14103628297) (lf 14103628297)) (node (lf 17480431529134) (lf 23373831196) (lf 17480431529134) (lf 17480431529134)) (node (lf 30724709) (lf 30113579066) (lf 30724709) (lf 30724709))) (node (node (lf 6047408653) (lf 210255) (lf 16376747580430) (lf 6047408653)) (node (lf 23801976485) (lf 17483252431956) (lf 23801976485) (lf 23801976485)) (node (lf 8177645701663940) (lf 7259821627168798) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65919723) (lf 7473268081597498) (lf 65919723) (lf 65919723))) (node (node (lf 11416119813) (lf 211867) (lf 13080364874800) (lf 11416119813)) (node (lf 8386960926004366) (lf 47737872) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 109267) (lf 28498241576) (lf 109267) (lf 109267)) (node (lf 25579782202468) (lf 15346491738124) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 10069198377858062) (lf 33337176092) (lf 8316453383075878) (lf 10069198377858062)) (node (lf 8471737899) (lf 8737701899557912) (lf 8471737899) (lf 8471737899)) (node (lf 63003) (lf 8739491290320940) (lf 63003) (lf 63003)) (node (lf 6885977045520137278) (lf 5005819820644360) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 39654023) (lf 208171) (lf 15964430192652) (lf 39654023)) (node (lf 44386953) (lf 26220206134) (lf 44386953) (lf 44386953)) (node (lf 11428729413) (lf 12806265531420) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 55617612) (lf 64342725) (lf 64342725))) (node (node (lf 4165213703) (lf 221527) (lf 11703824700436) (lf 4165213703)) (node (lf 31855037069) (lf 23365957648) (lf 31855037069) (lf 31855037069)) (node (lf 10891856397) (lf 26885001246) (lf 10891856397) (lf 10891856397)) (node (lf 62248621) (lf 34124372032) (lf 62248621) (lf 62248621))) (node (node (lf 14433815) (lf 34320) (lf 16243071440956) (lf 14433815)) (node (lf 10700453750265872) (lf 13768878748688) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 45591) (lf 7895065817026600) (lf 45591) (lf 45591)) (node (lf 65400563) (lf 16383592160268) (lf 65400563) (lf 65400563))) (node (node (lf 30107057304) (lf 17063668106782) (lf 6909079831214128) (lf 30107057304)) (node (lf 6697975103968410) (lf 13764315349016) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 25475669) (lf 25010140206) (lf 25475669) (lf 25475669)) (node (lf 203659) (lf 6694807132445704) (lf 203659) (lf 203659))))) (node (node (node (node (lf 4650039322884967428) (lf 213265) (lf 7329775102217224) (lf 4650039322884967428)) (node (lf 8033879178167428) (lf 14591657289772) (lf 8390123615475772) (lf 8033879178167428)) (node (lf 8740697631) (lf 41434140) (lf 8740697631) (lf 8740697631)) (node (lf 30255981217) (lf 17478134038574) (lf 30255981217) (lf 30255981217))) (node (node (lf 27017941639) (lf 203069) (lf 6697144131543052) (lf 27017941639)) (node (lf 31590275755) (lf 51157056) (lf 31590275755) (lf 31590275755)) (node (lf 60658375) (lf 30089969692) (lf 60658375) (lf 60658375)) (node (lf 8671741968485542) (lf 24447582262) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 2285640201) (lf 204137) (lf 13078754262052) (lf 2285640201)) (node (lf 14914706987) (lf 17475986537488) (lf 14914706987) (lf 14914706987)) (node (lf 8389164252632262) (lf 21226356766) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 66969263) (lf 17482429013068) (lf 66969263) (lf 66969263))) (node (node (lf 40184457) (lf 13424765463576) (lf 6696735035905060) (lf 40184457)) (node (lf 8470160935) (lf 17072526508048) (lf 8470160935) (lf 8470160935)) (node (lf 23374409) (lf 45121580) (lf 23374409) (lf 23374409)) (node (lf 33355371) (lf 31733923948) (lf 33355371) (lf 33355371)))) (node (node (node (lf 68101) (lf 212253) (lf 7331424369671176) (lf 68101)) (node (lf 8104385361822854) (lf 15419380908078) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062190623) (lf 15415736553500) (lf 17062190623) (lf 17062190623)) (node (lf 117411) (lf 47743030) (lf 117411) (lf 117411))) (node (node (lf 40704651) (lf 209223) (lf 8319473550413836) (lf 40704651)) (node (lf 14645746219) (lf 28505319500) (lf 14645746219) (lf 14645746219)) (node (lf 31325523653) (lf 17072526508060) (lf 31325523653) (lf 31325523653)) (node (lf 33481411241) (lf 8952248134058038) (lf 33481411241) (lf 33481411241))) (node (node (lf 7088659) (lf 205173) (lf 16789874468902) (lf 7088659)) (node (lf 23533014671) (lf 23105394704) (lf 23533014671) (lf 23533014671)) (node (lf 11827525788405776) (lf 8741138678726686) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 32005804240) (lf 14525078206472) (lf 32005804240) (lf 32005804240))) (node (node (lf 49100427) (lf 24470383644) (lf 8316590553594916) (lf 49100427)) (node (lf 48059033) (lf 6133920906631192) (lf 48059033) (lf 48059033)) (node (lf 65385161) (lf 7260785578898476) (lf 65385161) (lf 65385161)) (node (lf 64338621) (lf 14525355555882) (lf 64338621) (lf 64338621)))) (node (node (node (lf 43326085) (lf 208165) (lf 6624851241478156) (lf 43326085)) (node (lf 44388005) (lf 58769443) (lf 44388005) (lf 44388005)) (node (lf 8740698673) (lf 17065815596060) (lf 8740698673) (lf 8740698673)) (node (lf 28625477) (lf 38976) (lf 28625477) (lf 28625477))) (node (node (lf 4829408839209325572) (lf 218447) (lf 6626363338413070) (lf 4829408839209325572)) (node (lf 25412589221) (lf 17484863044704) (lf 25412589221) (lf 25412589221)) (node (lf 8177645701663880) (lf 8948671500015646) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772939) (lf 8740317803096122) (lf 62772939) (lf 62772939))) (node (node (lf 28628560531) (lf 51150883) (lf 16241460828208) (lf 28628560531)) (node (lf 8737021485) (lf 38928) (lf 8737021485) (lf 8737021485)) (node (lf 109141) (lf 12804388058152) (lf 109141) (lf 109141)) (node (lf 33484564181) (lf 15348102357004) (lf 33484564181) (lf 33484564181))) (node (node (lf 21650812559) (lf 13423424854046) (lf 7330466860392490) (lf 21650812559)) (node (lf 5660817894048293914) (lf 39878680) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113355) (lf 17065547175980) (lf 113355) (lf 113355)) (node (lf 17557083503806) (lf 6202088480577544) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 52240007) (lf 219439) (lf 5992632050796556) (lf 52240007)) (node (lf 61170345) (lf 15419383005238) (lf 61170345) (lf 61170345)) (node (lf 11428727301) (lf 14180660309020) (lf 11428727301) (lf 11428727301)) (node (lf 29151847) (lf 28508203086) (lf 29151847) (lf 29151847))) (node (node (lf 10615529999) (lf 221531) (lf 13078214245396) (lf 10615529999)) (node (lf 8316454742348940) (lf 16791568) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 5984022775292528652) (lf 30106239006) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62245549) (lf 15421642156096) (lf 62245549) (lf 62245549))) (node (node (lf 48050839) (lf 42762256) (lf 14319194513470) (lf 48050839)) (node (lf 46489257) (lf 26862452752) (lf 46489257) (lf 46489257)) (node (lf 60951) (lf 17477328738344) (lf 60951) (lf 60951)) (node (lf 66973427) (lf 28361959444) (lf 66973427) (lf 66973427))) (node (node (lf 18979) (lf 17480961031198) (lf 8386823469955120) (lf 18979)) (node (lf 8809037429298330) (lf 7472851201331224) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 24422941) (lf 30110433326) (lf 24422941) (lf 24422941)) (node (lf 207763) (lf 6624850704607240) (lf 207763) (lf 207763))))) (node (node (node (node (lf 83589) (lf 220433) (lf 6696731277808648) (lf 83589)) (node (lf 7394316839) (lf 17065558470700) (lf 7394316839) (lf 7394316839)) (node (lf 17062723127) (lf 13765120637980) (lf 17062723127) (lf 17062723127)) (node (lf 15491735330976) (lf 8739491558756398) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 27022144137) (lf 215361) (lf 8315625259687948) (lf 27022144137)) (node (lf 8245123388097674) (lf 33337176128) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8106588688450694) (lf 14183076237340) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12674634408839208) (lf 7472855227863094) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10876100105) (lf 200045) (lf 16239850215460) (lf 10876100105)) (node (lf 14914706959) (lf 13766462820368) (lf 14914706959) (lf 14914706959)) (node (lf 8389164117101710) (lf 7472852006637598) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288279215) (lf 8952251355283534) (lf 34288279215) (lf 34288279215))) (node (node (lf 56963721) (lf 26212341784) (lf 6626778608066596) (lf 56963721)) (node (lf 50163379) (lf 12527360030744) (lf 50163379) (lf 50163379)) (node (lf 31769177) (lf 28499290156) (lf 31769177) (lf 31769177)) (node (lf 130811) (lf 14522669618212) (lf 130811) (lf 130811)))) (node (node (node (lf 18092549) (lf 220445) (lf 8177086256685064) (lf 18092549)) (node (lf 6587436581) (lf 17480965225518) (lf 6587436581) (lf 6587436581)) (node (lf 25684696735) (lf 12530044393500) (lf 25684696735) (lf 25684696735)) (node (lf 124651) (lf 30112530486) (lf 124651) (lf 124651))) (node (node (lf 44899979) (lf 216393) (lf 11703823127566) (lf 44899979)) (node (lf 14642600485) (lf 34134096972) (lf 14642600485) (lf 14642600485)) (node (lf 29180138181) (lf 7892865451577374) (lf 29180138181) (lf 29180138181)) (node (lf 33481396905) (lf 7472855764734010) (lf 33481396905) (lf 33481396905))) (node (node (lf 39660179) (lf 213369) (lf 13079559568426) (lf 39660179)) (node (lf 32123999887) (lf 17065547159568) (lf 32123999887) (lf 32123999887)) (node (lf 54894281) (lf 11979754331176) (lf 54894281) (lf 54894281)) (node (lf 32004743344) (lf 14311926571016) (lf 32004743344) (lf 32004743344))) (node (node (lf 9996488740972556) (lf 51150876) (lf 6626366559638566) (lf 9996488740972556)) (node (lf 47796376) (lf 11840171038744) (lf 47796376) (lf 47796376)) (node (lf 47691) (lf 8949635451745324) (lf 47691) (lf 47691)) (node (lf 33618507964) (lf 16246161070122) (lf 33618507964) (lf 33618507964)))) (node (node (node (lf 51726981) (lf 207143) (lf 11291505739788) (lf 51726981)) (node (lf 23800925833) (lf 65095288) (lf 23800925833) (lf 23800925833)) (node (lf 21998972991536) (lf 32796) (lf 21998972991536) (lf 21998972991536)) (node (lf 26511909) (lf 65073216) (lf 26511909) (lf 26511909))) (node (node (lf 23122482308) (lf 211285) (lf 6909075267811342) (lf 23122482308)) (node (lf 31855040141) (lf 11840162639888) (lf 31855040141) (lf 31855040141)) (node (lf 20223499) (lf 11978412153886) (lf 20223499) (lf 20223499)) (node (lf 8812479994762410) (lf 26863505472) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28494080658) (lf 51132432) (lf 13492950173746) (lf 28494080658)) (node (lf 8737021457) (lf 65073168) (lf 8737021457) (lf 8737021457)) (node (lf 6128983214411523092) (lf 22568534056) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484557013) (lf 14525347691532) (lf 33484557013) (lf 33484557013))) (node (node (lf 25677344399) (lf 51199006) (lf 6909079025907754) (lf 25677344399)) (node (lf 25685227179) (lf 28494047256) (lf 25685227179) (lf 25685227179)) (node (lf 108235) (lf 8739903607184428) (lf 108235) (lf 108235)) (node (lf 33354305) (lf 6905775927597064) (lf 33354305) (lf 33354305)))) (node (node (node (lf 70153) (lf 197939) (lf 7329638200133644) (lf 70153)) (node (lf 87595) (lf 26221248570) (lf 87595) (lf 87595)) (node (lf 30791799493) (lf 24981304348) (lf 30791799493) (lf 30791799493)) (node (lf 29150791) (lf 30120394836) (lf 29150791) (lf 29150791))) (node (node (lf 4866635141830415366) (lf 215393) (lf 16376749153300) (lf 4866635141830415366)) (node (lf 6589011495) (lf 30089951248) (lf 6589011495) (lf 6589011495)) (node (lf 14919441935) (lf 7049402587835422) (lf 14919441935) (lf 14919441935)) (node (lf 17074789935) (lf 15420031539272) (lf 17074789935) (lf 17074789935))) (node (node (lf 6414433838244998) (lf 30115938320) (lf 16381584137284) (lf 6414433838244998)) (node (lf 15449482771) (lf 33317486608) (lf 15449482771) (lf 15449482771)) (node (lf 111303) (lf 7895890450753576) (lf 111303) (lf 111303)) (node (lf 64868023) (lf 28363014180) (lf 64868023) (lf 64868023))) (node (node (lf 84643) (lf 22591346728) (lf 8175856285416508) (lf 84643)) (node (lf 8740173341) (lf 17475181254680) (lf 8740173341) (lf 8740173341)) (node (lf 113365) (lf 7260510969424942) (lf 113365) (lf 113365)) (node (lf 220075) (lf 12116138418184) (lf 220075) (lf 220075))))) (node (node (node (node (lf 83591) (lf 205077) (lf 7330462296989704) (lf 83591)) (node (lf 5299825683971458054) (lf 45647406) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471211551) (lf 17063668104220) (lf 8471211551) (lf 8471211551)) (node (lf 58987) (lf 8739903875619886) (lf 58987) (lf 58987))) (node (node (lf 13766483841670) (lf 222127) (lf 7331287467587596) (lf 13766483841670)) (node (lf 6588487205) (lf 14595423774792) (lf 6588487205) (lf 6588487205)) (node (lf 14114132549) (lf 27669338140) (lf 14114132549) (lf 14114132549)) (node (lf 12674634408300584) (lf 15417615620150) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 10884489741) (lf 197999) (lf 12116950016038) (lf 10884489741)) (node (lf 23802500751) (lf 15415736553488) (lf 23802500751) (lf 23802500751)) (node (lf 10892384785) (lf 14177439094814) (lf 10892384785) (lf 10892384785)) (node (lf 62773937) (lf 8953901428043860) (lf 62773937) (lf 62773937))) (node (node (lf 7616019) (lf 17068642594840) (lf 8597103459721252) (lf 7616019)) (node (lf 50163351) (lf 14176633763864) (lf 50163351) (lf 50163351)) (node (lf 31765017) (lf 7049404466883628) (lf 31765017) (lf 31765017)) (node (lf 66975475) (lf 15349719267364) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9710085) (lf 217375) (lf 8389841758244872) (lf 9710085)) (node (lf 14105727527) (lf 83520) (lf 14105727527) (lf 14105727527)) (node (lf 34275684015) (lf 12530312829980) (lf 34275684015) (lf 34275684015)) (node (lf 100003) (lf 26892341306) (lf 100003) (lf 100003))) (node (node (lf 72205) (lf 215373) (lf 13078212672526) (lf 72205)) (node (lf 8199096845) (lf 17482438736974) (lf 8199096845) (lf 8199096845)) (node (lf 31329723081) (lf 6556134180149278) (lf 31329723081) (lf 31329723081)) (node (lf 29152843) (lf 14181197191226) (lf 29152843) (lf 29152843))) (node (node (lf 76309) (lf 199555) (lf 16378094476330) (lf 76309)) (node (lf 32128196239) (lf 23370685456) (lf 32128196239) (lf 32128196239)) (node (lf 108115) (lf 8948810281147432) (lf 108115) (lf 108115)) (node (lf 30729779) (lf 14518905216012) (lf 30729779) (lf 30729779))) (node (node (lf 9998691925764108) (lf 27691621404) (lf 6697972254930982) (lf 9998691925764108)) (node (lf 33333792920) (lf 8948670694709272) (lf 33333792920) (lf 33333792920)) (node (lf 42571) (lf 13767000756268) (lf 42571) (lf 42571)) (node (lf 130687) (lf 15349722413104) (lf 130687) (lf 130687)))) (node (node (node (lf 10228231) (lf 199979) (lf 12940773193740) (lf 10228231)) (node (lf 31317118601) (lf 12806293058614) (lf 31317118601) (lf 31317118601)) (node (lf 101059) (lf 55617564) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 30117249096) (lf 61196965) (lf 61196965))) (node (node (lf 23122482308) (lf 221525) (lf 8386818906552334) (lf 23122482308)) (node (lf 25413638797) (lf 17062862794768) (lf 25413638797) (lf 25413638797)) (node (lf 16108059722890) (lf 8737702704864286) (lf 16108059722890) (lf 16108059722890)) (node (lf 12814616116631596) (lf 17481623703616) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 6565395) (lf 26217568272) (lf 13081975487548) (lf 6565395)) (node (lf 8737018385) (lf 15417615608848) (lf 8737018385) (lf 8737018385)) (node (lf 8600134121530516) (lf 17065010298920) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31780407) (lf 14527763619852) (lf 31780407) (lf 31780407))) (node (node (lf 7824008820894862) (lf 13770109259806) (lf 8386822664648746) (lf 7824008820894862)) (node (lf 33738290859) (lf 6556820569615384) (lf 33738290859) (lf 33738290859)) (node (lf 104091) (lf 8951422158153772) (lf 104091) (lf 104091)) (node (lf 197891) (lf 8383519566338056) (lf 197891) (lf 197891)))) (node (node (node (lf 9804456457) (lf 207155) (lf 6203875723856908) (lf 9804456457)) (node (lf 5370334616419582986) (lf 14594750326842) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 15694935983236) (lf 14593515615260) (lf 15694935983236) (lf 15694935983236)) (node (lf 64869095) (lf 34150087776) (lf 64869095) (lf 64869095))) (node (node (lf 27824823943) (lf 221537) (lf 7331288541329428) (lf 27824823943)) (node (lf 6589009423) (lf 11840967949328) (lf 6589009423) (lf 6589009423)) (node (lf 6020685853485730830) (lf 7893827524258846) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12886153763527726) (lf 8951013599386696) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 19253271211028) (lf 33337176080) (lf 16383194750032) (lf 19253271211028)) (node (lf 10774259677545490) (lf 17069305270288) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 126675) (lf 23398997036) (lf 126675) (lf 126675)) (node (lf 13237654830239832) (lf 28366159920) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 84517) (lf 45172268) (lf 8176268602279996) (lf 84517)) (node (lf 21723960603692) (lf 7895888303269912) (lf 21723960603692) (lf 21723960603692)) (node (lf 48671) (lf 7894104549651502) (lf 48671) (lf 48671)) (node (lf 210187) (lf 13490527963144) (lf 210187) (lf 210187)))))) (node (node (node (node (node (lf 9735) (lf 200975) (lf 6625950216243208) (lf 9735)) (node (lf 30781297317) (lf 13425307579436) (lf 8388199470112828) (lf 30781297317)) (node (lf 97855) (lf 11566088993820) (lf 97855) (lf 97855)) (node (lf 115297) (lf 14591905005614) (lf 115297) (lf 115297))) (node (node (lf 4758337233296296964) (lf 212283) (lf 7330050516997132) (lf 4758337233296296964)) (node (lf 25144679083) (lf 17480968371258) (lf 25144679083) (lf 25144679083)) (node (lf 20745735) (lf 19955740) (lf 20745735) (lf 20745735)) (node (lf 62770855) (lf 7894105623393334) (lf 62770855) (lf 62770855))) (node (node (lf 14179607584394) (lf 199017) (lf 12116681580580) (lf 14179607584394)) (node (lf 6319525391) (lf 21226339344) (lf 6319525391) (lf 6319525391)) (node (lf 27836386959) (lf 7894102402167838) (lf 27836386959) (lf 27836386959)) (node (lf 62770895) (lf 8952250549977160) (lf 62770895) (lf 62770895))) (node (node (lf 40185481) (lf 13423691717656) (lf 7329778860313636) (lf 40185481)) (node (lf 16654588003474) (lf 15420836846608) (lf 16654588003474) (lf 16654588003474)) (node (lf 8670640303869078) (lf 8948810818018348) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65393369) (lf 28369829950) (lf 65393369) (lf 65393369)))) (node (node (node (lf 83603) (lf 217369) (lf 8175711867140104) (lf 83603)) (node (lf 31052353159) (lf 23396646958) (lf 31052353159) (lf 31052353159)) (node (lf 8470158879) (lf 22568521756) (lf 8470158879) (lf 8470158879)) (node (lf 120549) (lf 8952247060316206) (lf 120549) (lf 120549))) (node (node (lf 11279883) (lf 206149) (lf 8316587332369420) (lf 11279883)) (node (lf 6051088909) (lf 17481641819208) (lf 6051088909) (lf 6051088909)) (node (lf 5911824443228325896) (lf 14596199980060) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65393381) (lf 8740317266225206) (lf 65393381) (lf 65393381))) (node (node (lf 9575653213214728) (lf 218023) (lf 14315973287974) (lf 9575653213214728)) (node (lf 25682075279) (lf 12530044393488) (lf 25682075279) (lf 25682075279)) (node (lf 10891858449) (lf 7895889108576286) (lf 10891858449) (lf 10891858449)) (node (lf 62247601) (lf 14522662278152) (lf 62247601) (lf 62247601))) (node (node (lf 41760395) (lf 26217568284) (lf 8316453114640420) (lf 41760395)) (node (lf 25683644055) (lf 7469964983286808) (lf 25683644055) (lf 25683644055)) (node (lf 59093705) (lf 8949360573836332) (lf 59093705) (lf 59093705)) (node (lf 65923773) (lf 14523744937002) (lf 65923773) (lf 65923773)))) (node (node (node (lf 43324037) (lf 202021) (lf 7328126371634188) (lf 43324037)) (node (lf 14105727497) (lf 54101582) (lf 14105727497) (lf 14105727497)) (node (lf 17480431529118) (lf 14179586563100) (lf 17480431529118) (lf 17480431529118)) (node (lf 27576901) (lf 33334816826) (lf 27576901) (lf 27576901))) (node (node (lf 10342375949) (lf 213327) (lf 16789064443918) (lf 10342375949)) (node (lf 25413638827) (lf 17072537792608) (lf 25413638827) (lf 25413638827)) (node (lf 7614145052117128) (lf 7470927861274654) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248651) (lf 8739905486232634) (lf 62248651) (lf 62248651))) (node (node (lf 9716662359303172) (lf 217471) (lf 13492681738288) (lf 9716662359303172)) (node (lf 8386960926002318) (lf 48788496) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 108227) (lf 30108860456) (lf 108227) (lf 108227)) (node (lf 13096848487663700) (lf 14522126453772) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 10069198377856014) (lf 34142485532) (lf 8386822127777830) (lf 10069198377856014)) (node (lf 8202774059) (lf 8948808133663768) (lf 8202774059) (lf 8202774059)) (node (lf 6237280849675981850) (lf 8950597524426796) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34290392767) (lf 11013942417416) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 43848327) (lf 210223) (lf 16239308101644) (lf 43848327)) (node (lf 61166245) (lf 14592999467062) (lf 61166245) (lf 61166245)) (node (lf 13576213061) (lf 24444431388) (lf 13576213061) (lf 13576213061)) (node (lf 64342693) (lf 58769484) (lf 64342693) (lf 64342693))) (node (node (lf 10607664647) (lf 210267) (lf 12116141563924) (lf 10607664647)) (node (lf 6626779844921484) (lf 14352) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 14651005453) (lf 41457694) (lf 14651005453) (lf 14651005453)) (node (lf 121573) (lf 14596199980096) (lf 121573) (lf 121573))) (node (node (lf 40185491) (lf 99856) (lf 16380510395452) (lf 40185491)) (node (lf 10700453750263824) (lf 24984450064) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 42567) (lf 8950596987555880) (lf 42567) (lf 42567)) (node (lf 66974455) (lf 29972569102) (lf 66974455) (lf 66974455))) (node (node (lf 58802846) (lf 17064349200414) (lf 7331292299425840) (lf 58802846)) (node (lf 8809175004832938) (lf 20421050392) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 25475661) (lf 45645870) (lf 25475661) (lf 25475661)) (node (lf 204035) (lf 7328125834763272) (lf 204035) (lf 204035))))) (node (node (node (node (lf 69253) (lf 215313) (lf 8385306272746504) (lf 69253)) (node (lf 15690632610948) (lf 14594746656812) (lf 15690632610948) (lf 15690632610948)) (node (lf 17062723131) (lf 12528165338140) (lf 17062723131) (lf 17062723131)) (node (lf 15491736383696) (lf 13767269191726) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 27022135943) (lf 209815) (lf 6908250365648908) (lf 27022135943)) (node (lf 31590276779) (lf 28496930880) (lf 31590276779) (lf 31590276779)) (node (lf 52792967) (lf 33317486620) (lf 52792967) (lf 52792967)) (node (lf 119401) (lf 14592978747446) (lf 119401) (lf 119401))) (node (node (lf 6581132813) (lf 207209) (lf 13491071125540) (lf 6581132813)) (node (lf 14910510607) (lf 11979749609488) (lf 14910510607) (lf 14910510607)) (node (lf 7825252091006094) (lf 14177439088670) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62758575) (lf 17072526508108) (lf 62758575) (lf 62758575))) (node (node (lf 42283657) (lf 13425302336536) (lf 7330053738222628) (lf 42283657)) (node (lf 10915272581735446) (lf 17484844941328) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 31765077) (lf 26888671276) (lf 31765077) (lf 31765077)) (node (lf 33355323) (lf 32002359406) (lf 33355323) (lf 33355323)))) (node (node (node (lf 3412485) (lf 215325) (lf 8386955540200456) (lf 3412485)) (node (lf 8104935117636742) (lf 17065826906158) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25684700847) (lf 17065010286620) (lf 25684700847) (lf 25684700847)) (node (lf 120551) (lf 47749174) (lf 120551) (lf 120551))) (node (node (lf 44898955) (lf 211273) (lf 11015017736206) (lf 44898955)) (node (lf 14641550861) (lf 30107549772) (lf 14641550861) (lf 14641550861)) (node (lf 31327621831) (lf 17484844941340) (lf 31327621831) (lf 31327621831)) (node (lf 65393353) (lf 13768878751802) (lf 65393353) (lf 65393353))) (node (node (lf 13380115) (lf 207221) (lf 12117486886954) (lf 13380115)) (node (lf 32123999911) (lf 14179318126608) (lf 32123999911) (lf 32123999911)) (node (lf 11828556983734288) (lf 8952244912832542) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 32005804208) (lf 15349711927304) (lf 32005804208) (lf 32005804208))) (node (node (lf 12803069781130) (lf 26220194844) (lf 8177090014781476) (lf 12803069781130)) (node (lf 65367721) (lf 23125317656) (lf 65367721) (lf 65367721)) (node (lf 56988313) (lf 7471891813004332) (lf 56988313) (lf 56988313)) (node (lf 62241469) (lf 14526160865322) (lf 62241469) (lf 62241469)))) (node (node (node (lf 51714693) (lf 197927) (lf 6695219986180108) (lf 51714693)) (node (lf 22726658697) (lf 58803808) (lf 22726658697) (lf 22726658697)) (node (lf 17071677) (lf 17478134029340) (lf 17071677) (lf 17071677)) (node (lf 28625445) (lf 54041664) (lf 28625445) (lf 28625445))) (node (node (lf 4830534739116168196) (lf 221519) (lf 6626775655276558) (lf 4830534739116168196)) (node (lf 23264578189) (lf 17488075881592) (lf 23264578189) (lf 23264578189)) (node (lf 8177645701662856) (lf 23395327006) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772907) (lf 8951424037201978) (lf 62772907) (lf 62772907))) (node (node (lf 28628560517) (lf 33337176099) (lf 16378899782704) (lf 28628560517)) (node (lf 6589012497) (lf 54041616) (lf 6589012497) (lf 6589012497)) (node (lf 15725791765) (lf 7894103744345128) (lf 15725791765) (lf 15725791765)) (node (lf 64349909) (lf 14525079255052) (lf 64349909) (lf 64349909))) (node (node (lf 25677872791) (lf 11979107884062) (lf 8174891796815914) (lf 25677872791)) (node (lf 5660817894048289818) (lf 26883428376) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128733) (lf 17477865609260) (lf 128733) (lf 128733)) (node (lf 17556546632894) (lf 6272457225279496) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 43855495) (lf 198961) (lf 6203738284902412) (lf 43855495)) (node (lf 31319216777) (lf 17068650459190) (lf 31319216777) (lf 31319216777)) (node (lf 5840188786643076100) (lf 14592978742300) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 31248999) (lf 30118821966) (lf 31248999) (lf 31248999))) (node (node (lf 10611334663) (lf 207763) (lf 13490531108884) (lf 10611334663)) (node (lf 8316454338906252) (lf 26862434320) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 5984586550283113484) (lf 33327476766) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 122479) (lf 17070915889216) (lf 122479) (lf 122479))) (node (node (lf 41758355) (lf 51150864) (lf 16243339876414) (lf 41758355)) (node (lf 46488233) (lf 19955728) (lf 46488233) (lf 46488233)) (node (lf 6165082517612825622) (lf 7895478133890088) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64874167) (lf 29972572180) (lf 64874167) (lf 64874167))) (node (node (lf 20003) (lf 11979780283432) (lf 8597929704060976) (lf 20003)) (node (lf 8809174868251802) (lf 8739488605966360) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24418845) (lf 33331671086) (lf 24418845) (lf 24418845)) (node (lf 208131) (lf 7328538151626760) (lf 208131) (lf 208131))))) (node (node (node (node (lf 99973) (lf 210195) (lf 7330049980126216) (lf 99973)) (node (lf 13838868007) (lf 17068647837740) (lf 13838868007) (lf 13838868007)) (node (lf 8740691487) (lf 21226339356) (lf 8740691487) (lf 8740691487)) (node (lf 52837) (lf 17065815611438) (lf 52837) (lf 52837))) (node (node (lf 11565309168772) (lf 217409) (lf 8597100238495756) (lf 11565309168772)) (node (lf 8245948021818506) (lf 34142485568) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 102985) (lf 14595394670620) (lf 102985) (lf 102985)) (node (lf 12673603213496360) (lf 7895067696074806) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10884489743) (lf 203117) (lf 16377289169956) (lf 10884489743)) (node (lf 5444222897855679502) (lf 22568521744) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 107089) (lf 7895064474849310) (lf 107089) (lf 107089)) (node (lf 8953285932850350) (lf 8953900622737486) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 7610840062175368) (lf 14590446446616) (lf 7330466055086116) (lf 7610840062175368)) (node (lf 48064167) (lf 12802238986264) (lf 48064167) (lf 48064167)) (node (lf 25473561) (lf 30109909036) (lf 25473561) (lf 25473561)) (node (lf 128755) (lf 15347303339044) (lf 128755) (lf 128755)))) (node (node (node (lf 5511685) (lf 210207) (lf 8317823746088968) (lf 5511685)) (node (lf 5513169417) (lf 48842298) (lf 5513169417) (lf 5513169417)) (node (lf 34275686063) (lf 12804923349020) (lf 34275686063) (lf 34275686063)) (node (lf 120515) (lf 33333768246) (lf 120515) (lf 120515))) (node (node (lf 53288587) (lf 221513) (lf 12116139991054) (lf 53288587)) (node (lf 8200149517) (lf 34142485580) (lf 8200149517) (lf 8200149517)) (node (lf 31327621829) (lf 6133921711937566) (lf 31327621829) (lf 31327621829)) (node (lf 8741766846058664) (lf 7895068232945722) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 40708755) (lf 214393) (lf 13491876431914) (lf 40708755)) (node (lf 25681546895) (lf 17477865592848) (lf 25681546895) (lf 25681546895)) (node (lf 59089615) (lf 7471066642406440) (lf 59089615) (lf 59089615)) (node (lf 31736307888) (lf 14527762571272) (lf 31736307888) (lf 31736307888))) (node (node (lf 9998687764228108) (lf 26894700572) (lf 6626778876502054) (lf 9998687764228108)) (node (lf 65105064) (lf 7259820821862424) (lf 65105064) (lf 65105064)) (node (lf 63069) (lf 15416273436716) (lf 63069) (lf 63069)) (node (lf 33616410812) (lf 16383600024618) (lf 33616410812) (lf 33616410812)))) (node (node (node (lf 6907426824589445) (lf 208167) (lf 11428944694284) (lf 6907426824589445)) (node (lf 31319216807) (lf 65111672) (lf 31319216807) (lf 31319216807)) (node (lf 99907) (lf 52465692) (lf 99907) (lf 99907)) (node (lf 62247653) (lf 66649152) (lf 62247653) (lf 62247653))) (node (node (lf 37033092) (lf 212309) (lf 7331287736023054) (lf 37033092)) (node (lf 25413638821) (lf 39858192) (lf 25413638821) (lf 25413638821)) (node (lf 61710027) (lf 11978415299614) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 14183076237376) (lf 121453) (lf 121453))) (node (node (lf 28493292676) (lf 21918923792) (lf 14317583900722) (lf 28493292676)) (node (lf 8737020457) (lf 66649104) (lf 8737020457) (lf 8737020457)) (node (lf 32939281045) (lf 14178781265960) (lf 32939281045) (lf 32939281045)) (node (lf 64342741) (lf 15349981412364) (lf 64342741) (lf 64342741))) (node (node (lf 7821947101064334) (lf 12803741611038) (lf 7331291494119466) (lf 7821947101064334)) (node (lf 25685227163) (lf 30104666136) (lf 25685227163) (lf 25685227163)) (node (lf 128723) (lf 8951009841290284) (lf 128723) (lf 128723)) (node (lf 33342017) (lf 7327988395808776) (lf 33342017) (lf 33342017)))) (node (node (node (lf 3359904263) (lf 199987) (lf 8174063136557068) (lf 3359904263)) (node (lf 7931189803) (lf 13770116599866) (lf 7931189803) (lf 7931189803)) (node (lf 28641168005) (lf 13768878748700) (lf 28641168005) (lf 28641168005)) (node (lf 29150759) (lf 33341632596) (lf 29150759) (lf 29150759))) (node (node (lf 23529856651) (lf 217441) (lf 16789066016788) (lf 23529856651)) (node (lf 6589011471) (lf 33317468176) (lf 6589011471) (lf 6589011471)) (node (lf 6020685853485732934) (lf 12528171117598) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12886153764588590) (lf 17069305272392) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 78361) (lf 33317471760) (lf 16793901000772) (lf 78361)) (node (lf 10770410849977362) (lf 34124365840) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 126681) (lf 8741140020903976) (lf 126681) (lf 126681)) (node (lf 8953906156129462) (lf 29973626916) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 85667) (lf 15415754145832) (lf 8316593774820412) (lf 85667)) (node (lf 8202770973) (lf 7473263518194712) (lf 8202770973) (lf 8202770973)) (node (lf 49759) (lf 7893829671742510) (lf 49759) (lf 49759)) (node (lf 222127) (lf 12253577372680) (lf 222127) (lf 222127))))) (node (node (node (node (lf 99975) (lf 206101) (lf 7330599735944200) (lf 99975)) (node (lf 5299825684776764422) (lf 51207214) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062196791) (lf 11979749609500) (lf 17062196791) (lf 17062196791)) (node (lf 54851) (lf 8951010109725742) (lf 54851) (lf 54851))) (node (node (lf 13766483841668) (lf 198981) (lf 8175712404011020) (lf 13766483841668)) (node (lf 8200149547) (lf 15420057501768) (lf 8200149547) (lf 8200149547)) (node (lf 10890807817) (lf 28476217372) (lf 10890807817) (lf 10890807817)) (node (lf 65393383) (lf 17479207786550) (lf 65393383) (lf 65393383))) (node (node (lf 10884489737) (lf 201071) (lf 12254388970534) (lf 10884489737)) (node (lf 32124526251) (lf 17065010286608) (lf 32124526251) (lf 32124526251)) (node (lf 13040393801) (lf 17063668127774) (lf 13040393801) (lf 13040393801)) (node (lf 62771921) (lf 8953903038656608) (lf 62771921) (lf 62771921))) (node (node (lf 7616011) (lf 17480959458328) (lf 6697971986495524) (lf 7616011)) (node (lf 64847543) (lf 14588952197144) (lf 64847543) (lf 64847543)) (node (lf 59093717) (lf 12530050165804) (lf 59093717) (lf 59093717)) (node (lf 66975467) (lf 16246159497252) (lf 66975467) (lf 66975467)))) (node (node (node (lf 18098693) (lf 218399) (lf 5217064030575628) (lf 18098693)) (node (lf 14103629321) (lf 34368) (lf 14103629321) (lf 14103629321)) (node (lf 34275683999) (lf 12805191785500) (lf 34275683999) (lf 34275683999)) (node (lf 8530729332999330) (lf 48797754) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 6047406603) (lf 216397) (lf 13490529536014) (lf 6047406603)) (node (lf 14645746213) (lf 15421659725908) (lf 14645746213) (lf 14645746213)) (node (lf 29180138121) (lf 11840973199390) (lf 29180138121) (lf 29180138121)) (node (lf 29152811) (lf 15418152491066) (lf 29152811) (lf 29152811))) (node (node (lf 11415071251) (lf 201607) (lf 16790411339818) (lf 11415071251)) (node (lf 6697148857535630) (lf 23373831184) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 43603) (lf 25008567336) (lf 43603) (lf 43603)) (node (lf 64349875) (lf 14519710525452) (lf 64349875) (lf 64349875))) (node (node (lf 81439) (lf 28496930844) (lf 6909078489036838) (lf 81439)) (node (lf 65097880) (lf 23393754136) (lf 65097880) (lf 65097880)) (node (lf 42523) (lf 7261747651579948) (lf 42523) (lf 42523)) (node (lf 33355375) (lf 13081955302460) (lf 33355375) (lf 33355375)))) (node (node (node (lf 10231303) (lf 203051) (lf 13078212148236) (lf 10231303)) (node (lf 46486181) (lf 13425310200886) (lf 46486181) (lf 46486181)) (node (lf 102083) (lf 58769436) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 33338486856) (lf 64346853) (lf 64346853))) (node (node (lf 45161092) (lf 210263) (lf 8386956345506830) (lf 45161092)) (node (lf 31856089741) (lf 17475181228048) (lf 31856089741) (lf 31856089741)) (node (lf 14649955909) (lf 24469072926) (lf 14649955909) (lf 14649955909)) (node (lf 12814616116631596) (lf 27669338176) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 8139287) (lf 26218093584) (lf 13494292351036) (lf 8139287)) (node (lf 5478632320136138768) (lf 17066889341968) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 8600133718083732) (lf 17477328732200) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 31254071) (lf 15971275296780) (lf 31254071) (lf 31254071))) (node (node (lf 7824008685366414) (lf 26213914654) (lf 8316591358901290) (lf 7824008685366414)) (node (lf 25684698795) (lf 8949357889481752) (lf 25684698795) (lf 25684698795)) (node (lf 128667) (lf 8741140557774892) (lf 128667) (lf 128667)) (node (lf 199555) (lf 11014210853896) (lf 199555) (lf 199555)))) (node (node (node (lf 9808650761) (lf 208179) (lf 6626088192068620) (lf 9808650761)) (node (lf 5372024291182269986) (lf 15419384053818) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8036632260609156) (lf 15418152481820) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61198023) (lf 34156379256) (lf 61198023) (lf 61198023))) (node (node (lf 27829026447) (lf 197987) (lf 8175713477752852) (lf 27829026447)) (node (lf 14911036967) (lf 11978407427088) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853350202382) (lf 8738252460682270) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 66969323) (lf 7895894745720904) (lf 66969323) (lf 66969323))) (node (node (lf 19253271211016) (lf 34134096912) (lf 16795511613520) (lf 19253271211016)) (node (lf 25146779283) (lf 17481623703568) (lf 25146779283) (lf 25146779283)) (node (lf 108183) (lf 6415536008748076) (lf 108183) (lf 108183)) (node (lf 65400565) (lf 29976772656) (lf 65400565) (lf 65400565))) (node (node (lf 5263725831013024772) (lf 51206188) (lf 8317006091683900) (lf 5263725831013024772)) (node (lf 21723557156892) (lf 8740313239693336) (lf 21723557156892) (lf 21723557156892)) (node (lf 115423) (lf 8738529486074926) (lf 115423) (lf 115423)) (node (lf 198925) (lf 14315161690120) (lf 198925) (lf 198925)))))) (node (node (node (node (node (lf 34311) (lf 206095) (lf 8385168833792008) (lf 34311)) (node (lf 11842341913732) (lf 23128217644) (lf 8319479992864828) (lf 11842341913732)) (node (lf 8740697655) (lf 11840967949340) (lf 8740697655) (lf 8740697655)) (node (lf 12391577405141072) (lf 15416541872174) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 4758337233298133510) (lf 220475) (lf 8315212942824460) (lf 4758337233298133510)) (node (lf 23533541003) (lf 26894700608) (lf 23533541003) (lf 23533541003)) (node (lf 5876288089845695494) (lf 27669331996) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64868007) (lf 8738530559816758) (lf 64868007) (lf 64868007))) (node (node (lf 14179607584390) (lf 201065) (lf 12254120535076) (lf 14179607584390)) (node (lf 14910510631) (lf 14177439071248) (lf 14910510631) (lf 14910510631)) (node (lf 32132404879) (lf 8738527338591262) (lf 32132404879) (lf 32132404879)) (node (lf 62770863) (lf 8953899817431112) (lf 62770863) (lf 62770863))) (node (node (lf 21649238665) (lf 42807320) (lf 6204153822991396) (lf 21649238665)) (node (lf 16655124874386) (lf 17070110579728) (lf 16655124874386) (lf 16655124874386)) (node (lf 111193) (lf 24472742956) (lf 111193) (lf 111193)) (node (lf 17144231350488) (lf 29980442686) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 99987) (lf 220441) (lf 8316449356544008) (lf 99987)) (node (lf 6415535501558918) (lf 26218102830) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062194735) (lf 14178781253660) (lf 17062194735) (lf 17062194735)) (node (lf 124645) (lf 8953896327770158) (lf 124645) (lf 124645))) (node (node (lf 4794436536768141323) (lf 209221) (lf 8386956077071372) (lf 4794436536768141323)) (node (lf 14641550885) (lf 27700010060) (lf 14641550885) (lf 14641550885)) (node (lf 5912387943877872648) (lf 17070110579740) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61197001) (lf 8951423500331062) (lf 61197001) (lf 61197001))) (node (node (lf 75283) (lf 199029) (lf 16240118650918) (lf 75283)) (node (lf 32124526223) (lf 12804923349008) (lf 32124526223) (lf 32124526223)) (node (lf 13040392721) (lf 8740314044999710) (lf 13040392721) (lf 13040392721)) (node (lf 62235313) (lf 14523467587592) (lf 62235313) (lf 62235313))) (node (node (lf 49102491) (lf 83484) (lf 8386821859342372) (lf 49102491)) (node (lf 33201942183) (lf 8736602387921944) (lf 33201942183) (lf 33201942183)) (node (lf 65389273) (lf 7049679344792620) (lf 65389273) (lf 65389273)) (node (lf 64346845) (lf 14525087119402) (lf 64346845) (lf 64346845)))) (node (node (node (lf 51712645) (lf 204069) (lf 11015017211916) (lf 51712645)) (node (lf 10421727417093128) (lf 55658068) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 17480431525022) (lf 14591904996380) (lf 17480431525022) (lf 17480431525022)) (node (lf 27576869) (lf 34140126266) (lf 27576869) (lf 27576869))) (node (node (lf 10346570253) (lf 215375) (lf 6625951021549582) (lf 10346570253)) (node (lf 23801976461) (lf 17072546181216) (lf 23801976461) (lf 23801976461)) (node (lf 8177095005538440) (lf 7893140329486366) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248619) (lf 8951011720338490) (lf 62248619) (lf 62248619))) (node (node (lf 9716662896174084) (lf 219519) (lf 14317315465264) (lf 9716662896174084)) (node (lf 8386960790473870) (lf 32784) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 124627) (lf 33330098216) (lf 124627) (lf 124627)) (node (lf 25579378755668) (lf 14522663326732) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 5155429569463331854) (lf 13422887981086) (lf 8177090283216934) (lf 5155429569463331854)) (node (lf 16524801579) (lf 24467500056) (lf 16524801579) (lf 16524801579)) (node (lf 114397) (lf 14179318143020) (lf 114397) (lf 114397)) (node (lf 17557085609182) (lf 5779876012365832) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 52236935) (lf 215343) (lf 16376747056140) (lf 52236935)) (node (lf 31317117577) (lf 14594749278262) (lf 31317117577) (lf 31317117577)) (node (lf 10353936901) (lf 13768341875740) (lf 10353936901) (lf 10353936901)) (node (lf 60132005) (lf 65073228) (lf 60132005) (lf 60132005))) (node (node (lf 6316368399) (lf 212315) (lf 12253580518420) (lf 6316368399)) (node (lf 8316454742348964) (lf 24441796624) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 12502469133) (lf 27690310686) (lf 12502469133) (lf 12502469133)) (node (lf 62245549) (lf 17070110579776) (lf 62245549) (lf 62245549))) (node (node (lf 41759383) (lf 26220194832) (lf 16792827258940) (lf 41759383)) (node (lf 10700453749739536) (lf 17067426214928) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 42519) (lf 15415736571944) (lf 42519) (lf 42519)) (node (lf 65400551) (lf 14522663851022) (lf 65400551) (lf 65400551))) (node (node (lf 30107057304) (lf 17063668123166) (lf 8175717235849264) (lf 30107057304)) (node (lf 8809175004832922) (lf 14588952215576) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 25475613) (lf 27694505006) (lf 25475613) (lf 25475613)) (node (lf 205711) (lf 8383657005292552) (lf 205711) (lf 205711))))) (node (node (node (node (lf 71301) (lf 216337) (lf 6204150064894984) (lf 71301)) (node (lf 15691169481860) (lf 15416291016748) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740695599) (lf 12803044293660) (lf 8740695599) (lf 8740695599)) (node (lf 15491736383648) (lf 7261747920015406) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 27017941637) (lf 211265) (lf 7330462833860620) (lf 27017941637)) (node (lf 6556273527833738) (lf 28505319488) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 60661447) (lf 34124365852) (lf 60661447) (lf 60661447)) (node (lf 16267907625) (lf 13768342933558) (lf 16267907625) (lf 16267907625))) (node (node (lf 10876100109) (lf 209257) (lf 14315704852516) (lf 10876100109)) (node (lf 14914706983) (lf 12804386476048) (lf 14914706983) (lf 14914706983)) (node (lf 8389164252632206) (lf 14589757521950) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288293551) (lf 17488066179148) (lf 34288293551) (lf 34288293551))) (node (node (lf 29167530633) (lf 26212335640) (lf 8174478674646052) (lf 29167530633)) (node (lf 10915271640894486) (lf 17488066179088) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 23374361) (lf 45127724) (lf 23374361) (lf 23374361)) (node (lf 32302651) (lf 32804520052) (lf 32302651) (lf 32302651)))) (node (node (node (lf 5509637) (lf 217373) (lf 7331836686534664) (lf 5509637)) (node (lf 8104935922943110) (lf 17068648362030) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25684700831) (lf 17477328719900) (lf 25684700831) (lf 25684700831)) (node (lf 124647) (lf 27696602166) (lf 124647) (lf 124647))) (node (node (lf 53287563) (lf 213321) (lf 6624851509913614) (lf 53287563)) (node (lf 8200149541) (lf 30115938380) (lf 8200149541) (lf 8200149541)) (node (lf 28104298121) (lf 17488066179100) (lf 28104298121) (lf 28104298121)) (node (lf 65393321) (lf 17479744651322) (lf 65393321) (lf 65393321))) (node (node (lf 13383187) (lf 209269) (lf 12254925841450) (lf 13383187)) (node (lf 25681548943) (lf 14591636559888) (lf 25681548943) (lf 25681548943)) (node (lf 11828556983210000) (lf 8953894180286494) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 16386971771056) (lf 14525346642952) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 8194897429) (lf 26221245468) (lf 8319476771639332) (lf 8194897429)) (node (lf 65367705) (lf 6556133374842904) (lf 65367705) (lf 65367705)) (node (lf 65385113) (lf 7894104281216044) (lf 65385113) (lf 65385113)) (node (lf 33618516188) (lf 14527771484202) (lf 33618516188) (lf 33618516188)))) (node (node (node (lf 43330181) (lf 200999) (lf 6906326220285964) (lf 43330181)) (node (lf 31317118629) (lf 58769475) (lf 31317118629) (lf 31317118629)) (node (lf 17071665) (lf 47737884) (lf 17071665) (lf 17071665)) (node (lf 30722629) (lf 55617600) (lf 30722629) (lf 30722629))) (node (node (lf 4830535838627795972) (lf 203089) (lf 6697144399978510) (lf 4830535838627795972)) (node (lf 31855040165) (lf 17488084270200) (lf 31855040165) (lf 31855040165)) (node (lf 104011) (lf 6415534129699870) (lf 104011) (lf 104011)) (node (lf 65918635) (lf 8952248670928954) (lf 65918635) (lf 65918635))) (node (node (lf 20440228996) (lf 26212315152) (lf 16791216646192) (lf 20440228996)) (node (lf 8737021481) (lf 55617552) (lf 8737021481) (lf 8737021481)) (node (lf 6128983214411523140) (lf 8949634914874408) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65399525) (lf 15349712975884) (lf 65399525) (lf 65399525))) (node (node (lf 25677872783) (lf 13423693290526) (lf 8315629286219818) (lf 25677872783)) (node (lf 5660817893911712794) (lf 39884824) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 113307) (lf 7473266202549292) (lf 113307) (lf 113307)) (node (lf 8989227831901374) (lf 6624300948789256) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 52252295) (lf 201009) (lf 6625950753114124) (lf 52252295)) (node (lf 61166217) (lf 17480967322678) (lf 61166217) (lf 61166217)) (node (lf 5840189336398889988) (lf 17066889341980) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27577927) (lf 33340059726) (lf 27577927) (lf 27577927))) (node (node (lf 10615537167) (lf 211297) (lf 14315164835860) (lf 10615537167)) (node (lf 8316454742345868) (lf 19937296) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 5984586550283110412) (lf 34132786206) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 17074804303) (lf 17483234322496) (lf 17074804303) (lf 17074804303))) (node (node (lf 41758343) (lf 26894700560) (lf 16793095694398) (lf 41758343)) (node (lf 23802239144) (lf 27669331984) (lf 23802239144) (lf 23802239144)) (node (lf 111315) (lf 8739903070313512) (lf 111315) (lf 111315)) (node (lf 66973415) (lf 14522665423892) (lf 66973415) (lf 66973415))) (node (node (lf 22051) (lf 22591340584) (lf 8177091625394224) (lf 22051)) (node (lf 96829) (lf 8950594840072216) (lf 96829) (lf 96829)) (node (lf 59095765) (lf 34136980526) (lf 59095765) (lf 59095765)) (node (lf 209815) (lf 11291504691208) (lf 209815) (lf 209815))))) (node (node (node (node (lf 71303) (lf 198933) (lf 8385581150655496) (lf 71303)) (node (lf 5299825684777029154) (lf 17477875334188) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062723119) (lf 14177439071260) (lf 17062723119) (lf 17062723119)) (node (lf 58981) (lf 17478134044718) (lf 58981) (lf 58981))) (node (node (lf 13764332424324) (lf 219457) (lf 6697968765270028) (lf 13764332424324)) (node (lf 8245948290253962) (lf 26894702664) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 9816541705) (lf 17069305270300) (lf 9816541705) (lf 9816541705)) (node (lf 6489412817325690920) (lf 8950598866604086) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 6581131785) (lf 207213) (lf 16789606033444) (lf 6581131785)) (node (lf 23802500775) (lf 14178781253648) (lf 23802500775) (lf 23802500775)) (node (lf 10892384841) (lf 8739489411272734) (lf 10892384841) (lf 10892384841)) (node (lf 62773993) (lf 8741145926484052) (lf 62773993) (lf 62773993))) (node (node (lf 79387) (lf 14594741413912) (lf 8174890991509540) (lf 79387)) (node (lf 64843443) (lf 13764315330584) (lf 64843443) (lf 64843443)) (node (lf 31765065) (lf 33331146796) (lf 31765065) (lf 31765065)) (node (lf 128747) (lf 15348108648484) (lf 128747) (lf 128747)))) (node (node (node (lf 9705989) (lf 213279) (lf 8388192490790920) (lf 9705989)) (node (lf 14103629349) (lf 51213370) (lf 14103629349) (lf 14103629349)) (node (lf 34275686047) (lf 15416273426460) (lf 34275686047) (lf 34275686047)) (node (lf 120483) (lf 34139077686) (lf 120483) (lf 120483))) (node (node (lf 44906123) (lf 211277) (lf 12253578945550) (lf 44906123)) (node (lf 14645748269) (lf 17070121873486) (lf 14645748269) (lf 14645748269)) (node (lf 31329718981) (lf 23126890526) (lf 31329718981) (lf 31329718981)) (node (lf 29153899) (lf 8739493169369146) (lf 29153899) (lf 29153899))) (node (node (lf 47000211) (lf 215971) (lf 15965777612842) (lf 47000211)) (node (lf 32128196263) (lf 45636624) (lf 32128196263) (lf 32128196263)) (node (lf 59089609) (lf 7893279110618152) (lf 59089609) (lf 59089609)) (node (lf 124531) (lf 14311929716744) (lf 124531) (lf 124531))) (node (node (lf 9998691925767188) (lf 42768412) (lf 6697147621204006) (lf 9998691925767188)) (node (lf 65105048) (lf 7893139524179992) (lf 65105048) (lf 65105048)) (node (lf 47643) (lf 17065547169836) (lf 47643) (lf 47643)) (node (lf 17212680288444) (lf 16795916888106) (lf 17212680288444) (lf 17212680288444)))) (node (node (node (lf 69127) (lf 216361) (lf 11703822603276) (lf 69127)) (node (lf 44387977) (lf 66668158) (lf 44387977) (lf 44387977)) (node (lf 35395) (lf 38940) (lf 35395) (lf 35395)) (node (lf 64344805) (lf 52467784) (lf 64344805) (lf 64344805))) (node (node (lf 23122482308) (lf 214357) (lf 8175712672446478) (lf 23122482308)) (node (lf 23801973389) (lf 20421029904) (lf 23801973389) (lf 23801973389)) (node (lf 54367883) (lf 7471065300229150) (lf 54367883) (lf 54367883)) (node (lf 25028547102796) (lf 14595394670656) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 28494080644) (lf 26213891088) (lf 16241729263666) (lf 28494080644)) (node (lf 6588486161) (lf 12806265531408) (lf 6588486161) (lf 6588486161)) (node (lf 8600134121530564) (lf 14591099699240) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17075377129684) (lf 13487829714956) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7824008820896918) (lf 13425303909406) (lf 8175716430542890) (lf 7824008820896918)) (node (lf 25416263339) (lf 33325903896) (lf 25416263339) (lf 25416263339)) (node (lf 108187) (lf 7895890987624492) (lf 108187) (lf 108187)) (node (lf 31769153) (lf 8172413332232200) (lf 31769153) (lf 31769153)))) (node (node (node (lf 3359904261) (lf 202035) (lf 8314800625960972) (lf 3359904261)) (node (lf 6320051723) (lf 26221254714) (lf 6320051723) (lf 6320051723)) (node (lf 15696547384002) (lf 24984450076) (lf 15696547384002) (lf 15696547384002)) (node (lf 27037223) (lf 34146942036) (lf 27037223) (lf 27037223))) (node (node (lf 27824823947) (lf 218465) (lf 6626776460582932) (lf 27824823947)) (node (lf 14911036971) (lf 34124347408) (lf 14911036971) (lf 14911036971)) (node (lf 6020121941324106766) (lf 7260508821941278) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 12885122300288046) (lf 17481623705672) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 19244814706696) (lf 33328787472) (lf 15970877886544) (lf 19244814706696)) (node (lf 10774259678340642) (lf 26863505424) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 111255) (lf 8952246255009832) (lf 111255) (lf 111255)) (node (lf 127609) (lf 28364587050) (lf 127609) (lf 127609))) (node (node (lf 87715) (lf 15419379335208) (lf 8386962519522364) (lf 87715)) (node (lf 8740166173) (lf 8739900922829848) (lf 8740166173) (lf 8740166173)) (node (lf 48719) (lf 8738254608165934) (lf 48719) (lf 48719)) (node (lf 198921) (lf 12940772145160) (lf 198921) (lf 198921))))) (node (node (node (node (lf 75403) (lf 211225) (lf 6697968228399112) (lf 75403)) (node (lf 24607806119) (lf 12530341407790) (lf 24607806119) (lf 24607806119)) (node (lf 8471207455) (lf 44060700) (lf 8471207455) (lf 8471207455)) (node (lf 58947) (lf 8740316192483374) (lf 58947) (lf 58947))) (node (node (lf 71179) (lf 200005) (lf 8316449893414924) (lf 71179)) (node (lf 6588487181) (lf 17069305270307) (lf 6588487181) (lf 6588487181)) (node (lf 14112033289) (lf 30089975836) (lf 14112033289) (lf 14112033289)) (node (lf 61198025) (lf 7473267544726582) (lf 61198025) (lf 61198025))) (node (node (lf 9575649051678728) (lf 203119) (lf 12941583743014) (lf 9575649051678728)) (node (lf 25682075303) (lf 17477328719888) (lf 25682075303) (lf 25682075303)) (node (lf 10892382737) (lf 7473264323501086) (lf 10892382737) (lf 10892382737)) (node (lf 62771889) (lf 28364553770) (lf 62771889) (lf 62771889))) (node (node (lf 15481371) (lf 21918923804) (lf 6909078220601380) (lf 15481371)) (node (lf 48058007) (lf 17062862796824) (lf 48058007) (lf 48058007)) (node (lf 56994505) (lf 7260510700989484) (lf 56994505) (lf 56994505)) (node (lf 66975419) (lf 14522670142502) (lf 66975419) (lf 66975419)))) (node (node (node (lf 18106885) (lf 220447) (lf 11014211902476) (lf 18106885)) (node (lf 6587435529) (lf 99904) (lf 6587435529) (lf 6587435529)) (node (lf 34275679903) (lf 23370685468) (lf 34275679903) (lf 34275679903)) (node (lf 117349) (lf 27697650746) (lf 117349) (lf 117349))) (node (node (lf 10342373899) (lf 218445) (lf 14315163262990) (lf 10342373899)) (node (lf 14641547789) (lf 15421668114516) (lf 14641547789) (lf 14641547789)) (node (lf 31327621769) (lf 7048715393062942) (lf 31327621769) (lf 31327621769)) (node (lf 28087851) (lf 17067426224186) (lf 28087851) (lf 28087851))) (node (node (lf 11416119827) (lf 213919) (lf 12255731147824) (lf 11416119827)) (node (lf 8386960926004390) (lf 17065815596048) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 58963) (lf 44073000) (lf 58963) (lf 58963)) (node (lf 8813030826419378) (lf 21511579148) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10069194215795726) (lf 28505319452) (lf 7331290957248550) (lf 10069194215795726)) (node (lf 95803) (lf 11977606847512) (lf 95803) (lf 95803)) (node (lf 63051) (lf 7472853885685804) (lf 63051) (lf 63051)) (node (lf 33353279) (lf 16246165788732) (lf 33353279) (lf 33353279)))) (node (node (node (lf 18632199) (lf 204075) (lf 13490529011724) (lf 18632199)) (node (lf 23800924809) (lf 26220199990) (lf 23800924809) (lf 23800924809)) (node (lf 104131) (lf 65073180) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 34143796296) (lf 62245573) (lf 62245573))) (node (node (lf 73231) (lf 214359) (lf 11291507836948) (lf 73231)) (node (lf 25412586125) (lf 21214279696) (lf 25412586125) (lf 25412586125)) (node (lf 10354461197) (lf 25005945886) (lf 10354461197) (lf 10354461197)) (node (lf 25028545517612) (lf 30089975872) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 6565383) (lf 17936) (lf 14318926078012) (lf 6565383)) (node (lf 10700453750265896) (lf 17479207775248) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 45639) (lf 13766463885352) (lf 45639) (lf 45639)) (node (lf 33353319) (lf 16236615345676) (lf 33353319) (lf 33353319))) (node (node (lf 30241275545) (lf 14594742986782) (lf 6626917657633840) (lf 30241275545)) (node (lf 25684694683) (lf 8738526533284888) (lf 25684694683) (lf 25684694683)) (node (lf 8811378329097370) (lf 8952246791880748) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199939) (lf 5991119685426184) (lf 199939) (lf 199939)))) (node (node (node (lf 9808654857) (lf 210231) (lf 6204150601765900) (lf 9808654857)) (node (lf 5372023466279846922) (lf 17067437518906) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 15696546595972) (lf 17067426214940) (lf 15696546595972) (lf 15696546595972)) (node (lf 61197991) (lf 7049680686969910) (lf 61197991) (lf 61197991))) (node (node (lf 11978432910470) (lf 202083) (lf 7331838297147412) (lf 11978432910470)) (node (lf 14914708015) (lf 41434128) (lf 14914708015) (lf 14914708015)) (node (lf 28105873039) (lf 8949358694788126) (lf 28105873039) (lf 28105873039)) (node (lf 62772943) (lf 8740319682144328) (lf 62772943) (lf 62772943))) (node (node (lf 19253271209992) (lf 34142485520) (lf 16386952846444) (lf 19253271209992)) (node (lf 32664022707) (lf 30089975824) (lf 32664022707) (lf 32664022707)) (node (lf 126663) (lf 7471067179277356) (lf 126663) (lf 126663)) (node (lf 65400553) (lf 28366684210) (lf 65400553) (lf 65400553))) (node (node (lf 10280713976038404) (lf 12530072972332) (lf 8387374836385852) (lf 10280713976038404)) (node (lf 21723960596508) (lf 8951419473799192) (lf 21723960596508) (lf 21723960596508)) (node (lf 114383) (lf 13767268139054) (lf 114383) (lf 114383)) (node (lf 203021) (lf 16239307053064) (lf 203021) (lf 203021)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x494828e0a488de2388e8e09482562cc89ce26f8e722e291d696cc2fa3facfea41365af3a3828e496cfd649665ab0f98cc210665a743b926242e4f730f9841a330a57a95d8f633d88b9a3dc65a322d88fd967c0de2c2659b22b88e23a39146495d242495658736c86be964922595de57a81ca56a8178c9e9618cc281a840e7ea89d26c7859680aa576930440f0f9809616f840d930cd720f78146274a4c1961e57a81ca56a8178c9e22b83e6104841a16585be1708056027a02a95d9faa81a9fda0f7814635c89d22a684fe23890b249d913995ec3e6332a57a961a0461658411965c0d2115659349e90dd963c5e210ea0360f985fa17da06e7f28166916658b113845200b8c5a14b658795ea5821668cca16783e61069faa81a80a6027a05e7f689d20d898ad960ccca95fc3e6104657b33283e61048cca10e83e695ea57e1758096106657f80aa57a81a8d7295d83de16fa56a7eaa05e05189d2325a4c393084fd95ee02a33283e6170a04695e877e1e2a03a93e8022106657780a843a80da4a217aa5760349fc995ec5c67ea85c2811a02a0f78cca10ea0360f9841a006809e7f6a57622887f195de02a10ea0360f985e292885ee1158d0a81b65731df880592ec3e692e653b94e84fd94ae02a118843a12584ca805a4a28198ce210ba52a13f52333f7923195bd276426656b0f980a63338419958c59e95865674268fba4888db1958c4ca10e8e69362d20a36264b705681a5428cfc6428540f0f9841e333a05e330a06a10ea0367ea89d2503a4b5957e54e35c90c6481cc423f79205956cf5281c4aab36d89d22aaa05d955c5261678e69954c8ba0358a123418925935c54215ba4d680a654f35c84f9952c7268154d8b3498eee7fe83121db4d873618d8a2ef64d314c843a934a03594ce02a14c846210ea53280d65471afa5434269276436503b0259faa007843a80d83e615a8572811a06a1eb903994fccc2107653b42c8fba488a44994dd0b23ee90da22886bd94cc496132a016928a066338842e4278fc242da4d393484fa7ea8d72171a06994bc4e6118843a80d83e612584ca805a4a28198ce210b909e3f090b69349faa025841e330a06a35c854213e64d3051853e13d443b934843994ad09e949d27a42d650b12483e618ba5261058c46312a509949c01a007845631685253a2ce8a439927649350f309686e93f3cfce43c47f30d8814615487f213da5164444ffb9458ff992fc3e692f652322d80a633388f5947c9a227b651b22d80a633388f940ecd8e14a4fd73f59039945d27642c651310b86ee943d09e49e90e9942c45693fc02e14964d30f985b216a85ae161a06a8119faa80aa4fe934a05e33384ba106650748b900347690013ffcffe940d26245064d316b9faa01c85b281a89d232588ae16aa046161a02a93f814635c83de14c83e612e841a3138cca81c8dba488922a3ee8fc642c914214088e21df878a2a6a03a9349fd993fc14635c83de14c83e60088056029809e8179fda22b8c9627483620688ffa3ff8fba3f190b24508502238877e1e28a9a80ea07293ece7a1c3443b12e83e693aa05e93c843a10464f718c851d10ec09e7f680967ea8056008801e22b83e63128c4e31f8cb63308cca819a06a81c89d22a688e244e91423ee8fc642691fa48a843a80a8d721568db910ec526178863a18d862e81b9fca8058d6e33580ba0f68c4210e8e761c4870a80e64f312ea4ef0f9840d93ac3e60298cce10564e748aa4e34989089937cc9a01d8401936cda205c8529935c7ae81164d309b870d503c1661a48d1a503841e3128cc2149866639764cf17d85fa7f2a06e932c166931cd9a14964c336d90b249d922192fc7a292ec7021c18022313841d92ddfaa7f2821a59564b30f780ba182843192bd01292ad28641a605b32f8f5d083cada41c926e46f420b082802e083602f39e8ead809d6a65eb80f672e5fcf02d8ce210c5fc73828c797efdfc67ef9fce184a02d7efc6261859fbd7f1e0267f1861a8164c172fe8c163e38bb228564a74929165928e01680d85e680a649f2fe8a862ce8b09926cbfe91a6497056a49316381a5255c96e2558b097aadea67aa8b09923cf463d08c79922c34a014499b3388435263c99a2b9898d2aac8b62aa8cc623f4d973658d922ef4d3749f91a934ccd3630a8d31921cbd62a8836a920d1ae49b905991fcbce0da8c0e91ed05649f91e191dc9a2275647388684ba8a2519782984ba82c4fe73f9919591bcf3214288021f4646b2448a21919cf3e3e564633008ee23cf8f9e19987d1917e03280485f280f645b366852d915cbf62cd82ba0e282fa914d06a4a1903d913d07a47c928d1f2cda22ef47c71f28bba1f1644b35c8db1911c2da0d183b963ec672117586f91198fa1f8986d911c7e61fb9b5d910cbf60cca431375cdc63758c7990fc34e0eb643b049899190dd4aa5298c7990cc82290bc2c60e0642b2f28a4e2756427055815e2ef6423027841d907c26e1c2641b0f583f9) (ReplayFast.packedGroup 6 0x48e800e13dc67681b8dee278899a08040138058256132a06633883a610ea4a280a87fe118850e004877e1e28806811441f0e9a02a0f98d7235ea06a81b8cc210740130f784fa13d8c36001801210ca50e1bd450f0e9a02a0f7a4d223f878a051a04616f9fa9107c41e19d80961434c2f0f7909a42c843200184fd2aac01601a9fd9003cc2e2aaa03a003803e00783a610ea4a2805a02a0f7825611883e6132a0661078ce2313842e1c4870930bc00e04f801e0e9843a928a02a0f787fe0f98c2d2aac00e04f801e0e9843a928a02a0f787fe0f98aaa30bd09e3f090b613f8d7294fa0692aac13e439800e2aa801e0e9843a928a01680a83de1ff825611883e610b843292c87121c5800a7f2a05607a867681b8d7a13f90b642e8fc23f1923a43b8dea3dd888a1df86f639d841e332a071003e0160958d8a0e9843a928813e003a03a23f90ba3f190ee42d8fc248e909e42c8fba48290da2aaa01680a83de1ff8256118a03610b843292c87121c5800a7f2a05607a84ca19da06681b8d7a37a86be3dd888a1df86f630b8fa634948ff0e9a02a0f787fe93484fe1e28d7281185c281a416342e90a292c400f439902e81182561028aaa04f804600f801e0e9843a928a01680a83de1ff84620f99e6a79c90ea10b843292c87120039fca1c0870a05a81621df8f421f48e6e39e8bbe13d867681c90ba81b8fc635e91fe3108c9e8178be623f50eb0e9a02a0f783e64278fc242d90e9439e016362825540bc25604f803e0e9843a928a02a0f787fe170a06a35c84fe42d8fc2427902e1c4a52940bc5c281a82560e9843a928a01680a87fe11883e61c0870a1df8e6e39ea0723248d8a0f78432003a55d2aac13e00f83a610ea4a2805a02a0f787fe09583e62aa9436132a066338902e439a046170a06a35c8c8213fa52a42e87123f1870a47f8e6e31050e740b8aaa00f83a610ea4a280a83de0f990e643ae4d21df87869528701439c2560e9843a92887fe118a53680d502f2aa83a610ea4a280aa03a397a0461e29bc60d58fb73cc87d5397c256132843a1708e69362cce2132a0652aac3a610ea4a21eb47f73ed80151ebc7fe6bd46ef19580d21498c5a11746bb17f86bd143dfaa1ff843a80d9fca08696450e9c7fe095846210ea0360f98496132a01681983da33883a61dfa58e1bb8d9a1eb8596166a0467ea850e14b8662199a0567f2889602e821a10c909a49d90da1ae450f1eb859a0958496805850e0598aa91ebc6ee36683a61df8256132a0661ff83e614a801e056940d1bbc256132843a0e9877e0f986ee3978cc2363841e00785291bbc59e36243a709584ca10e8e660e9a03a09584ca81984968058ce20f687fe118843a80d902e7f280ba17d84324268fba44486ee198a0564399b121eba04622587f5439dfca10ea036166850a7ea821a5a246ef1bb859a2aa502f3668256132843a0f98166199a555362c43a09584ca3974aab7ea843a80d9fca08685f659b499b0e79ff91bbc7fe10ea0360f9a4ce6bd43a7095849680583a61c5a056132843a0f986ee2668096056841e3128cc21498662397499b7eaa0661ff940e6c4809e1e99fda811836261846ef95882550e9c3a609584ca81984968058ce20f687fe11883e61bb90f21ba8c2e30d8e767f6800a81c809e10d8cca107909a167859a3eea06a7ea92222aa43a709584ca81984968058ce20f6846210ea03643a8fc242783a681585f21c5842d0e9c256118849680584ca8198ce243a8fc2427902e0f6843a80d83a61c4842e266a58e17d80ae2179fca05981fd0e9c256118849680584ca8198ce243a8fc2427902e4398fba488920a1ff843a80d83e60e985f617e9fca81b81663668526167859a81a9faa3208d2a24a8dbe274a52281743a70958462125a016132a06633890ea3f0909e40b90e63ee86e20f687fe0f99e6a10c80ae02e9fca0599bc650e9af61ef8406167805281a8c8236282720e981fd40bc3da178842e10c871602ea0561979fc91ffc256118843a80d83e614c87fe3128cb63308cca819a06a81c8572150856e7eaa02a811815a149852a178877e93587a680ea0560f88e76125a016338871694447ff14c843a80d83e61ffa04615a902d40ed0e63ee924e3a347ff14c83e61ff805610747ff14c843a80d83e61ffa06a15c902d40cd26248a47ff14c83e61ff902f7ea80961074f730258e730f9841d1b2e5421b249cf22b8c9e2a688e11ffc53226f9fda1ffa55926fc3e690847ff14c843a80d853e80a83e6363841e10ea03614fa02a14c83e600780a640e852a817a03a1df88ae3278a9a0f88e7609686f64398fba40b913a0a3819223842570f9825614c8412095843a80d8cc281a857215b9faa103a045095e576811a57a81c8f7200880560259faa029a05e02782567f647fb49d90e5095ca9a327836210ea0360f99e6e79982561ff87fa225877e81589be96b825a80e87261c049bf0f98e6e39da03a1c98709095ca9a32788ae4458fc640c9142)) (q (ReplayFast.packedGroup 6 0xda66433a08f6198fce9a31e663b2f582820aea06998dcee294b66332e68b9e1f364c7301a4c598bcbfa985662b2818209989d27e442662329e88c62a7661f02081ad986d28643f66172d48c1d984ce1e98351bb4a191ba2b6660f3b58ede31e660b1b88719981cbfa29b8b4a306513344d9131980d28a97fd24a46465fb03d82f997dcafe26465f30a082f597bcbfa7f265eb301886e90f64cf923885a1f387d21bfa4cd979cd4a31ea5e33708f2e3d765df32d8411976cb222948c0d975cbe62ad4fbf2a18fbd41fd13641f65d349b9101973d26e41165cb3b38ec631e52630628b3203d890679082fa2b6903e4a191b9494d26249465c73848a1593fcbea0d08c0e47792860ae883e93f650f9439069970cf3a3cd8c7996fca8e3cd8e7d96ec61a8f565b73008f3e21b8f9d96bca862ad65930b1a41d805d12e8058385963ca862ab657b47c91ed95dc2ba2c782f509bc26e1c065730cf87e60db65630dba55f7f6904179ac3320ae9e6a0e0655b91482f5955c2ba907413b300887e3858f9904dc1360068139952cf2694fcbe23d96037352a03594dce1e3888c7994aceca3008e923a78f2694a60570a08a7a81565333b2a52f3008f263e4652b3e3a51337e8e0631e650f4a191dd93fd06a0e064fb30183be7f2606b2c78a7a81a64f747ba4d747c912d934cd8e14952834a19281933c51a31e64c721782e290f64bf218925d928cbfa81764232448995907cbf620583420e0607306280f67e2606f46a915f49f915d46bd26e46b606b2a982f6819d1aa49f9041817cb4e7f260572a9a03b46b926e416836d80dceca3008d3a31e8f3a37e8f8d80ace923a78c79805d1f241e5fdb49f90557f2cbe23075e7341a92864475e6f0cca44279ac36e799d06a4a1905169ec2ce90f43fb01f83f950ecb360be5437056865a931509b041909a49d8fed503cd123438b09497cf3e484cee23e44fbb3218ef234943a70fa8d120e942570fa82561d08b0a3448fb9095c3ea114876a3b3825547fcc6e31680ca115514b02481b5445c15a06a511322786bd1b1c6c6437927a4898db143bccb22558d69422d08a498922a36c50eb0fb815a1688529439c3d61e4854e95350b7363815a169852942ce59242141bb056a4f506cc1b200781b940bcd0a366a4fe1174fc70fc8fc53f8cd7a186814a13f4fdf1908cfe12aa595305cae62ba8c153f1c26e93e4fc3052860a13f4fbf2f78ab53eec0de11547ff05987fd36ecd6e36e4e5f30c8db5362c8ae27488e130ee42606d4c2f94590812aac01a07f499b0fc8e7a1c248ff47691491ffc63614947f395b9081100c3d610047af0c487791c5da7e69e87e660f450f3e08de913ec53220144f733d8c7910ec8ae2a688dd10bcd6e36c441f2cf8b090e9c0de11642573448b09003c256125800d0d4cfde497424f4989211004c3560d48051003c3a680a83de1ff8256118843a80d9e6e805a4a2132a06633880121b8824e107a04613d889681587260039af66c3a4ba1df886621a84fa65b9b3242d82c63b08fc21c6909e440a4b23f890720e2400f09584621ff83a680aa01610ea4a2132a066338824e30b8fba488800e171a06a3208db1003c41e811843a80d84f67fe8896815825611887fe0e9a02a805a4a2132a066338824e00383de7ea814613f90b63f0909e48e843292c80ae7f2839e10ba06e37b89e2080442f8058256132a06633884620e9a02a10ea4a20f787fe0939faa05184fe42d8fc2427a4b27f2a036107a04613d8896815867610b44f709584621ff83a680aa01610ea4a2132a066338824e30b8fba43686be80d441f09584621ff83a680aa01610ea4a2132a066338824e30b8fba436a03613d841e1af44f709584621ff83a680aa01610ea4a2132a066338824e30b8fba48285c216fa06a7ea8c829308d2a817892a948441f004841e1c9a4bd107c3a610ea4a21ff9af680a83de095a05619f841e95ca52d107c8263859b31093c3a610ea4a21ffa0360939af6107a0562279b15093c3a680a8d7a81b8d7281a8c3a004a01609584ca8198ce210ea4a20f7846217085c68119faa051842e13da05619d9fca02ea4b242790ea3f0824e09b8fbe2aa44f70958406004a016132a066338800e0e9843a928a02a0f7846280d83e61e18896934a5321fc90b61c49fda3f0826e907909e31c843202b805110be0460e9843a928a0362289bc9004e01609584ca8198ce20e9843a928a02a0f7846280e801242d90ba3f08fc642790ee10b843292c87160029fca81584f630d8d7a1bda06e1e286768118e5e1eb44f7805a03a09584620e9a02a0f7843a92884ca8198ce200490b63f0909e10b8716815a4b27f2843202b923a003850e13d825610183a610ea4a280a83de8058462132a066338a03a00490b63f0909e10c80ae00383e6397943a81180521e29bc60d48fb5143c3a610ea4a21ff9af6805825611883a680a83de10ea4a2132a066338801242d8fc2427842e1c5a05692c9fca10c80ae) (ReplayFast.packedGroup 6 0x748906268a5f29a7564306c86ee2f8a6061049b162fe83320de9a6259086b67b49b8a6de9b76820e5c6074818a1b7820a8205ed31ad80fa6e3928641aa4427b481d292fe69a091916249b90196dac6ee2f8a6062fe9b6a6e25ed36eaa4be6cf5b8f03e915a404a69a092818a6e356432fd837a698966a596965292fa5c6241964a1b7a36e590820a90c8eb60b181de7b4820d9aec4126c586ee69888322f88bfa30683322fd8a6a3e9a6b75999ba66e5a6b31ad81d20e1a4ae9a766af1ad81d2805e01622966ab1f7836d9a5cbfa0f08c1d991c90625365f327b8ac399f90112adcbda99146ef10483323cc86ee6c58ac29a5976e0aea6aa41a928640f905297c8b0e2c79bae2a18ea26e48bda2ad66ab0cc8bf691083826d088326dc9bbd97ce5f20bd9bae09da6a72d0942d9a5db169a59b727a466971d98ac32b09b29985cbda6e44ac31bb9b162d7a6163ea8f324fd93fa2b09b319a4c8c625166174fd93fa3eaa52a6cc4ac33008eca99e8f8e3c3a67238b87a23d846ef69884120cc86ee2b09bba2fd8fa66ef8c02971a4be6c09b4220a842690c8eb60b1a5b741ca5d21c864d343d8fd300591da3f44ac39348bce10486ee0cc8bf63cc9a6296d9bc2300a4be6d1a43220882c641a90724a1926e47791029719b0610987223ac8ac23e38c0e6e58e1228c9ba5971cf3281d65b73ea86ed934cfae1bb607721aa65d817cc02202882a96d9af9806d66a0629b99803d64a0629b392adcbe63d98ab61f782760db5e532fd885290b5b73300a4bd6dbcc026dae4be1da46ef6da9b6e6dc8c021bb5b736db8fa21daa4be6dc5e4f2fd884a90b4637244a5c5104c636104996d65edfda405525f664997a2fe9a622d48c1a57d86b628aa60629a997e661998203ea69a062916a092902744d9025104e4d22fea05e0ef9b160d38f32985885e99282e24978411461e5ce40644136988be22d38bfa3b496461ad81be3068a2a9818a6a04d976206c8246404901e4a1924a461912a79386de3908e5239386423c38f6a1d48e9e1f783f210488a67948f826cc5e5381da00e11ba019793de527939f962ef8b0a062899e24089ee6e3667f4a19185985e4d22fea05e0ef8765934d3921de576303c80fa5d842ff0fba4d10bbc2fe2b182ed918c84e99653932f88b872fe83be98546373cc8b8665e998e91893922e18636663997a3ea9996218876518dcf322e1998e918997a18d939399ea67d18dcb86663997a18d886a99f463718d87a22e1998e918997a4e4886299fcfaa66553932d793964e4889299cceca94aa66b3c3a5be80d64639189979997cc0296d4b8718d8b869a45e933ea9b312e1cb869a1876543fc2c2109a68e1c8a61a4474b8743f9b160d38c061f78f320b3a66a7a483b92dacb862da836d7a4c75e99e9bbe69896621ad81be6d08826229912a492901e7a481fa6e8a69e6e45e936d0941e9979e9199ac2ce43f9a626c58c0621788666d09b021a7842699c50ff99a9b1643f8765975e5ce44950ff1f790fd8dbc6b61a7964150bca8697550ff0b38bce698834e3018f323ea90fe99e83ba99f81be59a942e07e9baa6e69b0b2908bce2fa89a29a790124079286492918647a89ee2af8c0d50bd42e6d2a65e8db50ff3ea8bea698880a21b88666d2a67e6c288a6109911e44b928647c90fe47b966a9a58c0e9a8cac62b087219a5ca4e6e666931da8c066c5885e9a4a6966ee669f0628a36090669b3478b2e03e890628f894d9a5cfa64979bbd9a4c85e3018fae3ea925e6f0668f1a7881e229668b3e99bbd9a0cfae999cfaa6f066533b38d3a3c3596b3528dca3964aaf2c28f0e35689251bbcfa26dc463718d8c021bb997a6638aae0f1a4be65e8f32994997265e9a624e593923008f3221a996a1a784263eb99923b28f8e94a8e063d8845238da235994e67a918cfae6644aaf4e593923008f323eb99923b28b5e3e3a52a99946ef3cc886e0d387ce0fca46299e87763cc886e9a0834e1f383f29189b426c587d230082ce0ee81661bba6527a448e72398aad7a4da6259886b67a49b019a0db163cc886e99e834e1f383f29188fae1dd8f3221ba67a0d387ce0fca4626d187d230082ce0ee81661bba65269896661ad9e926c1667b3008eca3e465b73858f95918cee2918a5b5994c6669194637994a67a6f0999618da6829a1c3d293166831d986371d786358dbdb726989b0a7a4c6de207a36d18dda626dca67e0b3834e3018f326e69e9221983ba1f4863659a81b2062a112226a1157a4db9a6989b4a2d782ce3019b0a109966a1b79e9199fc6b659a667b99e9b15975cea2975636f109a36d99ecfaa6ca66772c7a5f199cd6621b78b5e6e49e9306c818a7a4825683d666f8e189ca83e666b931875e0f466673d8a66338b8f0d997c0d211366539949b723eb9bbd994cfa6994665b1098721995ca6692650d349290d1994cfa26da664f0a0836d932ce323da64633cf88620d3a64a1f4a462932664b30182e20d383b9991c18a))) (q (q (ReplayFast.packedGroup 6 0x447928641a928e201a12d4a3c18a803a432660510b596964a57d965690c8bda268906e79b927e09d91ce50b8b8a29e965d440c81a2fc87e60cf998e1d79b42440a4321a4907b41ea4d62295103663881a3c68bf22229b423b0a4320b1906e41c907a49f926e47c910a440928e1e687223e184e61088dda19f586f698888e8db86de201a3c15dcdb16698841243f91ee4e49b29497db666d799762fc8bfa2f88c1a0cc883229a964e6d5a6b26d451ef45691ee206880e82051ef9b587e62f38faa59a8bea1ada5da93d88a5456cfaa6d950ff6c58412698915a2b88aea4978f263e48f8e2028e1647b8b4a2d68b3e5dc9b5e61b9bba0cf90fe48496615dccbce3eb97726d89bb26c187e60a0869e95c975759088a547bda621049b16456925e3c98aea2b88f8e3848e163e4880a2c391ee6649b862ce904e0cf87e66c097425da80fe81797566ec576b6df9b7a65f8bd60a08bee79a5757817998a6bf9b9e077a4555d0d7565da97421a78bee805504f384975e6d39b5a6d580fe0a089066d482ee28b88c6413894a44d91696e1ce166e1986e6ee833e43fa6ea484998d664cf262ba8ae23e38e123768b0e2d48b466e09bba6eb9ba23478bee2419b9228b89a223189ea9ae8945497d9922d2925d419d1364195b876d88fae6d75993664a6829b6a6d22ce9bb63e997726e1a42e6ec5bb75dd9b8a6eda42f03fa05f2f582826e3c2ee957a571664cb52497515b6c58412698915a6649b3e6e38f267eb9b5e61b9bba0cf9662484a6e643f5faf3eb9b2d6e5c7de3d959936989b1645684126649b9647b9b466e09b5e663976e2cc80fe0ae82fa914a41d6e5e6829b49b472f8a695664d15a6649b033c9a6c543fd76e6c09b422048eb643f599369884126c5915a9a08c069b6a6d22f88c1a04d81b266496666e597726f086b603c818a2069f967e886de21c8775664c1b23e997766e2966a80680fe34786b67eb8e527e5542759a86b659a88a644a924a407a51d456db161049a624569b8e81794266cf9b5e61b833e598db3e6d7998e2058bf63c98c029ba8f8e3b89b4290c966290b9069509cf262fa8fae50a94266d8999291a833e1f988166648f2692fa65e21d9b4690c906a599a42f4a186b690b65933708c7992fe6e26c1906a1a7928690bd11e229605f4e49b2a1049b164569b8e9b98f264849a622f38fae6d89b466c1833e1f9a68e448927e4158372599818a6e55ba7386a0696e3d25e6cfcbe2981525f497a6666ee525f3eba689456db161049a6290ba6b6300915a6e09b4e2f88c1a4e4833e1f98a6a65f96526de8bf6205a6ad456e6b63009b161049a629bb8be2306939229a925e2fd83324569b625999ba66e588169ac515b0cc8bf628a8d1e2cba6f23ac8ee2817915a6cfa43241a92864479b8e22987e65935b3f6cfa4be592515b1ad964e596964a241a5920b1906a41c928649b915a440894e11c8721817cf26208a05d9bccf263008f8e38c88063da66ef69884126c5a42e6ca66eb2fd8e163849b026e8869e805c1de80566e73c9a6df21fa65d9adda621049b1690ba6b66e18fa66e266b769884126c5a6da0cfa6d22fe8be2306939228a8a6a4978bf6205a6b63e9966a6ea86b692fc1d292f66db6d88fa66d966d39a29bb965ddb5e4e4997590be68247bcf2647b8fae6e151ef3eba6d20cf87e69b98ee22f38bea6d1880e47b999290b906a4a191de9ba51ef300a6de3e58bce2fa887e9b6912e47c91ee9bae5da59966df3858e129b6a4f69b766e73008bea3e48f8e2028e16384a6de47791ee4a191f241a912e9b692123eba6e36649b066e981de0e166df2c88bce2fa8fae3038a3a6e966db3eb9b069a39b459b5cfaa6e266d33eb9b619b3d05a97382ed9b2cb5e3008f263b2a52a3e38f0e38b88063d866c7484877592fc0fa92f646b3008e122448a663e38f9691a8a163b8888226a864a9838d4e39966c336a8f699afcd1a3bd5213301887a48466bb99f915981acc0607ea469464ca7a2a846ef0628371104c4120de86ee2f8919281a8b4e9a5606b6989b1646484121bb8be22fe837a981a6962baa06a9af882a9ae66bf3cc9b2e5d69b326c6a6ba3e380fe384a4560779b219aedb3297ce5c66bd606b6da9b157b4c28281a5b6b3e99b2d464db161bb84124649b6a7b49a61947db8a806a07703e82497b4cbfa2d48be23068a6a81d96463cc9ed2202882299ea0831d79b4981dcf321ada36e81d96696dada626c586ee464841220c8b522f88bfa3068a6a6da96467b4c3322fd9ed24a1906a9108386074875e6cf5ed34049b226c781d29a75b6b1ad9645590dfda448519310483321bb8be26c58b522fe8c1a59091920de9a6229a81b26da96666f09ba66e586b68205b6b1bb8b522f88bfa30684120cc9b1659091922cb9b69464cac62fd88320e0907649291922af8a2a2fd8a6a3e996666e99b96074a51d590c6ee2d48be22fe8c1a9ae8a2a1049b161bb8be22fd9a629818a6a59096666e19ba66e586b6) (ReplayFast.packedGroup 6 0x156a4c118dca6618d521f2faa5d90fecca60fe52030fba58947ecc8210b41bb16381b93f0c3da3f04d8b3258d8940bc3ee40b50f30f890f147cc47a7f351db0f7a54d475c3d693743872fd838544dc3ea63e46f30f886f11bdc3e21bd46eb0f886e910cc3da10c44ff0f784fd140c3de14045070f78505236c8ae23648df22b88dd238c8ae23849ef2fb89ed2a9ca7a2a94a9f29e8a9d0e3cbf60e3437f2fd837d0e2cbf60e24f872fc8f8527ecbee27e49f72fb89f527acbee27a49f32fb89f10ffc3d60ff510f44d910d408d1f2408506347c906144fd27a44f508749e9085474d27a489517b4929179407d24a40750af49290ad3fdd26e3fd517349b9269454d27e454515749f9171446d28645542634a18261053d28605351074a19105432d2864324fdb4468fd9473d11a49151cb446921d453d11a453490f476890d468d1da468500f476900d3fcd1da3fc50374909035310d27631047f749d87f5471d27648d500749d9005310d1fa31051c34808c412e2d1d62e251bf4748b89455d1ca2e251534738b892b6d1c22b6502b4718ad93fdd1be2b6490f454890d3f6d156243426340a8261053cff605340173f680153f2cfca0055b571558d720f7a5396d3cce210dc3da10d5b030b183832fd83816bfcb2a303cbea3035a7b1ee8522319851e00f870d664c2ce0eb598f2fda431239cbe6239598b2999ba565dcf26997426f0fc826d61bcc027f249cf01e89cd3f8c3de3f847ff0fb87fd5dcc3ea96554370fb94355dbccca80b576b300a4655d9c3ee916441b0f9841923bc8b623b48fb22d88f939fca8e39f42732a48271105c3e6105445b0fa8459117c3ea117451f0fb851d308cbfa3084c1f2fe8c1d306cbfa30644570fa8455114c3ea114444f0fa844d2aeca862ae4ab32a18ab126dc8be26d48f322d88f123dc8b623d4a1b2ff8a19309cbfa309492722e892514bc3ee14b45230fb852114ac3ee14a45270fb8525287cbfe2874a172ff8a15288cbfe2884a272ff8a253e7cc023e74f8f3008f8d3e5cc023e5470f0fc870d1c2c3f21c247030fc87011c1c3f21c143b730183b50eacc060ea5763301a43d0ebcc060eb43b330183b13e4cc023e44f9b3008f995d7c85e99257433b5a5bd42dc3ee42d4fdf0fa8fdd598c3ee936565f161a509596cc0691143bb30183b9595c9162c256530df8b8227b55a72d5942f3568f0d509c08204a48e72a18eaa239541b3aa8e9a94454173c99211502cdc2983540733d8d694a3cbfe2448b09497e62641b413b3b28139450c9622c2503336d90324505167459924a41282ed46ad1aa49f90420bb517f47c917d457c90691d894a457917147bc2ce97a516395882ed442c3be93151032fe83be69e50ff2fd82ba0e0504f2f5828295c4b0f0f9a5dd2b8c95e04d44133cb8f2a31e435f69884126c5835e2c390fe2d78b422d58b4e44291023c98aea2b88f8e3848e1699e880a2f3904e0cf87e645892125d0976a03fa05e6bf9b9e6628a3a93f516343f835e2d78765456d26e4584aa329e828295ca4822a8510b6e09b5e6eba42e5db51034568faa6ed435f43f9b161049a620d78c023c98eca99e8f8e2028e16384910a3568f0e3a08ea2440925e1d9833e1f992121c996625d08bce2caa056506941699c51033b288063c98c023e38e1699e875e22091021f98f263b28c023e38e1647b88ba4fda6c9442da626c590fe0d78f2699e880a3b28c023e38412501910a497833e1f9928e4849b469ba998d501db16302835e43f8f263b28c023e38e12381a67a1049a62442925e1f9928e48483c62019f061cd87262c288ba249803699c528f10490fe0d79a626c5910a1d9525f3c9a67a501940a99c87261d9510b3c98eca3008f8e385a67a44087e6201910a47b875e22051ef0b38b0a2e48f6a38da36e7dc510b3c98eca3008f8e3848e0622e892600da6c9440d406502a6c941acc7a80a8ec63c35057229a5d60be5047372a5910d7c35e6cf901b6c59e926ca435f43f9b161049a6241a91020d787e64069b8a5dd80fe04d81b280688067e7501b6c590fe698881a4069b462f89b161f99a6243f84123018c1a28a8136411880641596465d8a03e80c88721b750571ada36e569965221c80fe80f50471f990561ad9762229912644a926e4929046407824a062a00e5d99b760b08b320be50575699652595964a2cc80fe2f682c281782fa597904250b927e09d905695c501b6e0976e03fa05e6eb942e09d82ee410927e415a61695c435f6c590fe41a9a6210491026d9975e6d39b5e2fc80fe2fe8be23068a2a29a81365939b566d481b21ad8bda268818a7909f960928e42404901a4079fb64a1926e4928f823de91ca411912a2e282ee0d788a5440d15a2f38faa6e297766ed80fe50b82766e3506b69884126c590fe47b925e1f9906a6ef8bfa2f88c1a4e48a2a6658816509506b69884126c590fe47b925e1f9833e2fc8f1a206977261b91022fe8be23068a6a1d781b2222910a1ad88a6)) (q (ReplayFast.packedGroup 6 0xa2ee8ba15485768c868bb843854683b5b5311b84768c9586b011802a06d564f593986a0629b51a2dc03600ea60da2cccc210568af9ed8f61803e00e61968ab40991f5a29c65a11442af2c482ada28c18a09258ef63b819206196c963bd5d206398eda27c19206196b1a26c57e8c46897025a4ed9e4e79241b68939ac837d816cbe63aaa05a963688f7f68365a22e47a0dc54b752d94ba944688718ea8833668521a1fc4be93b6427909a816069687b330a57d44dc02600aa60d0ddcd0a44d43670d98b6e0dd687726184de26268732f98dca3aa8f5da1bc29e2ac686b27c8b66303686724fa475a18cd629e6685f026a85b05481a9a15d21a34a685339a8a06396684f0fa83e6138684b0278ab966ed9da3ad99b9a11c09e0298ab1a10c45e3b78d0a3e7683f3c9a83b94b8f9637ea60d1c7c3da0f8871d9ebe7ae478683741da5fe41c8bf607489063fd8b772dd89eda0ccb3a2f7a82f963a5ae028829da0acb9a2e787d1a09c18a292823da08c18a73249af26b80512c0ca222878b022ed83b9a07cf322ef681b3c98f6a6e78f65a05c0920268ab190fcde624189a290f8f856e7cf265029b9d922cbe62ac43b30b683b60ec82de92268139838f999e9c0969e9680f0548205984cf929848f95a02ca663848e65a01cd2aa00d1ca425494723189062f189459ffc34e0ec67fb2e7a46d402d13e4025f976728a3267342db0d182da0eb42730d18271142c50a17552432c48bd6293818a30392424788b824558d362769f962a967f734a81063fc92197f1c6ce3269fc643867f3056a7ef02081a99fac9a227c67e71a6a111827c18a231a09d9f8cdd23da6737102a60d9c4e52e3c98ed63d9a7363da655b0a08b1e0cca55945dcbe29e7494791da71245d915a3bc89457b4cbd60b09ed19f7cdd23d867db2cd80f691a420f241820d9f5c1de9dae76a0e367d3077a199956c2c69569b019f1e7c69f5a7d28e4857683f67d714d8562157a1019f4c546152a1119f1e7c68c9a0da154a30d9f1e7c6835856a8c467cf14d8566157a3b19f2c546153a3d19f1c53e14ea0dd9f0c09e9efccca39c67bb0aea55a43f4977028a5a1256c9762568b0933eccfa33d8b099edccca3ab67b39dd84119ebd156276677732ba7759eacdd206b67a733085c639c42f70b082f59e8c8c6464679f29a8c21169c5a60bf652794990dd9e6c91229989959e5ce163e667937f683719e3c7de3d842af943a74d0a9c2ae00882a59e2ca4e06292419e1cb5635689859e0c9a29dfd11a4145f973a09f959dec096069677732a8f61481c1fa28940eb48180ea0056773366865a149676f3938c199dae4fe27d67672e58c199d8c15a149675f03294259d6e5123e3675722f8bbd9d4c0fa091673f215a73d9d3cbc6303674b3848a159d1c8c68fc6743212a73f07383899cec83e0e1673732e8ead9cccd8231e672f3cf87cd388c1d238889f1146c51a1f4672b074823d9c9c1d20df672396ba58e3d7829a9bc670b3ad8ef50d2cf8e3e48dda202a70a27d41ef0d281ee0ea5e530cc9e519c7c3320e0671b2498b099c5c1d291967132f4a47690c8a9d9c3d11a45b670b466907e0e16707414a4aa99fa703989837d9bfe4aa0e166fb03589259bdccc623b66f337288f59bbc91228566eb0cc836d502cdca50266e326891199b6c09a23c66d7026a6d333188f99b2c1d20e166c72419b919b0c3ba9adc1ea07c805144dc0d244d66b39438c0d9abcf269a2ceca3e3668336a8f5d1bfc6fe39f667b062a151355cd5631e6673333a5a1999ca4e30362ef8bba24a11ba21d997e5fe47a664b4648d364788c0d989cad227b661728c9b91980e6c227665e720d83426c04e232e0837d387ce22387a029977cbe296564f7062a4f5976c87a0eb65bf23089d5966c09a23d5bbf6ef8aa5965cb4a307659323082762ac42fb0be8949962c9da958d17a417654f030812d94ec86e942651f04b80320a7650b3cf8f9193fe5fe41d64f72f69fda455836a937cb8227564db26a8dfe28551d3474920d935c34e0ee64c300f829d49ed07246392790becad20be64bf9838f8d283cd9628389b5921e65291fc4123d9646b0b082f9919c90627b646305481b5916cb4e30664570ae83320df6447477a4aa0df643f98089e990cd17a46c636f2cea5ed820c3aa0d38885815ccc623d602f2d38c25806e41a42c86cd805c9067f3c9a227b5fcb2e089ed09cc2da09c5fc7938a4197e5cdaa3d85f073c98f956e0cbda0a09b81470cfd24705e9332c88f579acd622635bbf81982f16eec43e1a25bb72f78b3a3065bb30299baf3338e716e9ce126e8cf263e35b9f5068f8d6e4c9a227a5b8f2f39afd6e1c0a223d5b83231919246d8fea99d5b7b0b0a6756d8cbd66bf91e66d7e5ce99d4d67359898d6d6ccb223b58fb2448985594c0860238ab14a1c0ce2c2527f34ea5e549ecbee59452773609fc549bcbf679a526b2f5a055492cc9e966524729ea485490cbea91f52373b0a461143ccd61435227) (ReplayFast.packedGroup 6 0x96b6a9b20a88226fa6a973aa8dca3db6a933c9a7e1375cf6a3d98e9a3756a8f97f91b12b2c9a299f911a2b29b915d4c096a154eeb3188c723baaa3556cd75203e95b199cc0a699c6a8b38c8f8daa1e39a23b51874618245aa0c09e106479f0f783e21e76a7f027aa55a9ec15207f6a771138452036940da9ccb3a3efa05647a491b03c9fbd107c91a1076a6f36385297a4c96a7a449ff27f8bbd046c91a0468991a9ad7fe23197dda69ccca16ba9a5a99ccc6a98c09a9686a5f3b88f99a96cd8e1486a573308e71a15ccca1064857a1588462159bf5a15dd9e20f9c4992fce1292f680b0598689243c90ea1564bf18da80a2ec89aa353a4bd926ca6692668bfa2f8e59a94d40a3da497732f8975a93c0ca04c6a4b0738385a91d6520ca6a43006801e07f645326881d20df943b93f89ed43fc8160ae90fe9149439a8fc87698d6a3b8cca7428e76a3722e8a8a2c26a33191863e3e7612b84a8a9a8246a2f3128c5a35a6a2ba1ea57e3328f5da89e3c68f68a9a87b40e324680e1a88c83220699bda87c9962628cb29686a1b030808204c6a173c98e163e3537f2d6832a04987694d5ca7a2f49151044d37a4df8051043d35a4d58051000c10e0008111a84c2d20458329a82c8669ff57632199761926ce1a926694b3c98f929848aea81667cb3b88ed61c258e3206880e63867a32f4a7a1950c3eaa5258ef11da541593d8ee59346ef2f686ed9d0c5369f266eb0b1a74191acb3691a4fdb2f3a6e9098ca8209848b322c8fd9243c8b224368ff300aa099d7c4a69d768a7342a8a5a35c15aa35687f022a87d976c2e2976463730086350fec3d60fe41bb0fb81b9362c072362502f196902d992cb122f1a64947acb3aa3f49af2f8a459239cb3e23949232888a1e24889ad107ca861074a0f2ef816a28349df29389de47aa74da83c34e0ea68fb268a8f9a82ca8a22e8b5e3b28b09a81cb3a2f7a58da80c1924b869ff12f8415842cbba3da4b632d88b09839e0e684269fb3588e59a7dc3f6a26857aa2e47bf1ef8bbd90ecb5a22d88ba358a439a79cc022a288ba9b2cee2a79554f211a6c954cca2a9e1954e28c8a4654c554f5538a3a54b67af2f28a32268a7ae9d351eb45e91e9a7ce9f23eb8faa56769f3549a9ef3e895299d2c8be22ea7499e1c8b622ea785a22cbc6a22a74da7acb5e2a288ba3b4a9e70b58b090abc2ae0e069e322da8eda77d75641369db54588c654769b355a954a231958563eca6663e68ff2f78ab1355c1860629981351cd46355526b2c792697d1ccf23648c797cbc166366a8fd7cadf2e7d19f521579f297d1c53aa6c5f2f7dd9f2e1519f45a75d0b61a141af006802e06b69d3026a9cf32fa5a1a72ce0e3808c79a71d52a5488fa254969c37779dd63e89dd97a7c54a7a769bf33f849232d84160068455a6bc51e148801ea6b45a705685a5a6ec3f20fb87d547ccda631e43db0f691f1a6dc0ca04a6803a008d25a6cc5367cd68b3025a8b1a6bcc4a10569ab32da9a70258415a68c64a082699f1cc9e9733f84517a1e99e7a59e9e1579e85a67e99e7cb856a7cd699f15885767dd5aeb3ea9ae9a66ccae35a50ff0d090fd251cb2e251699732d84ce0228415a5dc4b6a5d69934719209a63c1063fc90916ddc9d26dd698b3428459a61c97e04c6983645991a3e8991da5fccfe11664e33f890ba93891d5489cc96489697b39d825a1bc697733f80ca1165c1735c84fd704dc0e7058fa270469733428451a5bc0d21135c0770181d259d694b33fa949a5ac0ca1156967032844da58ccfe115410308580b2040644f9138f85a57cba22e3a7e1a56c7f2a4b69572c89dada54cca2a53ce763a1694b115803a31e69476158faa617694358896363ea963d084c656084693f02da929a4ecd0a115443702d8435a4dc94234a6927196a925a4cccd634a692f02e8622a4accea10c69272ff8c023668d0a38a692305997659d3cb129d3691f6ac9aaa28c9aa5a46c432a45cd2aa44d1ca42a562b28c9629a43cd0a5dc42132ff8c0605980d20844fff0598656149419b01c88da3ff8199a42c06290647ff03780d2286459336385921ff69073358c8ea01a90301ba419950c0ba95068ff1998525950cce217d86c29508431397cc2a39768fb2418a3a27b5553555955201468f707e975da3cc082a1668ef2d08be63a8a58da3ac97232c808e23e672b28da729a39ccaa32e8f0da38c0d2a10650f2af8ad2303a50e0e068df844a32615fa3d1a36c52214b815a17748f70238cb225c88f5a35c59a9de68d3167a879a33d4d64cc93827b4957da32cbe696868c70098042069639b32f8cc63d8494729189458cbe33615da1292aacaaa06a631f8c7a3ae8d185368f3631f8cb853a157a31d8cbe32e151a399a30cd9a9d86123848a34684e85628f36123a30a122157a0e9a30c57615aa32da2fce1229c8e69839e0e68d0854a84d60e71548546839610b8eaa10a15da319a26e8bea26a102153a0dda26c55aa2668bf84fa34a152a3b1)))) (q (q (q (ReplayFast.packedGroup 6 0x82a832688c699b870a99a38fa251a66cefe33d89728918e4a8938c9601ea99910bc57a10bac7f9398401a66c6de3928e5214ca24e8928d6e2708db648aa50223689ce24aa99a8956c6313584b288d497325cac61a56e95a0ff60838208891b1ec54e475524b01ea25e492a279b1dc9d249268bb00b801e04c689b1ce8efe1378769925c59ea65514f8a0846688f514700b801e04a4fcba26a8ba160855683543d71d0a9750c9c08292541830c9898204d417b2a683d632788aeb1d840205e80163f2914e40d89ce064828d05ec17a06091460a36c772a688ae420908e42487f640d88fe0a3817e273428b0968289b1cce761bc6c6f32880760ff6c6b33f8f021d090ed403c14a3f881e640390c1a3ce85ea3c8989b19cbba0ee438b07782c60e26c6332c8d6997ecb3297e6c5f2f28a4e6bf6c5b030a80db15c3460ea51ab46aa7a1ae1e67e92a8332ae149d72f68fbea81827623089d60d9650f077882a0e1a50e50e525b0968a9a39d828a4968e8d451d146238524b2a68e764926c532458991b13ccc69666c4b00c803e081426b09a8359b11c16614b68930cc8b262f3a891a2ae8aa0906c4321b834e942976a2c19f2e0ee6c3f96a85d693b6c3b1099a89b0dc1661476c332a48a860aa6a472d1829aa916c2f39e870598fcbe6a1ca63e3d769373208ce2a4d6c2b134831a04a6baf08b9feda38c01e08168dfa37abada02c522a028529a10e842a3882de0ee6c271098629b08ce129ab6c1f022ac1b32d8419b05c0ba17d8431a37ec16a37855e158a13da37ec168498576a376c1715e857e159a111aebec16aeba0da160a8ddaebc56eaeb6c178cca0ee15aa349b04e22e86f8a9a8866c0f503a719b02c85a1db6c073b08721367cd9e1486c031b4a9ca3966bff99fa4aa9c06bfb2fb8bca9b86bf72688a3607589f2afccac29a76bef2f98f263d76a6ba9a97e5afac26a0a766eb293a6b29ba6bbb6dc8ee214b8d9e3e36b8b2de838da1aca42aeea86a477ab89af9cf3e3e36be3008801a1c28c5e1166bd71ccabd5af7c05a32089d2af6c93e23651db15591d9af5c66a125844d368cda21496bd30a0a7b9af3c28249b6bcb0d088160e16b8b0e283862b1ab89ae5e67e92aab959d4c6b69d4686b41da86a97f8abe27d4e23074a4aa99f9fca2028f9a3768e212f1cb122f146ff3b686fd9e8cb169e86a132d6aa112abe6522ab64272a1a4259c8cbe69c8683728fa83590fca2e90f5b832c79b816efcb1e6ef515f28b915daf1c1d20739c35af0c82220a9bedaefc82a59c6bbb2909fc9aedc1de2db6bb3175a5aa1726baf15ca0dd58cd63203d9ac1aeaca922a38709acceb323a16ba73b2a4cf3c38d5e1d95fcb99fa4aa074838a0e18ad27f2444721684469336acb073aac934fcd4e34f8c799d5ca8a9d56ba31ac8241ae7ca8e3ab514740d91452f1cbc62a76adb1ac86b6698468b06faad9111c4461a26b9b44f920dae5c1d2388ce222b489f59cec3429ce6b9303e894d2dbcf8e3e48dda202a86a0e18b6e2e08c0e99789f1ae3ca422f28c0e477a4aa99fab85999cbca9996b8b2db8c0dae1c9a29c0c1d29c06b8399f91de6bf686b41da4aa97f91dea1a673b073a739adfcdda1a06b7b2478b09addc84a0cc9b01adccf26a1c941a944d7429446b6f1fa9b152a9c2822a9404b009804a0a7683b3c9a872a0e6b6b1faaaad2aee5ae2ae8b3e9485bbb06f9bb9242c90a4706b676ac8fa26ae6b6302782a9ad7c8c65576b2b208ab2942ad1ce42a60572aca05696b6b5b027a4ed9a0ce829a06b172d6829aac56b570fc83ea1d46b5315b89d9ad3cdd22016b4b61b8aea94b6b473a686fdad0c472a4f6b3f1fbaaad996c90628b894996dc2c6212a659793c2c62129e4e109a5b5233c8ce4706b3b2e6aae596fc9a296f525f4978799acdc0c20144b672d98371acccc424936aaf2f681920dc6507aab8385067c19e9418db5acbc8763e46b2b20a9be1553c3425536b270618371635d8ce28b98d5ac8c82a2089875ac7c0d207f6a8f231aa8e9b16b1ba0581a9ac5c8ea594a816a1180a9ac4cc163848a6a2e58b9a2858afe3e366c728ba6c5275c9a295889d5ac3c0b6428a92948ed13e48e4f9f3858f9d9bfe6fe4476b0b2ef8d9626d6ab7230aab59c1c1d2268a7060dc583b60e86b65716b073f9912d7f3ca327f36b03241aad5aa3ea8eabd6aff231aaf5abed02646d6ac3268aac1abdcb1a2f48a9d70cce123859c31a18c85a10f86d61a24127049a861abccee65956ad707489a2ab56aef32f88edabacf26ab9ea162208f91ab8ce1a29a8a1dab7ca6a6ed6adb3868a1dab5c38a93faac1ab4cda226d6acf28da475ab2c6a60906ac78fc89d284d6ac328d89ed9c5ca4a268a715aafcaf63e34fbf2ce8fbdaaeca4a0926ab709d91e9aaccb3aa05aa71375c4123754f9f3b888763e76aaf92b8241305ce1229aa79e3058c19aaacee23e364d393486f1aa9c9a24d5509b0f680b64266aa33fc8105a94cf26a94aa15aa7ceaa) (ReplayFast.packedGroup 6 0x39d8c9205e8452115a99e1c4873e006802eb1c90f643e87fa23f835242085021418076475853215f8526312aa2e24a843a3a38a9696881b682f45077ba9ee643bac128868d8a924a0a5140ce7609686e2140ac7a858a2161848505140e2067bc9eee14090ee898879289a417b3248e761e28fde33f825a178863e18b850613f9ef27bb8c2e43ba26a2a6817a1c4877105edeee7bc8cfe30b90ee89a8076096a97e006802e02b817a06aa0ad30bcaee1cf89711e4d24a274a0ae16d81b113fec7a35c854e420a51643984fe052a175141e162885a20635c85051e2ccfe3bb8f023c28e8a178863e18b8c2a1e487120e9a97e036878930ae22e8b7a27ab1e8c2e43947930968e7630dac711e2c25a37b8fce39d8c3630a87921e2a20530dcc9230d4fcf7c79f222c24e8b3c28f0233f8452115873e0378daa3a28b0a3eccb8e2e88f5d3a2cdaa2e48baa3d74def7c39f0a2c24daf18987c72798dad0a2c28a1f14c2b1bd86ea39d87127c79f2225c428b3f78cfe0968c7e32c8cae32aa2e28c0a2268608e760a285e218f862e191a2da89ca2fe35e85070528792141a5a61bd428b2a6807a09684521158712032ac727ff90f61fe88fe3f59082237828a03fac6d1f1cfde33f825a392a1821f18d6a38f8e52977a6568bfa2f22798c2aa67a2da3e6862636bcf8270e4c2b18fa7968b68f82246de2a7748fae78947c73f7a1827c59f1233f8f023c2a30225c87121cf8732b1c82568b68fce178862e19190be89ca2fe35e814a1e485051e2e27a7bc9eeea54897249387121feac7106ec3d606e8787392a24d06ec3d6b1883261e1a23e068a2021b8878a1f1a25632b876a1de87120ba82d61d4891ab1e91d688c857e1e981ba82a491b01d825a420908e1fe90361bc828a39b8a963ab47c7b1883d60c981a2880878a38fa25235b8c9a1e1a23e246909648c8db215f854e82a87c688c491b068a2021e28e3e326878688fac7a475a23215fa0aa1f1ce7609687c61df86f643e83523a38a962a6a24632caa611f1e25243a81baa8b8dae890478b326825a3bb8f028958e763a1924e49592521fe908e4a4ac721bdac7a475877e88c853215fa88682aa25206ea2423e0880e3ec4787068a20201d8e3e8948e4a10ba24d140c57a475442f326842d068c91a140a1c21e181a1140ccb614081a2873872aaf88419140d65e24687c6871878a3f7a15a0528e4a8788e3e3948d72155a1e6877850218689e66d590c630a91ce37b47c724687871e187c5246ccb63a2891a88f4e8b16aa57d246ccfe3f7965e38f891aa6f845211585ae16a80ca82da172898a2ca7fb8216a67aa5e8ad86123e09681246ccb61b4a57d1f1c6e232d87de3a28cfe392965e35a891a105a9aaa6f801a178863ea5f87c63fe871243c964e3f3a0ca82b90be476491b38f965e3f78cfe1f786e214c85ae1b48452115a99e1c480caa8487c63fe90f22468fce0d890be81fa0ae3f8a0cd246c91a5ca4ffb1e0878a899491b61e95d224698413a2cffa1da871243c8fce42f8b0e14c85ae16185b282aa232893814635c85011e1cf021e18e893fec77e1e0878a890a23218c8586a6b4e8b32d841a95aa57e006805602585b2a5f8e891e1cf0232d841a95aa57e0068056025858616a85b21e18e8b895a24682aac7689347871b88cfe3f7873e1cc84560ed87c617886463e68e8a1e1a2ba8b1a262489a0b53a2e2da899a0ba489a2d11e1c782723aa2271c41a332d81a23c0a57e16a85b23d841a31da8cb63a2a23a1c9a242106a56a95f8056025a24614c858616a85b282aa23288fa24e0d889d20518d721e181a23fe85013a2ccb633f8fde392965e1cf87321ca8d6a897a2a27c09efe85ba2ae24a8e3e394861235c90ee8aca2aa8a98f8227989c201e8c9637c923a23643d70c9ac62872a2360f58e8a33f8cb6116801a1064e8b32d8cfe3a28d6a7be9ef61cf90ee256903a260914140edfe68a3a28a106809682c823227196953a2ccfe7be9ef63bb8f023c2a29e25c87121caa27e95a825a39da28ab1c8c9e2a68e890f5e23633f9efa7bda1ca0c9ac6288283d63bb8f023c2a29e32889721c4872a89f825a39dac7230dd0fa0d48e8525cc3a611680da2c243d7872a20a88d8326b1883d633f9efa7bd87121cf87321ca90ee8a1a27e8a289728a78cae35a892a256a28e30da29638ba29a36bcf9a9778cf73e08c4f73e9caa3eb9cf530dcca6096807627088da44e88fe1fe922e1bc8c3636b4973329825a2a68e761dcd03ab1c43d7872807633f9efa7bd845a1dc803203682eaa8490ee35aa28a3138c7e32b870a8a7925a89f4327b188aea2c18efe0c987420f5832a1dc43273bf8b062baac620c9832a1de493324e89c2236848f23f922e36b4327b18a236870a99a38fac6233d8efe88d8e4a893a25235ba89a89085e225ca24601e8c960398eb23468e521b4a24aa6589c23e0a2020c98dba698922248a848e471a50242b8df223689ce49c8a3e24c8ef6599432715f854e)) (q (ReplayFast.packedGroup 6 0x2295ef30a091917b6cbe69a98ea2a3b8f5e028a6f17b5d1a699fa6c57b2ceca9424aa72f58aa5774c18aae190129ca5bbf219a4d56d7c02e06a436b2f582820da5b572008f65678cde63e159a32f6818aab358432fc8bd629e833e4138f1a9df50fb3a890f95bcc6ae81d56832f88c19594d7560dc564f496a4aeab256330cc818a28da70556ceb8641452939ce8a4e9ac528715ca04d387ce1e9ab52730618249496c82aa924d473658d45494eb0627c5023408912d492ccb23c3523b6d79059489cb5626551f3332aa81476cc8aaf651d70d38f3e21b87d1473e3ae8e0860a86b519f10ca9123495143268abf227b417f374817d443c86e94c50fb8db83123ef50f71a8ac2543cc28203f91a943bc2160bc4ffb202a7969428ff9055c15606a50eb208881674350e700d804208150e30fc83ee1f650c367188c667450bf134832942eceb60b188362cb81d20d090afa0d838d40ec16a0814ffb3fe903a6788812667503b203881e668419b24f8199402cc029b242d30b492853fec816aca4fd3116830a5034fcf156a30d3f0c3ea0fb868127fc2d60b388810e8c3a227f4fb32418bee2cc8a7a0a08bd66ef82f23a0903e41291ba9298eb29918d1a3c34e8b29e904e419902937fdb72367a8823e34def9b18b222f2878936ecdba9f3a7428e44dbb8c9a34a150a311130c4c22c34daf37fa6ed362c90628f81d29da4d2f2d78eca0b38c060efa62e2e48b9a2e78b0a9a2a5520ea442f0ef842d33dcbce79b4c3f0e7a9a130dc05e321893e2a688deae68d2d30ac3220c18b09309c5aaa1f4257a9d873e0954b8b326857ea404a570b383bea83496f02182a91f1c9069f547935028e366e846eb0d386e91e2e65e303478710f86811dccbf6463919a3fd907eae246f321ba50a3e58b062bd8a0e93546eb219a46d037c0de115438b21ea531094c9ae2f88f263b2aa8a94a8f5d076c81e2299e720e2417f3cc88023da406b20589a22f683322fd911a2e29152414907e443918a0dca572af2a41e1e6a6c601a817e09481da3f88fd243046e37f6aaad147cb4e3b28f0d141d07a6c045032f79652a9c44ff0b884f30f483ad0f5c6be43890a2a4b43531f9ab6d058c1623f043273b28f990a2c65633f9771079ca8a2a38ba62ea91f106ec1ba58c80fe03c96f106ed5b25f541a332c88f905ec9c224e88d904fec620c983d6068813e05e81ba07984f21da84f20a28fde33f872a1cf9f02883a16e39490ee01d8c9a8aaa2a627084fe115802e0329fea24e822623688fe940909246791d6b1e835214ca25e9dca2b113fc62e19184fd13cc28a3f78cfe3c08f0a3a2862e19184f225c872a883a16e13fe25e8ac854e93844f336a8fb1079c1ba05ea23a13c81e61d9872638f8d5a394a02e890a2523e6a24a3e084fd079c4f2068a2021d78e3e3568e5280ba25289281e688f85029a2abe63cd8705140c4fe3e0a2421e88886192888a1c082ceb1544ff72f9cf62919cd113cce3e8948e521de876a1c9aa5e8908f82313842f2d48c25079c07610b41bb05e81a21e181ba0a281e63929f150a2defe1caaba9079cf0a33f89721ca8e4a8ab41bb3f78cfe392a2268ab9f127c5a18201d872a30ba976114a97e39490ee7ff85e218b864600c80ae8bca2e289ca2fe266893a0898ca605289e68c081e6402843905ec1a286fa1ce870872a05e828904fec620c983d6068813e86fa1c206e828b392a1e106ecfde8569ed67b68cfe30b8c9a06e845603280de7f48b0a0188f0a39490ee877a1da24e822627088da940919e0d48e3e87941bb05e87328758c9a7b59eda33f8c2e178862e191a1c6879854e43990ba431925248c81ba3bb8f02a53a1e906eded67b68e5243ba1de87689c236e417b3f7a15a33fa976114a97e7f485e218b864602ba1c68798e52153a1de08989e6403413fb1883260f581a206e8cfe0a2878a04f8cae35a817aa5faa121dd417b1e28cfe32b8d6a9778e3e3f7a65639487121cc8f9a05e84f217884fe858a21688aa21e3e089e624644ff13fa26633da27513cc45602b80ca141805e140851e1b884f2859a266189a27513cc25a0f8ac7a42087fa1ba86f213c8c3e1fd46e3858a216184a205147c51e13fa16288587c688a451f859a2661f1a275141dfde7f89fbe13f417b1e28cfe32b8e3e1cc8f9a3f78d6a9958e5218b8456032817a7fca0027fe8dae7ee417b33f8456037802e1cc8f9a1cf871232b8d6a995892a140817a25b850637b9eca36b9f19141c73e33f8cae35a841eae7ac69140e2d685fa2f61898f826f7417b3e6817a8b4a2e636ba17905ec05e32589c2236a502467817a858a22a08983532798a5505ec8fe424913a1fe825a47586ea14c877e147413f0a2878a3f78cfe09683e205e9f1e88ba18a7c88c2e43b8076326a2ea22b8e528be89c20d4a00602c893a236913a23f87fa1fd909204f814a475a27a14c862e14784521df871243c435333fa976032873211585e218b8c2905ec28a1e28fde33f825a) (ReplayFast.packedGroup 6 0x13bcde6afd427b202846209e8eee1d6876213b89ae6bd8a2a1a3975a6c382c26cf8a6a6c696466c79b222cc890603da5fa268903e412a61a99fa4a6b019b9227ba65a2538cea02e88ca46747f72d39b451a3d3fa4fd9b3221a8e1e201a54913bc27a6bd9b2a6c58faa0c59b3110eca3a9d34317385a6ad09edaf609e830b6cb9b163eb9b290b4caea9a5427b6c59b6a09eac0a1db887221d9bc25dd99966d990fe6cf9b8a03d966909ecbe298b83126cc8be22d48f2621a88069528f6a32e8be23709b3ea858ed644da0563ab41831e8870504fccb296640c7191a939017c0c6017855a15085568598daa14c813e81da2ba7ffa28104fc68e04fa0be465a4e904fcf721038cce91c410b3358d2a482a56e18383d9031c05e1568542859853210e810a031813e060a0b285ea291060c4ba130840e831413f0198c9635ca20a8888e5224ca21d031c10a10e805e1568542859853209e9ee67baa20a8299fde88884d202080c606086de10d813e04d8132032830a0b4413f356831604f410b10e805e15685428598532042892a24f84ee09ec27a103a4ee0229f8909ec4ba09e44ef882a0a67f784d23d2410b10e805e1568542859810a13ba20a103a0b113bc10a10e84ee103805e10e810a13b87f61788c961568d7236a8532856a4ee309a0d20279f8a823807a44ea56e47183da82a863e191a0ba143a0cd1fdc5321b746e71cca97113be166017855a800a0a50f7c7121c2410b017a16604280660f784ee1349fdd13bc4ba0f7c542882827b1319fe5042c05e150a1660428ce21b984ba859810a33883dd042c05e150a16609e810a13b86e7882849688d44ef12ea16609e810a0f7c4a2880427b118827a017855a859853292c83de13b84921a3c1b282944ef06ca0a90f7c05e150993909ecc96a45410b118810a1a3805e1568542859853209e86e614ca20a82ca16a022a461042c462017855a35c85420f7a16614c84ee182860e042827a64e86e712fa0a68588437020a46109ec5327f79f8a7ee8263025a461042cc9622b80b626f920a483921a95b8c421fd913e3fc843629f817a47688de04281060b086e63ae89ba2c7827a0909012407a67e09889f22dc890e2b649bf3258d2910ec05e15085568598daa81da28212e84391a3cce224f8c96a4583d910ecdaa859a0763d6809614ca4ed017e16636a8532881805e3d6a262025856e93ca259017c9be89a8c961a3a1668818daa14ca15a32484c612e84ca7f89ffa89b805e7fc843a85d4c9389e8c9624aa4ee103a57e006809e022a0ae3118cb68719fe2274a26e01e913a1fea27a6a0847a88c845a1c4872aa5ea25d10ed20e8718096324407b01e843926fe16688180a614c9bad1a3e16688189be12e868d324d13e452468f26fa16688185321a384c289b468f1a39fe2859a20614ca4ea89a893ea25a0ae2749cad26fe1668818daa14c9ffa7fc809693b8532859a20636a9ffa7fc80969efa27a324868e7f8a18a26f8cb6333a26e89aa182452c06624f88de2a582aa00f9149862e166881868e7f8a1c6017a52289a405f14ca1668818daa7fe9ff2025a7be89e8c92017a18323f921a85d617b32d8f7185dc46212584ca88ca26e338893e34a405f0178532859a20636a9ffa7fc80969efa27a324843a24f84ca89b468f859a2061318532022a4ed0c2ce3e1a340c7031830a04a413f38f896204f8b0a108868fa26868d85bc46e33880baa464f4b020a8ba0694c3b3d28f5630e6167153857e800a0ad856c5329608cca3dca15a12e9ff9856c4ba7fc4f5b3d6a0b682b85568326077881a226155a21180bcce2467431713483161de6007022a9fd348cc863bc8d215ccc9c608c96ed56bd5ae881857689855af154854a88455a356b818e06495a156bd5ae06197317f4dfd2061818e6505fff12ea4e93d6cf5a89c85528b14f5b160855a8984c3714c9ffe800993a80ba076330a00626f80a60228c3614fa1c689a9fe208b8f5289e8a9a3d6969d7f4d70206495e930de00264ea02e7ff8c363d4a0d130de00264ea07680ba0060229f8a029a0be14c9ffe33089be8238a9aa1e84627f4969e08ea0c238c8e46833a0c63358ef230d5fd33a08f5b3d69fd181de07682b85368296077158853e881602f80b856a14fa26180be0b614ea0ad801c532a959ffd64ee0027ffa25a82c993a1548f5a8a0593b82c854a88285528a08f5214c8cc226fa1caa95a29e7f480a68a28a9a5a781860639939800c53206c5fff14c9ffa06c9ff17fedffa15c855a8965ffb89c853e8a55ff382ca0ca150a0ad2d9c1d20cc81861ac82424049016aff9fda2d95feb97588a56bac642ac740ef6ba9af103ac0ee03a5ed77b5a7a17f4c0a6a125fbf9768bba4845f230f483ca0b3a4d57c7c8229565f1b2f5828220587e649b5f1703d8a3e08f5f13205907a97950af0b18ec221490ad27dc90628f89f57c3c1529ea5f0b3b2a6697c0cfaa3e99cf17bfcfa27295efb219910149cc69a49c5ef71fb8696))) (q (q (ReplayFast.packedGroup 6 0x5285e7f2fb89a22f686ee06281aa4149e7e44660cf4cca1620a793024a793264c8932e1f9833e1bb88c654cd05e45e99a1524c3be92853bf0ab948a4f088b685893ba4ed92ae4d08bda06287e60cf8372417917a66888c64c5e8ee4ef42af52493161df82ae2d78a8a22e8faa4f58eca402aae90abd4924c588160d08faa54c82ae83195850abc2ae0ac82c6a3f875e53760c722e8a8a2d7900a3b2877eaba531725394924c18342205948a22d9532a3b8faa4cb933a2c482ae3b28f2694c82c6aed931621d9309524cfaa52c894e22d93524c0a8ee54c87e60cf932e9d391e27f693261bb929d4d4c2cea3f494f522894e85d8c064d482b22b182c28339492535a07e8318b5655f953a2f5ab5e2a85493253948a85d93520b0a0ce0ac8faa524904e7f691e254ca74d524cc065618ecaa8d8b4250594cd4d4d352a78949185edfdaacf60cf4e08faa83393894d4d5f64d461770ba829e2d3a07e858904a859a16b54d88de530616785a82c2859616b53392ce49194c5859c33e1f9802a013804600e95f65a795521bba55e97e504b00a804e011803a04381124a993724da82c22c7a5fa03d88c6412a4a6996616329ba785253e1621df894e8598bfa2f8835a3c995867c69389859e1668429f1a4e06167955a4aa477a16683495326e361670d088160ae95320ab493328c8931253d48a85888b64f58f26a3b8c024ef877e4d0835a4138be27f693c24ee91e225361630ba8faa85887f64f061630ba87f63ea9382665a109856cbee22d952ea3b89a24d59535561c8b6a3b9585842c8b6a3b957d834c8b600a804e011803aa3b8111833c02a013804600e838a043429f22d802a013829e47a60bb3cca0b9831cb423b4aa3582fc6a622960bb301834e9d560af3c9835982acbfa2d3aa35829c4ceb07607f3b4a07730182e2a8d5fff2ea8ba22c25ffb35b8c9a36ca4e6a425ff33638ffd7fade0e3ae9e297f9e8aa3035fe32e7a1097bacf327ba5fdf71288127674df77ee971d37ccdf230c8df57eeda5e787918678a5faf9ec8f697bae6323da5ee706481865c15e731909771774cc8624f80796f0c4c6a155baf2e58a256eac2aa006a8e16e4c19206395c56dac90623189a2996a6ba27b52470cf8b32231818a0a092453b7e9e23b75b67374a6416cecd5e3965b373d89b2f37482793b7cb423b75b2780284728c15b234a2a5fe9b15b1f0cc964d6c6caa67bc8c9eacc5b1306f975d6c3ca367745afb45b89d95d8c2ce5d85af7464a4326685a832c581d242b4b7ba0d8ff62dea72556cc33256c8ab5665c8323d2598720a8f49660c87aa97597f062a07d65ce8469ef596f2f6818a0cca7926634e1f0b08e1d64ec39e0825867967ac0d603c026012aa713f6c04e00a829ea9c43830cc8fda79983815dde47a1bb47cb1f287d959ad026a09564b021a51d591cbca9ba55f748e904d500d19a41fabc94ffc18a94153fb2c1a5c63c9ac420d3886e9358f961f68e12b12a7c94fddfea97e520f2299e7291051db7f686ed471e36a866860a8e45103231915d09ec27a0d79861406c2c297e4f4b0cc8b1eaf44edfa3b8ea22f9a39a9214c17114a9723b79ba10d6c046013835a9d54863a1ea5823d847379bf88a509ec27a1cd875a6c5a6366cb8fa66cc473b2f5abcd1cdd01a1d89b166da827a1cd901a47691026c58b522f88c1a28a8c166cc88621ce8f4a9719af9218d80e218a5f11cec7de6c588221ce4d8b0cc8d89461cbda58c473b5da8dda2d48be2306a5c66cf8a6a1ce9af5305c7364068b522f88c1a09e91da4409b161d89186471999620882c66cf8a6a30551db6cc827a1cd901a20191c72d48be23c98c1a9328f95461d4024ff9b4a2f8914a9c4501b1db827a1cd901a94c9b31406d1864064fb303d8fb1461d75a6c398620b08f326cf9b1e6c69b827b69b25406db162019b0e6189b1220987e66c781b2591818a84b4c1759a9b8a6e6ab026ea48df6dea55e41347376ca901a09ea5327eb9b150c2c3c28db427b0c288de1cd876e2d49b1609e85e22f89392306889228a986265b96466cf8c161a981ce6c69b1e3ae9b213d2d86665c964a0cca00e5934c932cba835218cbe23068a2a57d9b3e30586a665f99823d299851cedb2232481da1a996451cdc30a6c588de09e87561c987361ce9b2e3e9975a2fe9b162188b3a927aa362409bb628a91866cfaade6e29baa59a9b9a465c6a603d81d626882462b089ed461dba26ed8a022f7a606341892600dab71218db266c59b32218887a6c4996e7c698610c2c8de0c2514b2f9a81944fca6e6ed4f5b1a98f4b0758ebb2419141387c0f697e86a60759185324d64a6ce9b361a9a6c6309eb062294b9b1a981d64504b733058e122b6cb9a9a248df1d8975a237827926fd132229494f28c9b8d24ccbca30348df4fe93f62379b329ab8eca37689326caa52a38495a66c79b226c68bca28cab829b149334fd93fa094490f0cc87c5237db163ea9b2a26b8a6a5919b1e6c898621a3c6a6) (ReplayFast.packedGroup 6 0x9d391de478a4aa7f692a60cca442acfa50e4b392b64ae885a9fe817d2e6c0ea4b4910e4bf8faa4b641570748155253c0ea540948a2538c6a2e64c13304a0b931ad2f64cd938600a804600e8e2255881aa551812e0628a3603d9faa7e28c1282e83c12e6c0ea5408b9a4f48c6a06f948a4bd81d6517aa0a25383d131acb9a4f492f62539336563948a29080ea540804600e8c6a081a0ba1ba93865588be650a9b8e0629b0a56091e20a0a7ae7f6856e0d94c6b03a95022e693d2253948a3f683d231a4fdb5639386253933652292f62909b8e477a67e376a7ea5584c6ba82a7fe861945e21b8de65674b9b4bd894e4cd958e5228a4207482ba4e183329119b8d253d48a011803a2e6820231a93d20f2894d31ad48a2e693d200e80460808c6a253d3864bd802a011894e5584c6b4bd8b9a4f4948a074803a011820203a950200a95264e1956206a8bda58c818a28d87ee822942a304817d2e6c0ea540804600e8b9a56383be29597620814b9b03a95020b3834e011803a2e6959e21b83ba97182052e6cfaa549494f06a894d2d2cbce993411300a803a04b88b601380468db82a22d2936a04492a623180f67fd4b4b2d2969e81c95352d2c8b60a0a1da82388c606292dd2cfcdd239642af8eaa396157a319055c1d64e740eb0ab80ea0558fae31a8b9a2cf9b3e0cf87e65359332203a43a4fb92e61ad88a64489fda1bb955d2cfcb3e0ba8b4a2329b3e55f4b4b57d82c26cf94d52cfcb5a2d28b3e3eb8c6a5359332237957d2e6cb9a3eb8c6a6cf8fda3b88c024cc92962cf957e7c694164f052972cd833e22daa3681d82b24f095f6205a7ba55f82769224e2322d802a22e803a2d28e2229b9afd3f6db3e347cfa65654c6b6cf93812e6ca8a22e8b5a4028fa63eb9b3e56542af0ab8c6a31c8c62314a435232c8b600a804e2f9a86d03ac1560ab948a347929603a93862e68bfa1df8be23c988ca0d692124c08fda41251634e18b9b3e9938922ac8c62a840eb03a88aa28b89062fe877e2f88f26232835a505a6e63f6a1664a78b9a4c248ab2fe877e2f88f26232835a4c994163f6a16503ad4da03a997e54b8bda0cf87e622d86ee58c905e45e8fa666893d6a6c91ea2ce8276070a4fa4ce41c303d916103ac02a01181aa0cf87e62418bee22d88aa00e929a55892f656789a228b8bda06286ee58c8f1a41493d279fa67e4468aca0ef89ee29f8a827af9eae3788dde04b93360708c9603a9e4165fcfa655a54db36a833e1f98dd209e954a5369561552c9a228b8bdaaab8192962552f3e992fd536cfa6734529734781560ab948a55192963e995494a5d36a4b787e654b8bda58c93b64e493224da94163f6a169347c1560ab948a34792963eb8fa654e95969b9938251589063eb92e628f86a6075914255753e32d1a4894a5d58e5518b2228e93861f9833e2f38c0e4789fda0dc956206292f5347c1560ab948a34781563eb94a1347d58e4f49546a7c8b220d08a3a55889a22f2893294391de517a4aaa8f998e53641570ab948a22d802a3188c5200e952605593e24b6997e4a5950e04c8d6a34780fa9a6a06245a915a3fa91e67e19522831921d7e1c8b6a76a36e47a83be09d82ee4c7529765f81560ab9f8654892961da5f8722d802a22e803a2d28a6e10b9aff04a898965fd3b20d092da0ab9526522997e5488b26ae3951565fc1564f892da52293665459b0e03e9b3e543415705592d94a5d416a7c4ab72f8a0ad233d1ea9f0aa05232cc022f88f264e48359055c2ae522815654aa9c64d9833e3c68e2254389064d992962fb88b622a802a011951606a89a228d818a2f6997e47a82762ad905299f8aca44689ee3788dde29f8a827ab81cb07081ca23288cd65fd5162f689a22fb951ea768a7a9c399a1388c8b622e997d055c77e3888156548597f2d28a6ea1d41575459b3e5438c0222f8f262a28be22ef948a00a804600e93660d6815606293929b9931e04b944e08180f60759f85388c2ae549948a2908b26831997e90e950e30391de92aa67e38894be97993b29b9944e075a8fa545597f831948a29088b622e931e6bf997e47780e603da67e5438d622648aea54589a23c9aa163e3944e37681d627c60c72f3936565fd31e5228a420ab95266bf91de479a5ce91a94be388cee2522804600e8e22a8f93b2081955321e92120b8ac65524c67208153bf47789314c5c27a3f2e9f63f242af0ab947d4c4e6b29c750af22d9315253c1d265f42af253931242b82ae2fe94924ef948a22d802a013804600ea9eaa3b810e53392ce1f98bd658c94c542bd48a52493be0ab8bfa0d0877e22d802a013804600ea0c6a3b8be20d68f264b881d2858955255a952e2c590ad831cbfa0d0877e663a0c63c48be20d660c785889a20d08bee41b90764d5a15a97fa0d29c587e62f6969e22d91ea09d9e6e4a942af52493be0ab894e5229332833a176831959585de10a3c689a20d08bee4d5906e663875e53560cf0ab955d524c2ae253948a8339492)) (q (ReplayFast.packedGroup 6 0x4a9cb469c8529f3b6ab454a6cbe29f852972f7aab1442cbe6aa550af0c684e141fde661bb4ffb2f3931137bc7eeac943830b18381347d7b20a098c11bfcf421bf4c4ba3785de09e4c13020a4b51aec89e1ae45a316881b1031c0ca031467319ca90d2e6cc9a906414b17a814a70549eb1598279238c8e227aa32a11da35927ac46e119a3dd238e38e8dc84828c247b3312801e14a47af326a909123cc9612388e1080c666a48415753294ce3ea8fae7539d4a94aa6ae3b29d323768e125699d3e28c8dee7494113077882a0e1410f1a98a364ff40eb0439366080810e03a8156044948a54895162c989a228c8932477a67e1eb81de513a5c6a7b47af989a891080c15603a810e5229366498827a6cf8d1e4b6951607489a22f6929eae19632404916ead4a69d043c0ea3cc81560de81123bb948a22d8c720118c5200e8b9a2f88c126cf832e04382023088a2a498827a1fb8e224b892de268ab3e55289064148daa92aa67e3da8f5e91089ea27b87b24b38dda0778eae4ae91eaa1887ae0174d1f061aa01308cbe230896822d483c1043db3e4dc936a4a98a2e2418c120cb802a013804600e81d29c5a45246682c641f810e0e19b7220c93892e6c1122e68fae3474b9b03a81560449b729718fae4e094d6515aa9a0cc8eb66639e4e41ba4aa4fb8d364479ef65088802374aa923d88be65578e8255fa8ceabfa43a54e4ab72ba9ba103ac1560de811203a94e62e694fa2fe8fa62ad95092e6c0ea5398fae044415703a8ffa5398b9a03a8ffa05594fa04493a642b935e4c68c0622f8a8a2f8829e3c9921253d8bbe52e8bd60a0832e6de9ed24108e827f6a6aa95250af3e995093fec156528929a4e94eeb00a803a04b804606a931e54593664b6a0725434d8b2c1a5392e6d3a630181123bb82ce2e68d8a3fe8b524428ee93fecd8a05581123479521362d3a62e682ce011803a21ba4d69b982052e6d3a605580ea53e8b520ef986e03a950a0448fa6539415705593a5253ceb60b091b9243cbe682e42b37c8a7fd055c1123bb80ea011803a3eb94e6a7c834e9b9886e94e8b0608183b9044cb9a0ac894e05593424eea16200a804606a890e4c183c2044490f85893ba4ab818a00a804606a87624ab93b622d802a00e938e04c80fa7e988c642b42b32538156522890e3fe929654a8eca7b2abe682a880a376a1620ac93665438d8a4b6529f28d8a2e4b752970558be224381562538b4e3068a2a4a7951e3fe8bfa2e6948a4b681d230487f60cba9ea52f82c64a595154a7e9e225352972688bee0df906e41d935697f8f7a9fa4ffb24380ea539490f25381562438b9a2fea9ea1fd4c132fe88be2a28be2a07490f25381562e680ea5228c1252ea16253194c228b92965378eca3feabe6971a0aa37694420ac890e4d65297531a16253092ce20c81d29c5919a41f935a412c3320e14c13055894e03a948a0b18822304a16253b94eaac092d1304c156253948a304a44241b9fda0cc904a4b8ab3e09e92632f8817d412c9ae2f8817e28a827a388c7ee2d94c1320881562fe894e52288be2a28be23cc8bbe4a9832e6c0907697fa1624dca7164da48532148ec29139e51055c1565284b9b05594a225380ea522802a0138b4e81f92960ef829e0a8929e2e68c122d3a07e03a948a00a804600ea16206a904a52c910e04e94f638882065118282075a079304d33a44393192e6cb4e81f83be4a7829e22d802a0118b9a4c693024cba16206a93264c88a3606288c6304a1512e6c29e2d3a07e2e68b4e81f929e00a804e0a782a222d804649894ce858828206a94c682794c1498cb4e81f929e0b08ec20a78bee00a804600ea16206a812e4ad955649895354adc2c23b08bee29e8b1e99d903e46e89064a694e94a7c29e4b3969e4a792a64b882c28589b824b7529b2f8a0b94a5e4a22534e234d7818a53b4b9b85890492cfc1bea18423f2c8a6c699f93bd055c94e388803a01182022e68c0a03a948a22d88ba4a58a722d58d5a26480e608f81d205593ae42b93ba290802a01181aa4d0818a9d3a7ae47d8daa409a8a21a4850a4e586b24ec450b200850908fca422cf93ba42b8bca2c49342303818a47d902608f4b3f22da8ee29092b69d3929a47791f64dcab964098dda08f824606186922cf94114ade0d26c395554a6db0e290a74e47791f6ae59026376a72a091818e1a48b3e4d25297290a7864a581d285f8c0a0f2529722d802a01193ba42b93b623181aa99e9341388c94e388948a2e68a4230288b622e92965458bcaa3b951e4d98b120628c0e47891f64559026668a9da5438b563568992039823e06f81d651388667c8aa094a5c94e38888b6a3b8b9a4a5948a29088ba3ea958655a938a9d391e247d915640999a2a6c8b563568992039a8a21a986b251986ea50c52974438e232e680ea52294ee388813a9ab94e65118dda4d78fdb1a9abf5388c0ea5428faa5394c6b2d589912e6d2e252280ea4b492da2e692ae28c8bca26888b6a3b969e) (ReplayFast.packedGroup 6 0x8980b22bc8ba628680067d0819613580020188ca258b96364248a3aaa8417b79281960019f423f79f3e11a8062328908295b8af642488fe0689f5e2ea8ba62a38a8a2a18af23928e3e7d98a16369817a4398d3e6d69f59068c0067d08e52065c0067d09e4a0189f62323848632890924258ff247281a2065896e03d9e8e0409ece3318cd233885fe7cf41977d89e4a018848632890964728c8e0659f5e0af9001065c1a279280621218ca242591ca32380067d0818208c82267a39ece16e9f66a4d819517fc4a279c42bf0018e427d041a379280621218ca242591ca4248ff232380067d081a27d782be3909f690afde4a0188c8e1218ca242591ca3358cc5068c94204180b202d9ece065df3e1289e723348d29001de4a018818214c847e3289082425908695b91ca43780067d7823a0659f6a29786c27cf85e217f9f564a79f623238942a4c419779280067d7823a018847e3289086437909647290924688ff2060853278f8a760659f6225082be34c8fae1b3419779280067d7823a018847e32890923fc8a8633c81964d783ea0099f3e02d810624a893a0689f59065de4a0019f5e018847e328909223f869206083f62a18af22b79f66174817a7d68cb2026aa1e23e4007792869200181967d88e3a792869200181967d89f6a336822219a9ecd001de4a018847e32890923fc869206083f64d29ece00185d225d8e3219a4007792847e0188ca24248ff24d29ece0019f6238e866b7d89e4a19a9f69001c47e0188ca24248ff24d29ece42591ca3238005296cce234a400379280620fd92167d0847e32890924258ff24728a5a3379f6232381964d280027b384e225d92d2400e9327da497706085320fd9e8e1748e32a419f69065c1820fd896e49585d1000de4a4858cde7d88c8e7d08a5a018847e328909647290923fc934a7b380020019e8e08b9625001cd2a3388cd67cf92d27da40034859f42792847e0188ca24248ff24d29ece3378af22b78992a1780627d0847e32890923fc900206085320fd8a867a385d208b897604180025a79ede00182820654ff719c9f69337df422968ff60889ece337866b018847e3289086437908295b818214c8a5e1ae9f3e7d5866a4a74ff77d08a5a3368cdf38e9f69336c06211f8ca242190de420a56e06085322979f3e12c8cfe1b085e218097727b34a5f17eab41296cb922b78c190afc23a11f806232389424d28d2a34c8a5a04180022978cd63378cda2cd89a20af8ff646389f9485d21679252572a1892a24f93b5331ca8e2a18d2a3498fba24f8eee7db9f5a3318ead485c0623489f621218ca242592323489f624e59f6606085322e48ade3068e4247e9f69348cb922b78e523064ca306085329068ca23239f6e4d69f612bdc5e219386427daa93e7cf496f2a19355246ca862a4896d0ffec2a7bb41834eb939e4da9f4e4e38e820ff8baa2e98a8e2a18af22bd8b922b78f5e38d8e4e3929f6a7d78a167d88f0e3358ef22468f827d581827d2a9524959216348892a24d93b7abb9f59246c91a7878a3278e53af4e38e820ff8baa2bd8b923e38e363d7539f0ff8b924e38e822ea93963d7538f7db938e3d49f4e4dac27a15d93694e5cb922b7a76d4e3c27a7d9857e4dac1b27a3535b2a38a8632b8f023ab49eb0c69eed0ffdf424da83fe7db8f5227a9f650ffdf4209e85621599e8e7d983fe1188482119847e7d89f3e79283ea33fa976a5a830e4d787321a14e8f2a69edd0ffd35a328936a0ff908e4958a86a749f5a2a380927b78a9a3a39c9e39d9f4a060889e7d5536b7d3855e09e533bb0584324ce9ecd4d7ca8e2a28caa9cc535b2a1807e01b9f5aa749e8d4d5c92a24fa6da7d6534b02c822204153431748279024c092b0c533b0e785e222042a30a89eed0c3c0822a28a92054ab350a8ca862a4830e0a8533719799394ccc53a84f53274c9933283f85568445333160855a8e45327849a39e154a3d14c8d322158857214fa3214c8d32283b853684353231508566835530794891f296341ff00e804607f4c3f30f93060e78a6a0f2531b2c5a6214c1c39e4c183c92bfcafe3e28a154c4c93a5cc4a0b2ff8af22828bbd4c2cfa678053070e78c212e6c882aaa888d1f0c3fa2e6a3f91efc7c21ef40c712980c53b6e1428d3857e90544f73b684f54bfe12a84652f70d3a72d492c8ee9bd92494b7d2f651792de5158fae51352f751380eab0894664b78faa51552df4b792e703a92e329a89ad4b7c0eaac494665178fa651352d30548a060349491474cc8233591fa4748d2930bcb0630b500f186900d040c05a04052cf2c79ef1140cb3a1404dff3b88dfd05ecc9605e4daf074a869052c54205246e719b86e5060c7260604aa72c78aa526ac9aa36b407b32780794a7c4b2a674f433d0929d4aec08a6f045c7171a8b105cc172ab44da305c8da13ffe74a03a469b1a9869a6c54fc319597723168ffd2abc0ea2ab44473f084454adcb369ee4acb2fb8ac94abca3691449df2f289dd))))) (q (q (ReplayFast.packedGroup 5 0x12580067d09f4e15a81767b78362618983eaec848a006a97e7d8407f01680067d0822e0019f4211c80027c98a8601fa6727d88ce20019f4211c80b67d6893e0418fee7bba56e4ce407f0009f262a18cb601e84ca4d6aa827d69a863a39f6d01ec0027c98a8699c400b0019f4211c80b60009f262a19b4e4298ff2041892a24fa51a7d640070009f2612e80027c9800616a8bae2ea8a8e2a4800a1c380771c287261f4400b0009f2600185aa7d38baa2eb87d616c9f6616b9e8e95a9f5a2749c7a72587e662b40070009f26001a58200084ba7c940070009f267db800612e8002ad69f25001c0027c980061309f61001dede0009f2612ea4ea7d68a9a0019e4a2bc8ade346893e264800aa259e8d002ca866df9de20649929001c0027c9a87e0009f2602284bea158baa2e485aa16c8f6d000c0020019edd000deee01e807601f9f6232380020c6800a134813624a817a7cf846e338a806328417b000831a134813601f81822eb8af22be8adea6d808e26186d229ba9660f387320ee400b000831a01e9ece0029f6e01d807e7d881820fd9f4205e84820208ca2420a56e0659f3e12ba9b5065cce2b05407b0029f6e01d807e7d8800206083f60659eee0c681a27d084823289096472817a020830e95383ea24a807a7cf41a3000831a06080c201f9f6214c8ade134914604d942624a9e8e068864e1909f6a7cf846ea4141a363e8205065c0020029f6e03080762a1808e9b4892a0ff807e7d88c8e0009f421208ca242581964729f3ea4c84ae3fd417b1728f521744087023a9cd002c18214c807601f9f62323840242591ca0029f5a021817a7cf419701f9f62338846e000808e42591ca420a56e06083f62a19f42b059ece06588fa24a8079065cc5632f830e174417b01f9f62338846e3ee4087000808e12b80ca27a812901ecc8e11b8a59002c18214c807601f9f62323840242488fe4239036420a56e0008a8e2a18a922a689ce01e969e24a808611884d212b9f427cf8ce2b059ece05ea54e0209e8e062828e002825a6d383de7d2417b00084ae134807e0fd90ae7bb40872a180865a7407f000818214c8a86137a8ea7d6807e32980067b7935a7db8a9a5a7840242488fe3f589ce01e892a021c136a2e82ea0a4818a9fb9e8d001c00202182a1000caf22b79e4a06581a27d7817a7b382260008caa32c9f667d6898a270893a5bb40030659e4a000846a7cf8cfe0fa80067d08e4a38f81e5000c1a27d79e4a05e9ece) (ReplayFast.packedGroup 4 0x7d6893eaf789d223f922e4868e5e34a407f7d880760009f260029e4a2bc8ade6ec9f5a264893e0248f52a9f9f6e01f9edd024df5a7a380067d09f6615c9b7501fde4a0009f266ec9f5a24f80067d0848a2a18a9a7749ac26df913a125a56e76b9f3e1a583d901dc0067d09e4a12280027c9800a02585be25b840e0248e729ef9bb21259ede31f9f6e7d69f3e7748ce2ae68d29002ca922a38baa2eb800a01d87d5002df4e0019f422a38a921c39f4a0029f56225878201f810679280027c980960659f6205e896e756407f2a480027c98a86ad89e8e7d38a8e2a4870e7d2800a7d587827b78362628400b7d380067d080027c9807e1c481827a3856a1cc9f3e002808a0279e4a7b784720d89862101983d002de8e0019f420009f26b0f81961319f62792822e0168009060c10679280027c9a7a67d980961c480067d081961cc9f627cf848a320896e02d8ce2a459b4d01fc07e7a381060009f260259f4e0019f4206588a20604197132ac19060de4a0009f267d8896e724817b2a18af22b7a67226441070009f269e980027c98baa2e492ba3db407f00180027c9817601f9e4a02284c6b0f407f05d80060009f2601f9f3e1258106027abb2ad641070009f26)) (q (ReplayFast.packedGroup 1 0x1329f6e1038b0e95aaa827a385c27d69ede01fdf662748a9a73140770009f260029e4a0019f427d8848a01d9e8e01f85321709f66320807a) (ReplayFast.packedGroup 0 0xb0009f2601d800a131840d01dc0027c9800a2a1807632d935a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(1,28366427178),(2,28364577322),(3,14315832778760),(4,6838640511356036),(5,7316170302288301060),(18,42807445),(23,22859012653),(26,39643335204720440507555951598386717),(29,28364574762),(30,28371670058),(31,1116437651856527689525773),(33,31865277065),(49,32124522121),(55,15832234676391),(56,7083486392946823),(58,105667),(59,4584398361429312040),(64,9291426235685385),(66,1025689331325168799241),(67,191374502356023275124433422),(68,10068167992557082),(70,8177644760814215),(73,14871242822297),(77,26887663753),(78,34290884255),(79,31325260429),(82,20493046666767),(83,7442553117661992971),(85,7471606868771382),(88,1913118077396995599),(92,54105771),(95,57767597),(102,496772189428932916024329),(103,515717428185586969351172),(107,45161095),(108,88205),(110,7472853366646793),(112,849867391540517939217),(114,72387552851818996855695739462159),(118,1425428596998037023),(123,14246448278667),(127,26218151055),(128,32126883471),(130,27694546063),(131,2649236786990756434454),(132,29975465615),(143,7572182309449),(147,203625),(148,17556945863842),(149,7825802242117799),(152,23128776333),(154,12803069782666),(155,25012299413),(156,23932512403),(158,88108),(162,16034633436815),(167,30254925464),(169,55652501),(171,1921854294739407362602),(172,15418713259662),(180,17003967495320),(182,25543392915),(187,37587527688),(189,19253279076884),(190,3030313161403139109384),(191,16309915047562),(194,30254906520),(195,14521590422153),(197,66974383),(201,34290916542),(210,1206513730503194565161998),(212,23101470237),(214,8811378325157022),(215,23129511965),(217,19524392069132),(218,9998206727893516),(221,32125832847),(223,19657937923086),(224,1749582217047980564),(225,19662099985422),(226,34290888351),(227,10066995192540174),(232,1182643179880373492203151),(233,26757124263),(234,11016497343630),(235,13078217176214),(236,3501489495608204420),(237,13078217174158),(238,13078081645710),(245,1024948944796731330063),(246,20217631100425),(254,20075359784997),(260,17279518606498),(261,15691170269828),(262,30645766788),(263,8670639898832007),(267,30253596313),(268,10351220965264902),(269,23123008137),(270,24202297253449),(273,576527182422131912791110798),(275,12530342776454),(276,15829952975015),(277,15828877659782),(278,15829951401606),(279,15829952974470),(291,3842392116464132),(315,2290613473953724945),(316,7894377429545110),(317,4457805617201508002),(318,49640493),(319,7894380652082328),(320,15490523146377),(321,1173121464749014554),(322,8316386023398028),(323,12885122301066798),(326,4511881036793994906),(327,17556950864097),(328,16105367754923),(329,16103756617354),(330,16105367230090),(331,16105367754378),(356,31856088719),(360,49632909),(361,31855302285),(369,31853726349),(397,34279888073),(412,32122162831),(418,14321487273487),(419,2290613476235426321),(422,23098318353),(430,10703685445507112),(433,1007260601101019797520),(434,10383794401464336),(440,14677182625626650),(441,32128192679),(442,25144679071),(443,9997661133616145),(444,4602482998240951962),(445,21043475932690),(447,32812922551),(448,25012299410),(449,32529542323),(450,32528492178),(453,25008568872),(455,21318889915926),(461,1173121463805031438),(462,2994940296313369),(476,3091958432413905595406),(481,4293877703509627534),(482,23034067988560),(484,17555327115938),(487,11056284949038618),(491,10281332988987913),(492,15761769846405),(495,4006951489216804523),(496,1381111266239533025348100),(497,520199608588817691063318),(498,1182763120097559780877466),(508,151333),(509,33479277720),(510,199475),(511,14321487269511),(532,4476813809827357),(533,4583551325958077983),(536,25278107813),(554,435270907101345798175257),(556,14327059314675206),(562,29046965912),(563,15490522110117),(566,11406618723912196),(567,2995146326817305),(568,4186670920545378345),(569,60140233),(571,30657319109),(572,28506688132),(573,61180553),(578,141381939357435749225548223492),(579,28639590047),(582,55388809),(584,2198916836179791387780),(585,15833181032070),(588,24202298039885),(593,2183160955518882316),(595,3811435706829984263705),(597,4439755275991616150),(598,4439755275993715350),(604,2273100658525699920039),(611,15970888681608),(614,32931145362),(618,31595798217),(619,65389264),(621,31461054090),(623,29764273862704),(629,1154336520415557232638476),(631,1948973774624793100),(635,11757088458443790),(636,11759150178276366),(637,11759150042456590),(638,11759150042745870),(639,13150430245527),(642,8811239142405263),(643,4512023977606591631),(645,16383207118022),(646,14321487285390),(647,16383207117966),(648,16383207115918),(649,16383071587470),(661,15487022740110),(663,20218437193225),(679,11970670340647492),(680,850138489812765391385),(681,23380213643801),(682,11978432912010),(683,1178142607094646497160326),(684,15147331848340),(685,66968793),(686,16797136145044),(688,171793),(690,3811454284453059009050),(694,34290916573),(696,14389124083849),(703,8989016565060799),(704,8388202041261710),(719,8386755707097615),(722,5119507910001701913),(728,600790978725648272820088982),(729,739295191544033458705),(730,19532855917076),(731,1206513731101948720725518),(732,34290909903),(733,11757294752402446),(734,1018473647945519507741355025),(737,30256742041),(738,20080727443981),(742,8812473942105246),(753,23380216818244),(771,24202299093072),(772,23130348169),(773,17547939893415),(774,30256771280),(775,30256771232),(776,59089054),(777,23029765142576),(778,8670639495398041),(779,8107689534115479),(781,23666966573),(782,4421353021929233028),(783,25682068111),(784,7011619336587609122),(786,16243075664012),(787,34156429438),(794,8776878598490248),(804,2649291673991519153169),(829,1749687770164247060),(830,8213862748890262),(839,17475181259285),(840,31331821233),(843,8989156283858585),(844,24755145314344),(845,213845),(847,8530729728574626),(849,308833320677395210890945840282),(853,6062573710746125),(857,8775229330510472),(865,8354875116201114),(866,34274623127),(869,8425243860378778),(871,17273598859435),(872,27291900075),(875,3876957338484241),(878,4258024827678390317),(885,2125490606561956027042),(891,5119330611738457105),(892,25168269057070),(893,2347211327046735132701),(895,17548074113195),(903,739295473363953922577),(904,1443935918967503377),(924,30646815364),(927,17212950832818),(930,285751209068872729145651734),(942,739295614650253845006),(950,2199420568770440624173),(951,33476147362),(954,13770109825088),(976,32670840503),(978,5849485163033),(982,739295614652540271121),(984,64084156),(988,30646815373),(993,13449173917031486),(995,34291182830),(996,34291182782),(997,34291178686),(998,34290130110),(999,34291150511),(1004,603065874758944771600034833),(1005,12944407090330),(1007,32808217236),(1008,11842745355919),(1009,32932193941),(1010,8316453934667821),(1011,1626381703966952278029),(1012,1050361396995831907029638),(1014,1984368701574232593),(1015,31319215759),(1016,20493313791503),(1017,219983),(1018,221977),(1022,1750498386051349014),(1023,66953411),(1025,199439),(1026,8986886527348377),(1027,2002345645007969798),(1030,19251265810961),(1031,217873),(1032,164625),(1033,221969),(1034,7786378383466204182),(1035,16448427742887),(1036,11442425605167148),(1038,14183504092806),(1041,16661983364258),(1042,19662099986958),(1043,9998211568384537),(1045,812829860707023727624),(1048,219933),(1049,221981),(1050,2300843185038520583330),(1054,19731230259248),(1055,10103214249882641),(1057,201509),(1058,20149464254508),(1062,969752721797568008708),(1064,203559),(1066,188199),(1067,4185544539602240153),(1068,156453),(1069,31858448013),(1070,2182526809497419281),(1071,3897349347014421652),(1072,7472852004801054),(1074,211759),(1076,217903),(1080,17205419656858),(1082,4474127646628019743),(1083,2584130318511991168525),(1084,2995972835916313),(1085,2787442124183145030158),(1086,33479305881),(1087,4261783715721736),(1088,850138490570293909512),(1089,211771),(1090,33614572220),(1091,34290890399),(1092,10700385030789160),(1093,44898948),(1094,7444245549811274778),(1100,222017),(1101,17556679805061),(1103,59091657),(1104,739295614444095414798),(1105,22588495497),(1106,17552105896098),(1107,3392910798193971749),(1108,7516303143849202714),(1109,213837),(1110,215881),(1111,850138279326084241416),(1112,17488084238876),(1113,44164196360),(1116,215929),(1117,59088544),(1118,217933),(1119,219981),(1121,2784864855931409),(1124,11969020535539732),(1125,378519354702446636839441),(1127,1108699751950153960966),(1130,2995972831717384),(1131,215893),(1134,7444104811786046486),(1135,7570346339377648666),(1136,276136600307031751799606276),(1137,1737170469836129591343),(1138,208745),(1139,2143215012239865051183),(1140,3912969836582952),(1141,17548748608671),(1142,14677182621430801),(1146,30254925972),(1147,17548607307417),(1148,32927468181),(1150,25028816327212),(1151,16172475043465),(1152,6556823552086183),(1153,8388132652801695),(1155,1173121464749014557),(1156,34291150495),(1159,24202299085329),(1161,8776879538801800),(1164,208749),(1165,10915890115400214),(1166,19596466991638),(1168,3390125655373129745),(1169,1533938094405071377),(1170,8777842688102597),(1172,11301753341121550),(1174,10067203499766801),(1175,5174429134292276250),(1176,59078317),(1178,4087236378506265),(1179,1659510221278818836),(1180,4902734380209021448),(1181,4367909821395862690),(1182,7568867561991580686),(1183,4494186877094560930),(1184,211839),(1185,2180107296821870860808),(1187,8670227180917398),(1188,896327513761860304401),(1189,15490523146381),(1190,33613510829),(1191,31322889383),(1193,17212674248857),(1195,1425851493430864913),(1197,4261573797884436),(1198,64309897),(1203,11969020128410137),(1207,51207214),(1208,65389263),(1209,65389251),(1213,8985096865277087),(1215,2254039801739206746124),(1217,3970782160593439381),(1218,4583130068449005633),(1220,13754785077769),(1221,8316454204688524),(1222,11970670339856969),(1224,8315216172442157),(1225,4258024827672092717),(1228,2180107440857894114828),(1229,14181892702863),(1232,8315629300946988),(1236,17556937981593),(1238,64344787),(1247,4474655417601174676),(1252,59063961),(1272,28639834772),(1277,674479280154202090513),(1278,17556667455647),(1280,23029764341262),(1281,8742729321386152),(1282,17556680574114),(1283,8142874722520726),(1285,66940575),(1286,8988883288425634),(1289,11565310218886),(1291,17144231342281),(1293,16447085301389),(1294,10103422970268686),(1325,2356327778595244635190),(1356,10032985236584977),(1363,10071468409634321),(1364,34273574542),(1384,20412903437),(1385,33484826825),(1387,6626366317419021),(1388,1443936741721647121),(1405,2995146319999510),(1418,5917651192533008),(1424,164637),(1425,1750498178957590033),(1426,26883467913),(1427,1443442098927313420),(1428,849723348854443881484),(1429,4439684908055106198),(1430,25543124622),(1431,23801450149),(1432,27295045803),(1434,7802948771675118600),(1440,59093200),(1468,4902736166918562316),(1488,34289608370),(1492,32927468173),(1493,19593791305776),(1495,25146769038),(1497,16448965138058),(1498,34288008379),(1499,17075369240229),(1500,15828877659791),(1501,12425382807745553),(1539,15490523154072),(1550,6133634352569372),(1552,2290824376312674841),(1561,2272956331818542517910),(1562,51206285),(1563,34284613792),(1589,3718015485207669788),(1592,8949346196026908),(1595,3697732239499279),(1598,15971963998916),(1614,14181893489295),(1626,33482721968),(1627,1389399799974607377),(1628,8635318493599909),(1629,66944175),(1630,146193),(1632,34288004767),(1633,2995144709913113),(1634,27835850399),(1636,13078217176217),(1637,4474265143097881),(1640,11686650724760081),(1646,17066899336734),(1656,6885977045511994415),(1694,13149490731179),(1696,1172902257143169430545),(1722,12185803234954),(1725,435270907171989815044113),(1726,7425738431041672204),(1730,1750181518664540686),(1731,2784860963086856),(1732,25146768911),(1734,215649430980113407581558491593241),(1735,1443442098928099852),(1736,26334344288841),(1737,1736990112672209195556),(1739,121388),(1741,64059436),(1742,17143155482793),(1743,115401),(1745,30255692952),(1748,3392910653373043239),(1749,17212676077229),(1750,31328407749),(1751,37031556),(1752,3418735993172502),(1753,49371765),(1754,813190783305485917192),(1755,34290628264),(1756,66942647),(1758,19252876425753),(1760,2995972832768534),(1761,30654171797),(1764,11967535798797),(1765,33618507837),(1767,8988883019990178),(1768,66972910),(1769,66972879),(1770,7473266488059023),(1771,16384951946382),(1772,51730597),(1773,59091664),(1774,4294124475286114831),(1775,12874072009870),(1793,7259946441260559),(1796,8953903051210798),(1804,8988468927568942),(1940,19670830431773),(1945,147229),(1946,14320680391304),(1947,1659615777616837140),(1953,7859057902819373),(1956,31327619716),(1957,16036111405223),(1959,4023835158358808101),(1962,2272847610726866517004),(1972,7982882241049),(1973,3876132708717076),(1974,33619815112),(1977,17471670336013),(1978,16243347257010),(1981,11263474168257053),(1982,15487026937497),(1983,33319338560),(1984,33344781889),(1985,66968766),(1986,4602449325162325154),(1987,31847160452),(1988,2291115287666719),(1989,4902700979855825932),(1990,2995146320525849),(1991,2995145783654937),(1994,7859057904404525),(1995,32123213455),(2001,4530145099213014178),(2021,14177444078110),(2027,4259611841992947874),(2030,1201772199447928387942929),(2031,34273575071),(2033,1006502200585045155844),(2034,14536653850295825),(2035,11758256690334734),(2036,33317476877),(2038,213789),(2039,2346778278894571127359),(2040,61962395),(2041,896327513966534466572),(2042,161299134381803195523917768040974),(2044,16309646347919),(2046,3912961640909321),(2047,17281662946454),(2048,72237),(2049,15691842407049),(2051,12530044393485),(2053,11757088459231758),(2054,923491852253352173572),(2057,17069313683465),(2058,8777776389260450),(2059,2165429058339360262),(2061,8989158574228642),(2062,12004201134830612),(2069,7755433907398788),(2070,33614573781),(2071,2995146319999496),(2073,174873),(2074,8388202044153503),(2075,174921),(2080,4582389966818061454),(2089,61164169),(2094,29579114143),(2095,11263474171665937),(2105,3753621256284446765),(2114,17141265645652),(2120,4185967232828887085),(2139,1895035234691074575),(2142,14677183296715290),(2235,4186670233081126953),(2247,4185967233640484909),(2251,2253679091003568709677),(2267,59091616),(2278,60132028),(2310,10280714513697284),(2311,19662509981206),(2312,8177645703238280),(2313,4511425705306052749),(2314,5984198490590290444),(2315,1533796807164049945),(2319,1173570162493812407343),(2320,19662508932637),(2322,25028545501227),(2325,19657938711054),(2326,33479309520),(2327,1755833597797380152840),(2329,11757088458445326),(2333,5984022775561750540),(2335,4403621339513583778),(2336,174877),(2339,8847113526539938),(2341,16317833628297),(2342,27835850382),(2343,16935246204054),(2344,65389216),(2345,217929),(2346,211743),(2349,23130348164),(2350,12806297311397),(2351,8986266843046050),(2352,20440225412),(2353,25146769567),(2355,8777846447238296),(2356,538959496175833338874884),(2357,13081841052814),(2358,31595798214),(2359,5984022775290934796),(2362,26486067365),(2365,7514824228755220497),(2367,171807),(2369,738988346639628114956),(2371,458919543002286356446746),(2372,4602273061315110050),(2373,199467),(2376,52529829),(2377,156459),(2378,17556951106722),(2379,66972862),(2380,66974398),(2381,4602202692570930850),(2382,34290103967),(2383,33618510524),(2384,4367733624648847527),(2385,10383794401466408),(2386,34289599164),(2388,32130567823),(2391,146201),(2392,170781),(2393,20286903207980),(2394,51728549),(2395,199463),(2396,9998692604721684),(2397,19252870132244),(2398,220001),(2399,30646816933),(2401,1007260601101019797544),(2403,16797136956100),(2404,15147331783189),(2405,30256763552),(2406,30654171789),(2408,30657317508),(2410,31853726340),(2411,16797136956052),(2412,29767351151624),(2413,10915271640109599),(2414,2198555448270330287631),(2415,5987717959399545356),(2416,8989294401258658),(2417,66942639),(2418,8777913827689634),(2419,215833),(2420,215863),(2423,59085472),(2424,64083676),(2425,38401764895),(2426,17548607307414),(2427,59093152),(2429,8706511868364936),(2430,19251257945105),(2431,217935),(2432,1570135485110602893136908),(2433,59095241),(2434,10919471987846678),(2435,8989020060222626),(2436,4602483407068946082),(2437,11759152459979334),(2438,211767),(2439,23122482313),(2442,16452052139151),(2445,66944183),(2446,7982875949593),(2447,4511919250467030178),(2449,5912387943879447048),(2450,6677218756628),(2452,33484295896),(2453,31998186126),(2454,5911824375046506504),(2456,8777846453295832),(2457,24202298038801),(2459,2180108357854895044646),(2460,55675557),(2461,19252869607958),(2463,211791),(2464,33612163693),(2465,15418309557912),(2466,34291184366),(2467,11263473901919785),(2468,3027142627610009571910),(2469,15491466869912),(2471,4902701257823887886),(2472,21314999447078),(2473,65383060),(2475,66974446),(2477,3500961729889246852),(2479,13245351814817880),(2480,917894696594268122326148),(2483,38258616328),(2485,16864778488461),(2487,34291146399),(2488,3811453721503374023194),(2489,66936479),(2492,31862131332),(2494,15833181032079),(2496,3085761198471752987665),(2498,13237654558650423),(2501,11757019470249489),(2502,1163827537165161588665478),(2503,19662099986966),(2505,10068163423644689),(2509,2356417672327721208482),(2511,10071464107322385),(2513,1921998826287517700668),(2515,47270111824),(2516,4902736169602916878),(2518,4602484650471949474),(2519,12185801661065),(2520,16103756617357),(2521,30255718603),(2525,61196988),(2526,23128775306),(2528,2630862100785962719770),(2530,1750498175462418449),(2531,64084029),(2534,15971963998856),(2535,30256766624),(2536,23376050819604),(2537,62212749),(2538,31846634628),(2541,17075377121445),(2543,32928516740),(2545,6626779440683053),(2546,34290362002),(2547,8316453904472613),(2548,1737169478684107628063),(2550,9859949053882897),(2551,64059565),(2553,1737169407007947760140),(2554,11759150178277902),(2555,37033097),(2556,44898953),(2557,496791068624948602080260),(2559,13081841319566),(2560,10317281478887464),(2562,2199384611858842474150),(2563,14179603651206),(2564,4602061611485199522),(2565,15147331820165),(2567,7826077127374490),(2568,15406055301645),(2570,15212555105962),(2571,8600134121500818),(2572,16797807227026),(2573,2649236575264828042257),(2574,17552105897122),(2575,17554119163042),(2576,2356470166586377715354),(2577,15147331832453),(2579,15966585308808),(2580,16248989376655),(2581,32927468164),(2582,37558916),(2585,1568795786521443794425865),(2588,65653461),(2590,31854776485),(2592,16448965138603),(2594,1750392832666121228),(2595,28664082475020),(2599,12514204334605),(2600,4902736442195976712),(2601,16448427479207),(2603,8742386122455205),(2605,17556679805063),(2606,26887657097),(2607,8988263876497584),(2608,16447354001037),(2609,45172365),(2610,30659676804),(2612,31854514341),(2613,44911245),(2614,2180937797416389269156),(2617,17144229513944),(2619,65383108),(2620,7614145052089997),(2621,14250078461599),(2631,7895478129950760),(2633,32136582823),(2634,10351839440555526),(2635,20218434833935),(2640,17484855922704),(2641,8952246238990364),(2642,8986678219333282),(2645,7472843820673088),(2646,2003119425784651268),(2647,58554541),(2648,16035036089990),(2649,12530342776457),(2650,15828877659785),(2651,12530342776463),(2652,16448428265639),(2653,31320526473),(2655,16036109831814),(2656,17488091840540),(2657,8212343651896452),(2658,16448426692230),(2659,5280754788997532676),(2660,188265),(2661,31317904009),(2665,16860072462989),(2669,11567326368388),(2670,17205151221402),(2671,8210145443139237),(2672,8953903061182528),(2674,8531072653024930),(2676,31865277069),(2677,2199438655054371691661),(2679,785159744597941828121),(2681,17552508808857),(2682,17140997254809),(2684,34156414561),(2686,16386963628201),(2689,32808217284),(2691,12872058743950),(2693,66972847),(2694,13766481484425),(2697,2254040225876890908720),(2698,17209442259109),(2700,8989227815886503),(2702,2180108711771348426797),(2703,66940591),(2704,23395376773),(2705,7755220623109253),(2707,13766487773828),(2708,8987159255146146),(2709,31854774916),(2710,16311526185131),(2711,34288008375),(2713,32939018893),(2714,4583130072620763672),(2715,16311525660298),(2716,15490523146372),(2717,4006810749039628455),(2718,11978432912006),(2720,30645766805),(2721,28506688188),(2722,17557085608657),(2723,2183831177381321289),(2724,34283288749),(2726,4041640791935057439),(2727,15766344805012),(2729,7516303142908893722),(2730,34291178679),(2731,9997661137811994),(2733,30254860821),(2734,4902630614198654984),(2735,34291178707),(2736,11757019469455886),(2737,1921998830070982023740),(2739,5984022706571452940),(2741,1425851497592925201),(2742,11842315641361),(2743,59091663),(2744,15489718378126),(2745,8989227818249374),(2746,17556532980894),(2747,31865278661),(2748,4169151857939541654),(2749,11971017158466116),(2750,174865),(2754,2310156276534588552330),(2755,13975829765705225),(2756,66962127),(2757,15146926027397),(2758,15147331820170),(2759,11979644804746),(2760,6415521649802780),(2763,17557085580975),(2766,8988949584899230),(2767,9997661808900634),(2770,34284600480),(2771,62225082),(2773,16930540701334),(2777,8952246253682728),(2778,9997661003594266),(2780,8988467476915362),(2781,19661164658205),(2782,4439684908055109270),(2783,6204498256665711),(2785,7442766773364734481),(2787,1750498319345136657),(2788,3027142627265470812689),(2789,14538715573272081),(2792,4902735617156455436),(2793,8989158838201496),(2795,3392345773231579661),(2798,8988394725660298),(2799,3284747084705054224),(2800,4473986359383850527),(2801,4474830784305046031),(2802,19662509981198),(2805,13147877744262),(2809,34290130107),(2810,20843670148),(2811,34289604821),(2814,7444245754626742810),(2816,2236315609435543001762),(2817,10915891057019926),(2822,31316855428),(2824,66974415),(2826,12184992418948),(2827,32932195507),(2829,12805221734031),(2830,7892857119333927),(2832,17548610459295),(2833,16105367754383),(2834,27694540431),(2835,32935873165),(2836,8178677567555720),(2838,14179603651209),(2839,24202295128593),(2841,17274131786894),(2844,21043877537298),(2847,25096042334724)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32660,get4 s32660 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32660 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5590fea8fa5c69b982d143fd0fe73a50570b088264155307408824143fdc9e27acfa673b42d32f882d2aba415705589eaa7081579b98156a7089eb27a8cdf3e9921a78c49eb78b8faa78d4157385969e504a5c6a8f93060559e2e69389ea7318a4e33741570558fae55f957a6929d921f990feaba9f1203c80f650286926b9a9fa77e53074c197f5504d69e5f39dd66879cc62938cde20299754ffc1d627d53fb0b39bbd4fbc33e1f983710acc86e0ac53e759083654f5c7ee09e53d30f0a5954f0cfa65ff53bf3e99e31055c15675153bb96c91694eddd6608f9d854ebe71693f954d4e7c91638a53970069b5d4e3c18a2f689a2ae19af92b2ca362b247c728b87c54dac3320cf9a054d7c58e06c535b2ec8bb61f353572e58bb23d9534b0cfab694d1c1d22418a3e0d2424b0d9997a092533b0b6a6b60ed4a771ac8a754cccf2648499d14c9cfa671053075fe8fae5f341570559d194bdd3fa94e49fb3e18ad22df89f94b4dc9e3ea9ced497ca2603a521b4978faa486525f7768fa277752570ae882a9c7522fb1091d5486ddde3eb9e35485c1860d94d8b362a5e9482cf3e1bc51a3061a08d1bcc34e30186f1160c37a6d1457b1a9873515dc57615ea346160a0e915ec57a15fa13915de1568d7857690347bf05c87bd467c1722ef4abba119306a158ab940ecb520ef82ce0ca4a0b0358af22ef8a0a40e518f3749759172e7c61729a6145fc096b06513b62997967259ca27249c9e0a08c653f2c27a2188fc9444e02a3d8455f5d7876503bc55e03b4f373cd8fae3ea9c4d3cddc4a3e99c45313cc4e7c09efe7284ef33ea8fae5664dbb200a8c515aeb666ad455f3eb8fa66bb45473cd846611a8ef114ec53a151855e158a145151e32e8f6453b8d4a33615aa0f10abc2ae14e854636e453b14ea34143acdcaa3ba5ca02895a69bc50e702590a7a95a7be3d846cb1b283d9426c0b6338a7f53bce032151a01d321cc863bc840d424e3b6180a19514ec2ae14ea32936ee3aa14da3c9285c8ba22f8a1603a455709e8dba424855614e856e8c845578cc85568c3509336ea7ce15eaa39150c54209e508f021898541fd00231e50632f4931940dc3ee2159765400cbe63ca8e9a3d94f373cda36614da3693cdc55e151a361215ce1a03aa9c9210cf3621599b22109a593fdcbeeaa94ff32918ff915ccd4210445434c9854215c853e4cc4573150a3b215aa10d150c56e15c85428404fd717da3653f3c2a60128f393eec19275e4f6f6c88f853cec41298f4f372159a093a3e1c6872853e8234e5f6f498720a097792ebd3222eb4db72f99bb265ca58d2ebcbae36d857e3f34db7836854e83f4cfb2939ad5069ccfa35a403f00f80220694d2334ea02933dc342497a5e5319c8c6291a6491c1c7061c08c6600f85292adcab697b4cdf0ae8b2a3fe4cdb4d192b206293e5331cc46316a81132bd07e7944ca3b129ba931fe52a2624baf4c8a3328e7854a8494b0f062906245fa4de1bb4af72f696512a4cc9640c850d29dd75637b4a5b62f87e672249eb43a99fa2039a0d0d5c52636885220d58bbd273d8be73c99da33d9c69265c996273a316156a0e1273c57e153a105265e14a8d5854a8ee49932f9aa9d262cb563b2942d25dc2e221ca6c125bea066e18fbd246e4829e842fb2cc915a97382f9236c86e4bd489719980c2281828d143cc9601c88d90a3c166081400725da4ea7a09e462a1827a246892a2629eba12189427ad8e4e3909ec22259ec635b857a0019e9a0a39eaa1b785e218b850e7a2ab0e48f428f1e9828d246c97693a8b927ff896e2468e4a4d68f5d246de467a09eba2658c8e393891a22586de7a2862e001496f791897693a9e822629eba323896d262ca866d649777919ffe7ac897638f8d223928e527b08f8e7ad898a270893a23e49777919eb27ae8992322893e25bc91a7a28bae2e99ffe1b7863e190864618baa327aa9e760ee8a2625d896e5b59daa0749a1125dd6fa77d81d268c496f20c881a20999e6680872a1f6491b338847a34a920a95b83da17886dd23fcc8e121a419154c54a1549f3123edda67798faa77b48f31cc844d23bc55a1529f39225dec27a0854e09e47d73a48e7d1f4c05a42647b30cc87351c3c05e832a272152a2251b3c54208885ea052a5261b0466b3cd8f3a94da811193c75e53442a30a8a01117fc75e71545f3007a4c1170d40e1d445bf2d085bd07fc8ba03a81fe3848a2516fc5be3a98f0d16fccb232ba58d16acbce48744c3073873512fc8122079c51103c0ba33885f6467440378b83be69342a30a8a3810ffc2ce0ef83ad0fdc60a186a3890f7c5ca9f182790d8c5ce36e82790afe03211ea3cd0a8c4868c14293219a6c10a3c8f21ec88ed096cc9ab1f8db5079c65eb0d41a30e783c9065c31a04d418318086c105ecd6e4224107196a969024c5f2444407f00b976501ec21a63b4077126a969002cbaaaaf40030009f2601d808a2a1807a7d6800a7a392ba7db891a1319ede96a807d) (ReplayFast.packedGroup 6 0x27dd67e1a59665091c9f62b08245355d9b62049a0d336c1d62418a3e4504b730a08b1e0b082f657d904275f9d6e2dbcd369e84af300197ae3c98af23b880062db8f922028f4a6764b6f3c992122bcc0061db4adb04884e128ecbd699da0664b349ff0a097ad262c8122039bed23be1d28ae8a9a8b347ab6e88dc69834557866a5ba8e4451f21b976907dcf9a3e58b06b1941b794e886e2c1a4d5017c86e0d387d9001ca963b2805e1d8800607d8f269a285561d7aae606d851e26b8e4228e41b700980420fb83e63c9a68a26281b51e8ca364e3443b020a8ba06a439b7169c5e461968506dce3e0e6400701787622d78eca3008bd63c9a5329a2880a3768e123858dfa1d786e6155804200983e60fb800627f87aa3a08f0206d869238d8e421b788ee1f78f56229912244b87a27f6a57a23089b610e89862638af20c68bbe0cb8372336949a52192c2290a2ed10ed49a521843a52048ef06a85d906dc3ee0f9802601081b60fb83e600980421ee887b06a85d11eac0363c38aae38b8b923d740073c9a68a3818dfa384a53220287622d78eca300a53a21e8e823c08a3a38d8e422b687aa3d588021a48bd60d787ee001817659483324e840070fb83e61c387ee1a483ee0f9804200d83060c688a64488d362db88c226389b62498bbe00188ee0004b6f2f194992b6dfe2a6e4a3b0fb83e6009804228e81b73748f5206da7c60d74a3b0fb87ba20085811eec3ee0f987b921ec3ee0f98f269a28eca3c38e2e38f8f6220087bba318bae0d745570178f269a28e1203a8e062d78eca15582ca1ee47a34488d3644790ca2f196a27369c666f587a26a242cb1d780ea2d78eca3008d5a3c0a0367c28a8e0b28701155c05e3c9a68a38480ea1d88b5e3b285561eee52a3c347a307590f5155cf269a2a53238480ea3528f0238b8e3e7c287a21ee887a95f855521ec5ce45f85d50b2c0320b2a719160c5ce5d485d50e6c1aa2eb9341017c05e2d385822d38b6e2b68d5621e8f269a28e063858dda94c8a960a98b722d38eca300aba628e87663c095aa3978dba0e64e5f2dc80ea20182526cf86da00d802604ba84d36eca9639797a23f6979d0e6dee2874839a0e78b0a8578dba2498a6e87d822a089a1ee1349fd536ec01a00b80ce06a9fd6085a095355ceca3554adb2d38ada2dbc38a6d14adb2b68f269a28e163768b722d3aba63a08aa67b491b6419904e7419be25ab8fda7404adb2d38eca94e9b4528eeb3a9a5498b3918e2e2b6a459017c05e3c9a5322028a3a2a582a60f48b6e6dc9fbe1d697464958f269a28e1203a898a3a0a52a49a833e4ea498b0a08f269a28e12262903a29c9f968774b6f2db92b5355e53a5d14b6f1d98f269a28e1203a8e0637e8a960a983d22db8dba0a08f269a28e1203a8e162a582a60f4a1d2201923a1b68e8294aa1ca7b486a650f4b6f0a08f269a28e1203a8e0637e8eca94e8e8e0a0880206c8d56823405f3c9a532202805e28ecf4a9a28e1203a8e163b297aa4c38b1231f97aa5de97a25e681de28e8b6d21ecf269a28e1203a87de1fb918e4c3a52a3d8405f94c805e21e95fd495c7e666f405f01792564adcf269a28e1203a92b64c3a5294adcf269a2898a3848dda5ea97a25e6823e5e752573c9a68a38480ea3818dfa4958dbb1f787e61fb827a51a8db9495cf261d9a68a48e8e823a78e9249a9ed20cf94b548ec2823578f269a28e123768a960a98eca262923a2018dd21b68e6a28a82822c78bd64958c0e6d891de2b482c299f9c5e9859c59495dcda72d9ed6732523b3858e1287e8f62aa18dd238daa8a87c827a87ba1f624d86967089c1e28c9c19017ca960a98eca94e83c601782825d1405f3b2a53a3c9a68a38480ea3818dfa0178e8f87487ee09e93a236ecdd2444405f3c9a68a94c87a61e8880209e805e8788e363a38f5238480ea381974236e904507fc8be07f503b682996690b9a2934bce1203a46ab1aa88a5328e8da0d84a63a398be23a78f5d07dcb5e3b28c020b38d2e0ef81f610b8b862988b922e78b0a0ea895e32890393fde572590a68d337ec3a7194b371f99c8527ac7e65e447c70ae83320a08bd648e836d0ffc1123fd906d0d2cbd65ed9cfe23192cd07dc87e2e18b9e0ff41ef07b81f6014415773a8b3672781561f1974a5e083323e997fe3eb97f6ac48f262f89b3e5faa6965f581de2ba83491f1dc9e1f18fae73947c77278b3605589ea33787c66dc9326498827a7bd911e92a925667447c7337ab124da92b63c99b3e0b4aaaa3769cc64cc9cd672c82ba1f15327207882a67c52b7204882a6814cdf66b83322f8a6962baa52e2028e5e4ad4b3773a8b36727932633783d23624cdf7278b36337932727a930b2f892092cdcb3673a50ff06296512cdc1567278b362ddd4161db424703d8a3e0914b374f093262cd8fae4ef4b376cf969e1a9930a03d9cc62f6818a292a8a24059fda4fb8fa6766434b241834a28b9cc5253c1d62fb8b369f68a3e241903e99f8b762534157)) (q (ReplayFast.packedGroup 6 0x1ba93fa48eaada0d781be1fb9c667368826229912a407a69e73249bb4e49cf525dc18a24648d77238e5e734475320b88266fa471b1ad86a669d4717209881a74246fb21588be48180e918ad6aa4e48faa5a8434b7199cda6f5834a3b08de633790d643390d23f9a5d24a289fa1c8434b7369bd63798cde18a425f15fa0b502fdd726a79d821ad8ced02ac6b61a99a6d005c00602f801609789ae29a9b3e5e795aa06280aa2fc8bd629e97925e8833e3c6a7824fb425f26b8a6a28a8b4e2f89b3e3018bd6498827a568825e3b482e25d7803606f8e825e795aa1ac82424058d364c69799097c27a4f5979e56a80aa5e686b22f588c62c3912e4cc978d02acbd62a597dea9a97f23478b166bd401702f89ae29a8b4e2f89b3e30180060a0801602a8ed20b8875a00d8e822a991b6419904e71e825e06283661c590f271d425f5b190f2587403703aa6523c38d4a3918f5e2ea841200d8aad02ac00602a89ae29a9b3e097833a0d291b6419904e714434b0a0834a9e898422689d210cec8de1c6425f0a089ae29a8a2a2d39b3e2f5825e0ce9d02747833e1f981c10cec2c22379d623ec9d75097d6b223796c902adb3e02a875a1c789b902ac2826cf80aa0ce818a097905a3d28365097c28223540ab76088de74e40170a089ae28a8be26cf8c062a58f32498834e4f581b209e82a602a8016217975e1d6825e0649e7a8268a0e3e0a0a1097d696ab6818609280f603c9abd005c27a06c93d63cc82822f88bd609780162bc836679e905a4178bbe46b917a26782ef2a9a682276425f0a0969610a81861ac824a03d9d1d02aca960a9926209e81b24f5834e3cc828226b8a6a03a8be26cf8b4e30182ee7b98ed20b8885e1d69e7a097924aad58136a8a98661b780aa1d486fa25d4cef29280faa2849bb26e9d812dacd5a63e491b246836528ee4028d0846e8df471f72f90f26a4471b2fc8b1e29e9ed20b09b7a3b0882628e903e410a5ce46e88ae327a61a4a08d36b01871e4d087192bcc19280348d797391ae6dea7a274b433b5af8af25be42ef0a08bd60bb9ee60d9905a97391ae6de93264b342ef6d29b8a2bc9b9902fc00602f833a3ea82ee5ea48b32ee8f2a0ea927e2bb8b063c3433b0bb97c2600833e1f997e637195b90bbc33a3ea833a22c8f4a2c782822da8e822a9926a46d8d360cf8fea4789d8223589323568b5676382ee319c0e69e64b6b3b48b1e0a0875a56988d60cf89ba319a78a5be49bb6b5a42e77b48d77608c6675c48b32c782823d288b20cf88de74ea78a5af48b30a09d124ef9d810cec33a2cd88b23a0926a0cf9c8522cc8b22a582a62358dd23b48b1e0a08bd6569875a2da8cee6108aa226e83d28784cef75a90f26a648d72cd8ed20a08bd609e88d641691ae2a98e82569875a2daa7a272d4b6b75e9de690b9acd235e5723ee836522ccb3671988de0059d790cedd9e0cf87e6237926a7558e823b495a61d690f502fc0064ea80be0cdcfaa5ea40bf00193aa3eaa68602f425f824889e82640bf00193aa02f87ee5279496719825e6ca86ea6f540bf0a09cca00580be3a08aa646d90660d9818a5ad40bf2c782822f5918e6d081920d9905a97391ae0bb91929e880e62309d2a3568b5697d95a5005cb1e0a08bf22f58a7a7b482c26de8ec22098af228e903e4108fea40a88ae32788d698692827f6871ab01871e0db8b6a39d80be33b833a0cd8f8600591c237788b14ead7b29a193aa1f787ee71b9b326d99ed14eadcf634793aa71b93bf0b09b7a28e9b6241089c6a2353ab74e9cf67b482c26de8e826d8a5ce28a91264ea9c2e0438aee2c1a4cd4eac81e2299ef61a49b9a374880239a938f3c08f6146fc82e2069bf510acf322f89ed246f8e826d5425f20b8ec26de9ed20b088de40f90429738a3a986928234d8c9eb01871a10a825d4dac02e117534333b825d4ccc826229532774e88c674b530f71b92b765b9cd1495c27a4e48bd671b8dee67751bf0a09b7a95792153d2c7e6723489b3d2889a0cc8bd60db905a973a575430c27a3c5e17a41b4d7743099c91f4c93e1f446f72c5a835037cb0a50380dd097ce762c78bf22f58a7a6c68e863c5924e3e187fa35d86f609791bd485d3d6485827948ec1fa4fe51ef5afa44258544ff21c84fd43ddd9e6009e0a90b9aed432e03a9e84af30b09b81043c34e21984f1001c0060438a5a2bc90ca5a9ab127379cce4619392676410f2bc90ca3a3800667696a60ccab129719b72737abc66f6abc20439ccd432c0064329cf267696a60cc90f643280066769cf22c496a69719b726f69c6a5919ccd463c8029f75143200a7ca23650cb0019cf29b99bda5a986a64329c8a0cf90f72968dc673350cb5a99cf20ac851e06f8e127379b0a733507b762918675f4a332688a32943503b384a65537bc3329109e6637b4f57910882241e4e8f0ef91ed397c33e371ca4e062a88934bcd2e7c1498b2629d0e2079bf936ecdba1a986b669c4dbb59f869e58e49f727d86a61ac9b05) (ReplayFast.packedGroup 6 0x4be83711e7c90e44395920dc47970128371035c0d6284828d1d4c1d66c247170a5829a9ad46ab4439ced1a2c99a1f6462b1f99c8110ac1921d443ff2ca82f50dce6a63a88be62a18c060d38f323d78d8643a433bb08a6ae376948e7358c7e08f9cb10adec229ab8dda53c8c7e4ed40173c98eca3018a862d08be63a8a6a6a3ba05a3c388b66e189560b38015071ca1a03a406b3cc9ed9005c04a3c992123b2a53a09b8f8e2d08a863018f0ea0b97421d983463514007071806a1c580160018c2228a8a6a08282b60cd888e18a839a0ce83fe0628372af1964e9419c3622891850dcc01601a81c61c580063088a6a08282b6223862a0cd833a0ff837266d43ff0e69a3a70a9e12af186a6379a19e390a1b90ced61259f96ce5c0970e3c683fd0adc71607180163088a6a28a806a498827a27d9fd20ad839a0ce842a0cc842faf1a50510ac0161c592620718c2209e9fd20ce82b629a806a0e1d9b668e83731a39a410cec0165a942b71c581c600180163088a2a01a9a5e5c79b1e713424b2f590c9071c716071824a4e480161c59b3e5eb80160a08b720ce82b603d83721f991aa75f42b70059d6e550953e0ad43730a0801603d89768179d7d0cecb1e0058bd65bd96ce22a9701092c7164e48016001971e01a9c4e1a981c676888121f9a9de60141c71c59392071806a1c580164989b3e4f5827a27d81b27f4824a5f697e227f8919092c71649893d63cc8be22f58a960a083664169fda46b91222a992ce3a088c23d782a64bf8e361aaa0a1071c06a1c58016001971e7139cd21a981c660183be10b8a569778a2a29a81be7fa41c700580065c79cd206287160a092626cf93d62469e0d01ac016092842a0cd87162f58a7a0ce8bf20dc9b3e3088a6a01a88521f98f1a1a286ee414905a92a910620b911a46b879e1e59a4255c9df2269931a9e88cae0e18e760a1827e071a4d11a2c016733406b1c5842a3088a6a6cf833a005824a0cd96f64ba92f25b3970e5c096123c680690cec016092842a0cd87160ce8b520019da2697971e73487e620591861bb9e2a4148a6a92a8c1a0e18b961a2442b1c593920cec716005833a0f0824a10a835e45d95b65ef97e25fb87e6461433b1fe8bf209287160058bd629e833a56d97be5f8833e1f98f1a1bb9052446882e26788925fb433b2f58b1e0ce88520cf8f1a206904e2a8905222b91061e782b5214c24a0059c891fec24a1c580160019da2601971e7349246214406b1f98bd629e882e01a90524d2442b10a80164f393c65d39a0e23782b7610881a3c6833e1f9904e41491061e68d7e49a879639d905a46b92822f58b1e2a88c9e2fc8e866c6924e3af87fa3e1ac7233982b63a2442b005800676898067c69a5d092c716005824a2d49efa498968209e8a2a29a96a66768e22737424b1c580164989b3e4f5827a5a997ae27f9cba809842a1ac81860d7824a71a99da28fa8f6737489b2c58a2e6da489307eaae1222c8262069d0d214db3e783482f2fba6e11d4c3667f691227bd471718a8faa0059cf11aacf82229462b005800673e450b209883267e439b20b883266d4373206883268343370cc833e68341272d68125005c0160cd862a14286aa26b8a6a1d79b3e0cc8bd61b8853249883721f99c7671f9c526a096890dcc39a0cc8bd629e8ec291082c641b9fda0dc86f6062968a4af92c65a4969a3c680691bddcae5a586f673046e309e93d60e683329108dee41b86e25a546ab2f58a9657f99ca0629b3e26b99c635d8a6a2c599ce45780fa1d89961142c62a0cd8016001850a3ea87161d79c863c68b3620c888a719a4420b1885233d907292a8dda139a5d244787626a2a68e229ac066f586921d4450b18a800600583363ea875e528949a1c588320cc8bd67198ec291082c641b907292a9fda34da5d2447850a1f787ee6ca9cca374918e3a08e9e3a4931a72d8d5ab0088929829ee9142dc662f5837205d87626a286aa48d88a66ca9bd61a48dd21424753108867d1c7ca469a4462b0cd8016001875e18a8f4a5aa930e677462b1d7862a73d926249596a918ac75e2c499de71b9cd220882c63fe8a4e5aa4337005800618a871e1fd83351c7c006005862a6658006005862a1fd87173ea99d518ad7b2677a63a18a8e823b4875a569871e734462b7c79c6d0d7c2822264017001801618a835e1c58faa3d288d51c5c35e1d8875e18a939273d87162cd8bd66a29c861ad833ea0896510d7c7523ea862a1d8835e1c687522c4875e0b38b5e2f59a9271b9bde10989fa3a08f027348a4e0628c0e7f991e206f81d634daa0e738931a0c6a79a72f435f1d48b121d8862a2f586ea4fe923aab6835e06f81867f98a4e2909e151d4c7621d7862a4e482ce2d789ba276875202a8bd67199a8a6f58cde27e8e823be8f020d28a0e7bd835e05f9cca2e4928e72d931aabe8ced283d11e448a61a34da6a22a788c263e9cb64c69cc90d2dbd673681d60d249fb463a6520d786de11481b2061a0f5276d392))) (q (q (ReplayFast.packedGroup 6 0x5c7833e1c4864e1ad87566bc464f005832a5058faa5c785062968bce43f9cd10cac506005864e1c48be60f28b461c58c02aba8f262c1835aa91879e3e2889209d832a2ac937e1da84de9bc90be3964893141864e0058a5a273479f529a839193c016141879e1c48b461418016224a9e6a8f8ee26e9888e1939ba24f2956e4bb8dda36b489300585062968faa00585060cd8bce1c49a5e5c788161d59af21ad96520629e1d208c1ce15e47a74a78e591e7d4fe540888e1c8cfaa768471b92a882e2b3a41d141c0161419b72313470f2ff8ee6ade45071c6801673e88920f280161c487222d18c023cf8be6971a87205f8db627da4261418bce09e9c6a1fba5c607f80161e5818637ba0b282d93ca1e4a83e1e9870d1e5c016584879e48345071c887960058892754971669588220cc850697186a671148930059cfa1c8834e3cf886e438890ea0e413b26881391c8c0060059ce91c6cfaa1c647131c487170058c4d0a4cec23c6a61a44192821c8879a0a48f851becc5231c86f91c4c00600581561c58712a8f81fe529888f3b89ba23818dfa3c99b72452ab4e98f47931e48e4e3ff47fb207882a67e47cb20082791e7d6ba20896111e5c016562958e1f791491c6c01673c47175058713005876d19ac8ba22f925d193c816355462b19aa611168caee13c442321fa9490ffcea29a98be69788f3243a8f5d0a4c422139ab7d005c00600582921fd90fa1fd875e0ff99d216887e64f5926272045a35a783327318cae46192e274f43ff5a79cc618a83fe69485a2ac48f269a299ae68f8dda3f6462b1f793d62f8aa9273b45a30c59a510ffd96e4619d4eac49d3d0ece48e1f28c790cec8221414293005833a2d08be63a8a6a6a3ba5e299488b602883b23b4875e0a495a69bc8fcd0ecc3b22f383fe3ea82b69a9827671b94ae79b87de3b743ff0ec82b63ea99dd0ecd9d69a982765269c663b787de79b8bda732433b0019ce64b49cc6b0880ea0ce438b2f69cc50adcea22d08eca9aba662afb42932d08ea63528f0d04eca2e919401700180162d389ae2f8939204e8ea29a9a8ee0a480a206e82b6ab7a606994a5e27a4896e948a6f2315a39a201876617c964a1b6885206a84e2174834b1968e290ade8ee3a88be226b8ed20b8a49e16f895225b41bb9a993920a7879504ec9ae28a93922f8969e04e834a0ada6061d69cc606e8bda0629c824fb905e407a8a21a986b669a434b4e4834a0adc13a5a789ae443926229a9cc609e86b273b9bd213b9cd504ed69e26b93922f88b4e301813a0ada60629a9cc6062834a3b482e21d6887218a803606e8136ad58e9e3a4885673b9c822069fa280f9e5e06c85a216d986619f434b5a79cc60628bda2f8a60672093ee416a5ce5e99c620b0a5fa72c42b704e969e26b93922f88b4e301834e3cc88661ba90e209e86b2061834a3b482e2a3d875a298a60600d81b273b81ba04d8e920ad88563e09fb50d2d69e1ba827a06186b22198f320d3813a26b8be23018a6a06c9cee0ad882671842b77a9a1162ef86d63938172a8a89950a4cbde981829e2d38eca0e285be3c9aba66038e969d64267b129659012c3be8db401700180160a48faa0ad804a1d79c65012e10a3dd8c060f49ce62a18b422f98ea29a9a82e17c804a00c834609982da0ea834a22182063b48b0a2478a0a16f84110d2e6a601288720ff42b75a88b368428f761c48826739a6a6a3b80a219382ce0a582b6221876252680aa0d2831207b83b10ade6a609d8ea22f988261d882b63748f5e52687160c488b11aac716221464f9a9a8ee0288ea22f98b421c48f760f4888d0ffc67619288521d942b709eaada06193e6229429300580060ad82920ff8faa243864e0dc43ff0a482b63ea875e75142930ad82923ea8f323a88be66e582ce9a982962438f320a680be09d8be6209817e0dc941e514842a55642b70a4890e1e5a6a50a4cfaa73940bf0d388664388291005c0061aa82b600583fe1c68bce9a982765aa80be95c9fda478921e3a88b429948be6978a8ee22da6a652b9cbe43a88e63ce40bfa3b88c222da6a609d8ea22f98b425419d821d8a5e299490ea293a4f698f901610488e602f471b1e782b50ffc0169a9a8ee02882763a88be62d083d21e78bce0ff88923d2a82eafa82da20287fa95c9fda44891e222988aa13f875a1c648ab5eeac5e74e47fb9a9804aa3b88b63a88be62d087fa7444893005a6a6a3b80a23a88be62d08712223e82e012abea09982da0ea876622186761928853a3b88b69a98ea22f9a5e243a9b390ffcbce005a8ee22da6a609d8ea22f98b425b492fa56ea572416a5ce0ff96be1feced2978a65243a85be3f3479f0059cf50addcee0ad9352739833a73142b75a79ce62f39cc606282b64fb9fda478921eb1797d64cb932a31f42b753d82b51aac0060d386aa3cc879e1f7a9ba3b7479f1e7a6a63018a863cc834e2f98bbe267a8ee23082761fe8852062a42a9588365214c90e44395660dc47fb243910e) (ReplayFast.packedGroup 6 0x7ad18673841cb0ec8ee6170411744fab122ce8bde2fe8a866dc900aaaa8e06249801a00baa7209aab09044cfa600140e3aef9601014dbb22334007001801601480e20558b5297b81121f993d64989d95044c0e2001801601481167319d4a0558c0a100996e5a740e30388052ab780ea6ed832a6cf8b3a0448a2a8db8bde045801671a81f20ef980e07a842207282460cf9cce5eb9cfa0cd86ee0b0836e1a490520e78291091c01672241f300581160ca80e271a8016676996e73341eb07a833e0058116044898a0149bb628a8bde2ce81f20cd86ee1a9905a7099786973901907cde1277a97e23879c2907ac016045811226280526ed8a2a2f78b3a75f9bfa1a98335044c0526ed8a2a8db8bde2ce811600581ea04481f20efaade0ca92627ee827a14286b20cd801668e8e22784411307a80526ed8a2a8db801609b967e5c79b3eab7970204483be091426f005805204581f27be96ba58492620cca442430970107ac32a0149bb628a811600581ea971826e3a3aade498827a27d81860e18332af0842d0e1c0526ed8a2a2f78b3a045801666d9a3a1fe83372f6818a0e188a509bcf3e8db8bde1bc83c107ac052045801607a81f23a396ba1e5926227d41f300581161db41eb21a976a38980ea4bba949072c80e2229da1045c00600581ca0148116a8f9e3607a837a0cc88325a79cc6308818a28a8a6a788918607488a294141eb001801607280520558b52302840297b41cb014811607288720b88bde2ce8a862fe826e98183360d3975e07a81f23cc8bbe05c89b61f68c5a249872e2c24337014801604581ca0128872a8f82e273380522ce8bde306a60600580e273e818a2f68052603832a28a826e03a8bde2ce8a862fe80162fc83365ef97da5fb833e3c6881a4fb89a227590523aa8e9a441a67e446a9ca1e6813a7a89f7a13981bea058c3a16d86850cdc18a014826e005836e0cb833e0ee8336762436f0628bda0ca80522f78b3a00586ee417917a0dba4762308ab217c964aac69c8a809881a7e8436f0059cdd0cddd6e06f813a2b09f1509bc1fa3868a6a2c041cb072839a09b832a0148b3a2f78c1a29a8a2a005926209e8b66737426f0cc811621680522ce8bde3068a6a03aaa3e00597024bb971e5c38bda20c832a4988f323d081b209ea8727f4aaaea729ea2414a14e3de882d072c0522ce8bde3068a6a9818116a8fa36e0f08a2a00583360ca826e07288160db9fba1419dea78481d27f290121d5a7526b445073c68816045801646186ee77c9052417a4aa4419282407abca907879a06f8ad61398f86376850633b9ade1b58785141c6921ad868210f9add0dbc0522ce8bde3068a6a03aa606045aa3e0b58a862fe80165c092ee5c7970e2f68f1a1c690524d2836e09e82763748fbe2648e9a1d581a6b0041cb68e93c64f396126979a2e6908bda1bb8bf23c689a2414905e2b2911a99f917a3788dde29f8a8204e81ca668439b00599d90e1d12244b9fda2c3a5920d9426f09b96cd044c01658496f65c3833224181de04489a250e41170148c0a00580062f881160559c3e6cf8b52306a5ee77f8a2a29a8402731969e788abc61a98eb9045c052045830a00583865059cf90e1c116091c0520059b3eab79cde6f682465a9432b01480160e642471a980161a38de607597e20919de9045c1160e18016014832a4e48505193c82a130450747a88b62ce8be26cfaade81580262238df5045c01601481160e6ca5a49893d5045c01601493920e68f766cfaade045970e59f875658481de36e87b10e1c0162969b7273e432b01482732ce831297b41170059fba0e682720ccabc6412906e41d9fda97f86ee70a9dea0459e1109cc0160e1426f41e9a0d014c0160149cf1045cde64ff405314180160018bce0149d965a79cc61f9833e0628a4e1bb921a414905e7f6a4aa40791e24878c0e77f8ac69079a4e9b99c3e1a987520909e2206f9039014cbce1418712005832a19381165b38a5a09b87222d18be696bac2e09c899254094fe9b98f26a0eab726e787166e8912e983a57a014921e75b426f14180160458a5a5b3864e0ca826e1c5a6e61c847176fe898a82f426f09d91227f683660629d7d045c01631381160ca85061c4864e2d18be696bac2e09c8ab222d8992038833e1f98bce005a6e63c994a6a0eab726e79ba2983805272e921e4789fda1bb9ccd045c01631380e22f3827695c9fda478921e141864e09b87e60ca80169b98f26a1c87166f694aa5299cba3fd914aadc9a8e20187aa0454717005864e71a41171b6a9f9038c0165a940532d18ab20b38c062a1937e23a839e0e48bbe26c805204580e21da84a21e9464f0ca850600594161c8833e0ca94162f987120b38016a7c8ef23ea971e1c5aa461d59af21ad864e20288124ce8f351c5c0160ca94163ea971e0cf85061c48a5a2f98b461c588123cd83122ac88c21e79e0e6629cd278a889354c86ed1e7cfaa0058bce48791e27f686ee7874717005832a5058faa)) (q (ReplayFast.packedGroup 6 0xb4c04a5a8881e0128b3622991227f6833e1bb9cc909ac04a732420f0129c8507ac04a712971a767826a1a987e60cf88a64489fda1bb9cd1070c27a05c886e3cf8f9694e8e12099914105cc04a0058c4d045c0063eb97aa012c0063e98049044cbd60e240e329a8c21012c11204581723c981c23b8aaaa37680e20de8c223c9804a5a78be20019b3eac4aa8a3d78e825a4969aaa39695070c0e20de9b3eac4aaea3ac8006012969e2c68a7a0388bf65a196925a6a4420b1820d05cd6aa045cbe2045817207087deaa493d5070c0e20de8c223b8aa3e28a9b3eac48f260388332070818a461964e6f341c3730934672b417304480e20de8f4a3088a6a1a2411704480e20de811630881723c98be20128016201a54a3da8cba3ab8ed6aa24173038837a0458c22044817271487e629a833905ccf26038817265b87de4a6417303882c691080063ad837a308804a6cf8a6a1bd9cc5045c1120389c6e3d292b5044c1160449b725aa411301281165a78bd60448b5203896824988a6a1b841170448b525a081166dc80e24988a6a73493d607a41170448b525a08a2a038804a4988a6a09e86e23888bd67354113038837a0f0804a00581563cc83322f893d297b8aea0d797b25e6a79e5e8934656a40e304480e204581724e495fe04580e207087e60cf81724e4804a6cfab126738d7622499c9070c1160388be20be81730b481720cf87e60128016070815505cc2d205c804a005815656a88de5a142d35a28173012801605581721f9833e17781c33c98be2505aaaa3088e323d78e8249a974505ccf2607082d29b7ab126cf817200141c350599bd05cd7926f19c5271d894e71f411704596aa038804a00581562f59b3e72f9c8e3d297b2347833e07040e305ca5c605c80e27be99dd05cc2f649881710bdc0e24e481166cfab1266695fe67199ce33699c9045d39267740e303892620459b726cf97b25aa8d1e72f921603da6cd045d26209e8be2045930a0f08c22ad2986e2ad8ade2feab1239087be30d411703892624f597b271b81165aa417309e86961ac966d038c04a0058156038969d05aca6e79a411700182822c682f64109fda0d9818a73440e32d4804a7319b3e4e496826899a5228a8a6a9719a3e3d699ad012c0063e99b3e2f78b3a05a8c1e30680060cb837a01283365aa96924b092ca3c981720458b2e452a05a4a988825a188063d48e823a68eb6910ac0203890710cdc16a0cb804a0cd87e610a837aab781161a2c1ea734442b0cb804a0cd87e64c3837a0128006ab7aaea3ac833a65ba4420b19cae3249cc10cedc5a4619c5d0cddc8e51b946aab7914a71f9c7a1f791850cbdb3e012816a2ce8bde00180160be87e60cf939267793a24e999c63c9a83a4528b2e045a05a4a988822018f5267299ba3a08e9ab008d1a3bd926647695fd0becb8666f41733c9a83a3e583ea01083e60fb8e3238e8e4242bab1a17487b9045cf2604540e345ca6bd012c0063e98b3a2f78c1a28a8f32816816a012a606ab792624a9827a3a680e26dc9cd27b996aa28a86b26778332388964eacf957677d9c3a417885640796f20908b3e6b840e349893d609e804a05c82fa0cc832e9718336a2780e259c96b21a58af50cdc3320cea4421a5906e85e96790cbd7063c591ed0bed2624f5827aab780ea01292aa5829616583a83a2f68192971880a57e9ef610a912209d915696f91e905cd2624f5827aab786b206181720cc8e22593833a750a5c66f9417349893d609eaade0128b3a2f7817297182fa66799ee6798f5a67a42fb1ac80ea0be8336202881e4e6a8390bec1861ac99aa68d881e7bd81d64c14173001804a09e81861ac8e824f58f322ce8bde2a18bfa73499fe68c9a460cd880a0be9216acf82760cbaa722ef802205c86890becb2e2f6905a4179172407917a9c2a866a28429f1a581d9012c04a05ac30a177941605a81125aa41cb2ce8bde963896e9488cb2138416b2f7a6060c285de505829e603816a1a381ca2f6818a1bc87e60cf81124fb905a72f8b3a2f78c1a28a80f6070aab60be46f30018fa6723468f0058bde2cea6060c2aade30685de505829e603816a1de8a2a27a81ca0628bda1a386f21b586fa04493ee5f797f24148906275a67e3a68eaaab088566ee46fb0c285de50580063e997c11bcc1125f797f23d697891a3c80a21c83361a981125e241cb0449cd105ac2e2ab78b3a2f7a6062a18bfa0d38f325d7885e3d08bbea1c816a07289b6316872e9be8b09177c0161db45035928501173cb3a2f7a81606a85f24a545c328d95b116dc3324ab450f2f29291142ca1624845072be8c2d139ca36ae1442f22e86f9035c666035405f3cf805d108c06223f4403274850d0f5cec61f543bb2f592cd0ecc0d2af543a30269e910e6ca6626a43873eb8005005ceee005436f3818dfa38480ea31e432b9ab8dfa381ac2203aa029042c47a04242932ff83a109bc5f60f5426b46f9fdd091cc8e85b41f32f78b3a17785ce056ab19) (ReplayFast.packedGroup 6 0x8f1917e84489d21f0993e29b842a829a0311f0d37265083e63e899466e8914a3d88ed69ed47af1eb99411efc1821328e591ecd94264287af3eb993d1eae9f256595223e9958d083ccea08347971e58e591e7c876a97470f059870d1e5c796060877b4ae8f61123d1f21de407327480722a6848d1e5d38e1ea818232d879615083e639887ae1ec892a25a8a6e100879e1eed5ea5758fae579479f175828a1ee44037e7a04e814879e810840235b89d232590311eec0ea08ba0fa82d84724cda83e84b889e15a47b332daa829488d6a29c8c5e47aa8ad1ebccb6aa08a669488d6a3178f621dee7b64f887791eac4ca06047a77e7a04e274a0411e6df9e08d800d175c79a7e7821a7f0454317585411e7d2867e7479b088822e8214797396818202584ca1cde8563d8448b12284728e0472f24f91d117bc2227fb443333f8f0a10c414b808a04e0529fc1141d09217b85ea86d447f8eba04a90386ce86b4183060846211f85061cda36a6d4a3ce398897e1cb81351cdc5060328c4a020847e060846204a872f0c6a281141c47e80c847e8f583628c9818211aa36a121a3ce1cba3c23e084627dd8cfe1419f72312815a39881aa006a97e1d0aa5e25695ee03e993111fc47e8008c49180c136180873511fc362312815a9fb847d180c31a453447f06086028d3847e81446031808e611b1c6c6802848a8d146c7120847e81246031e581821598c4a0d88e5a0e8879a8d2a00a8cfa18e35b8c9608886021cba33a22786c51e6cc4a396818215984620d8815a11f872e80f8f8206a8cfe006a97e115aa3e6304797060856611883620a28e59159db2611f846680441833128182159a0321e1c0824458361159c1820d88c4a05685669fba051159c1820d88c4a056856614c81aa0158082026a00a81387c235b8c9a422456709ea4b6020a00a159a04d1cdc31a884472f194929d0c3c30e79546bb8de86ba8dd471b22e925d1c3c656ac741833968c4a0608e611bec9c28f146c308e822286a41831be81b202d83a20d88532024a3268f580621f0908295ba92ea4aa19a187a3c21c3a281024c5321c58092060a1b68d385f61b0806242c87c1060ca5e427a56e42190da1eb81828634717905a34a29780621fc87c1024c532024a33e8d38c9635ba566297409314c836201887c2420908695b90de29780928fb870e8b247131c4a3051bec6fa06c47138da85668e146fb14c86fa1c487168daa3068e1a38a86487ae42c81811c5c5320e883621c585e2194871a8c9a34a8cfa34e8ce8d6e325889e961471b17880621c687c242190de1cb86c308886c11cbe3d21c8dffa8f5471b869a19a86da1a21aec3fa42c86b91c5c36233f845600691151c4c5320d8828a8daa3068e1a38a1eb908643786ba8dda23e1c3c65e056839e2aa46fb14c84b28c1a3867fea3891bdea5a3cc8355136c63a36684b7163a761111c4da33f862ea5a410733c84b6041401332a83ee16980caa5d86f602090b600484451bdc4b60a246f33328855193c0ca12d864d0ddcd0a3668a0608083766dc8e291b8c31a0f445bb16e81b11a3ccc20f9907d1a2c96a948464f020a985060c22206045df33085b2801419b32089d206644c332fa59912fd5c65788de657b44333bf897110ad5de61280fa64841f721f8e1607d438b0e298e26408826631438b639991e20e98c90e1d87e57581d6643435f0d79c0607381de5b7435f5819a1a07599a50cec33657881de571433707381d2622432f57581d264342fb2fd915241b918a9c042f782d8562884425f8b1825e884426b72588c6724424b001818606496d9070e34e850854a8ed41739a99c9d03febae82d40ab0cf8249012c04a58880fe5b5404b03d80f26a840178b2860e898400709a81723c98ee2acb826a05c81c200180aa0ba804a0058fae6f594a252699d6661888e055426b02a82ea17740ab0e180063e980a907ac2d63cc8a862d18f42442870e31e41178eba3e6181a38102ac0aa01296a102ac26a02aaa3e07a40ab070804a0be833209a82f62cd832e3c98ee2aaa8f9220283360cc811601287361d580a90cdc1ce0749c310cbc8422089c4909ac2f601282fa719804a2cd996e09a42fb01281c267542f70bd804a9719cf50bdc2f61fb87de070804a0f299d673d9bd66ca9b720cc925a41ca5d241b8d361a9804a528949a0019c663ada5b66a2918e45286da3749cca3a09ce68a5818aabd89c259342f7070804a0be82f61a9832d0bdc04a0bd8332193832f6dc9c490bec04a0be86a66f542fb070804a0be804a070832e67d8332aa684c10cbc1c20128f5667542fb66c8f566fa42f76dc9a59070c0063e981c10b4e032085a199070c386070a6e607a41c30e181c1083c43242a8de9070c1ea0708f2614c92f648487ee01296a26f59c8673284be0cf8bda29d41eb0129cf5070c386070941607a9b7205c41c3070804a0839bea5ad86a60129d0a204833e1f988a64489fda1bb9d35083c04a6f5804a08382d21a996a1)))) (q (q (q (ReplayFast.packedGroup 6 0x21682a1225e1b2821857e863479f8cea3ea15fa12d1bcc5da1bc857e905862286c425f30f825d116c79e18f8cc6116485b216846e11ea009042e416903a34a8eca04e8e18c8e04248933238486a008421220e0223f89fc121de022814861a7f0485b8d1a04a11aa381005c01688f481721688168e286068ed485b8e8a3ee183a375002c00a300aa5e3e68aeaa9d4843a868a66b16483ba5b99826ba481718786168d9481335b8db247e8c9a8d1480f2898c6a29c47e79728d1624587af2478a711bec9c68fe46f38d38622863469f83e857e8c145db85086228214483176931510ee34215fa1350fde0fa087a1910f8eac627289c284c40b33f78cfea5aa1b281380b2279822640343978dfa012089a19109cc2728e2a366186a19109cc2720fd860e86d42738ed8622865419b902862286a40730668be23da8f2a3c98f323d882728f488aa01c9b3e0f88e6a29a80ea10e8cca1bca522104a3c63348d0a8da83960258162118a8550e5e3d2844854227482020e54163025a8d606c81aa8e485320548d72058a19910ee3ce0d88c4a8c98872203834a199ac4e178843a8daa19a8f1a03224f82450f8c07209c819a2f88f6a3caa3d222a8e3a9dd9f468f288b61be93710e5d93662195de075a1990e2cb3a2ae419b0f888aa01c819a3838e1a3808389066c3e222a80720668dfa3848e060e2c0ea44442df0f1a281066c3e209ca3d201c88a23d884828f38e6a0e582de1ee85825d4a85695a838a844808a8f1819a86642df01c82720f888a20e5a3d2120a3ce3d88ea23a78eee1a785420b7887d1a7c46232087e63dca39214ca44a48a824e34c8d2624a8ce29b5a36a8f1849a24fa0310e5c4828f38f623a8836221f8d0a382a36a6d48395120ccf2357887e160419b80c8142085819910ac46a80c42d30b4a111103d7523d843e309ca3d222a807222c8e163848f6203a941a1ec83e2103975299c8429103db6e21c43e322c87b222a8e1203a941a3a08e168f484620e58cca99c976e0dba3c68ef8e6e22b8c960f8840e8f389d284487e63dca39214c8d7291292223108ce2125a369103c8b23848dda38e8d628f2889227087ad0e5e3d20d88c4a8c9a8c2a998c9a14ca3c60fe909648c91ca36f8db22708c328f28e3a8f38d2a24a8a710e2c672225a36a11ea0310c7c22686642730c7827292889ae2d38f623a78be23da8f2a3c98f3201c8d922ea8bfa21d88aa120885629a8e2a3428d023418b0a30a838a160a85600790350e2cb4e3bb84621d6838a221a6968faa3768f98396320840e86842730c78be23da8f2a3c988763d8807239a9b3e29a82723a088aa376869e21586f23aa885a204889109cc31e21d8e6a29a8be23da8f2a3c98f6201c880e1bc8271203c362312834a101c15a9fb84e109cc31e21d8e6a2f88f6a3c9880e29a9b3e3ca8f3201c8d923d8887238a8d0a09c854220e881661f42733328d9e40d8882101802e3abaa7209c812d1eee94661145831608f610c7cf620c787ba22a8e9e01c8e92215869d1eec8aa3d8831e3a780723a488560ca8876228878a22a8f623a78e9221587ba34282de0d8883a15042df3828d0a3d88ea239a8a72210a6720b748433128ada44547bb22a8f623a78e92215887e0d88542025875a210478b624989a3ea987d0e1d38a3ea93650c7c07222c8e123c98f6a2f08e1621d8dda2238e6a28a87ba1a99916642991a0e1990e2c9878a9fa43030c783022c2487721da7763d888aa01c8e162158f2a3a48f6a2f888b3a6088b23eb8faa65748b36558fa665648ab0f983ee0d848a34d993823ea9389227d85a6118fae6154893641991a6429912aa3990d223d89661f8fae624488b8b1a2ba270a2bd220c2021f985d5160c362160886121fc3ee366911121dc07238e869e357887637e8f263848ffe3da8be21ee887e0d885421338096a1686c121fe7760fba60e08286c2133a7f2312487701c8f627f8880e21d8bfa5a08be26ed8ade3da8d963cc8f2a9ed8ca121de9821a98f3521cc3623668ca1216c362312865a05688239fb85651a7c82260e86a61a795c1210c1aa4da883b02587e606a815217a479b1f08799208d87e61186a257548176258fa662648136168fa6617480f57a87fb57b8fa657544830d88c4a0569035119c48211984768d144838c184828e046f30f986f11fccf36704441f900a37e8fc8c8a80b42df2d584c6b14411b36686660a387f238a82de0468c06340841e99c47ef1fba3f51fcc66698a47ef86998ee8de435f0d7a171157c55e0f347e7166a8c11f6cdfe40b47d703a83e67cba736082c20a94e820117ac5ea86585e686445eb17a8fd51f0c23a08ba1351b0c6c2811822a7f045ef17ba1711efdaa66ab9aa26adaa8e6aa47978c1a18e8d18c868d4434b3668d0a0d2468b022a9b510ae3c6274a111060c9d2272a3c61a2a3c901cc1821e5842a8f4a3d635b8e623968d5e1a2a3c632d8f02aa0917e8f6a1ee01ca11110ace5a39887968f481821ef868a) (ReplayFast.packedGroup 6 0x60817a3988d9a19980d67fb83d20f28c2a0e7a45e4b7a60e1fc417b3268e3a0e8a052810817a0fe41837f086c209b8181078c462806805606a418717ba28101bc06e8e1800e1b6827a13584ba1a7414316ba77901bc1e200386d61b684d615f825e903a13e01b9f2e050827a11a9b92061988501bc4ba86ca13e1b6827a1b584628d288fe01b84d2813821611a909a1bc8942390a405097c00e1b6857e135840e12e825d0afc2be80f425f7cb827a1188eda134825d103c4d600381e212e86da09e86d6118857623f84d21038476390843a10a89424268062016a0dd11dc89602e88fe3b686f235b820e80b8f7611d457f135800e12e8481156df9e156a021135c00e11ec6da06c44773bb87f1078c4d6003414311d8925040c21605083d20f282ea0de81e2040447730fa2c5078c1e24018fed11ad67600195c510ac42a84d821686a442b08c822682142bf30f9fed097c40e02d82be097879d103e00a15f9f9d100c5ea47140671e18c49005e3d280ca3ce8f18c8224f8066426400f005807200389950f6e5460f641a78daa3861c481a68c143236e880ed0c1ce620e8a0021c542bf35b8f82187820d069c0627f14093312809a024418338ea051051c2be11d8472812400f10a800e051877a8044147003842a1cd80168daa38601c800602980968dea0fa08b89d25b6400f10a801600381460228735051c14611d84724e3a049051e03211e938e8f3400f10a80161de8072103800e051847611c9e56796a04a32d8e3a7fb83d20c18322069892a25a8401051df767dca3d280ca11211ea3ce32d8e3a8f58d6e8a083d20c18322069892a25a824a0608a928f1400f01c800611a879a11c800e05196d911ac072001a3d280ca3ca844823227296d910ac0163128362056842a208a36910ac0163128362056a7ee109c56610aa325057cc2a0f4410b245a0f9005c0160428586218410b3d880160fb810a05784263c9832a3da889e2f08be60019ab26ad9aae6a98b2658886922939242062828684fa0fa837a1367f98c9aa568e428504427266815f005810a1f9846a3c99ba27c18f6aaaa86322e587b2001860a2bf815e76e9d1670096da76f8426290a37d1ecc7e60fb8f620ca87b2182815f0578e551f9ce3e15a446b11a860a269446b042846a182ce5215a446b22c80063958116057c3e223d895299b814611aa34a272a0dd051e04e2729f9d005c10a120815e00583e63d89fe2266aa920ca8be6227976e0018fb66ab96226ac9aa63979a95005c10a1208f624ae8015045ddc676f8fa2770401704284823d88cca05786d206781460f9860a0058e3e3908ffea0f811630fa23d005c0167c1460b04284823d88cca05786d206781460f9860a38f8e421f98922106898e006801e00aa552081a4da223ce0a44447e722c8006045a0fa804a37e08c86075b996ea3e896e1045c7e630f860611e81151f9e2c211e9fed182c10a120815e1b4819e1be814705786d214c810a1208f6206792ba051419f7f88f620f992de1f9914a0ca976e2238fb60019bf27029c0e59d8e5e700414709c8e3e39091ce182a38683ea3660e5a0128df8c82016814635c89ca067460b11e86091f9c78a1efc0066f2415f3f2810b4d7810aa698f61042c9920428e4238f8dda1b787e63ff8dfa3848e060579112010802606a415faa48f622f98e82a9987be057899622747bf0a8898e22780061ef47e70428e3e1f949ab2d59226908939d1f9c99a15ac2a2057c6e223a410b1f989921b789aa394a6ae14c8f623a8aa66042808221081aa15a815e3cb8da526ac7e6269d38e395499b1ee89970019a7d1f9c9922658e561f98f26aaa87691f9c7f21f980ed265c6de3948a16265899a353aa923c99ba22e58da6983913601081a9266dba29dd9405265c8161fc49931b481b1262cd0aa29898a1154327191863e0c9498b00b9b725d94973020aa4d254c9528114957034828d248ccce029841a1b68e71181e022181a03d1b9c6e624849538d0846a8df46238ffa37a188a1a524ee0467e7821e7f04927905a386187a3e9066c19a8df48d7216a41286b86268f94883220a0511cbc0d2a03410b0a8872e042a3fa8ff9ffa810410b0a883fa329909648c88d6249a40e24f8109249c812912a3b5248c94281046e724d893a812463b3428d9a18e8e42118a97211586e61ca802e5d99b724d687fe38a43f70fd8916087891f86b846e8634917837846e84e48ff3208c8e8d248eb884a23e11ba2c1182dfc2182a021184c626184a3b515ce77615c48df8eb86168f948d7813a05247ea0491cbe34a8d3a346802872e8cf48cf6999a763ea9a6d15acf623a7866a09c856a51894523ea944922bcba22eaa75ea59a96a03281320b5897aabc47e70a8884209c456b1f9911103bc0ee15a45db176a0f9228e14283e860e840481709c86fb205801730f80150f8c3e290186fa84f485b21684868149fc2189a03d216e34e86386268ce4517480844e1148516af98c46a2d42a3)) (q (ReplayFast.packedGroup 6 0x23abba00b8009023c0e601b80621638032003965e18b809a2668732235406f018858e00c800e18b9202a5b844e114801a036800e31183a6395a95e05f8b922e5a8ca5038a262038a722d68775015c062019800e18b83ea02480561c397722558c463168c5e318ac4693183d21d78f6207a8ead015c066018858e00c809214c800e597862e015a96a1159f9e8029e5a8149e56812802eaee806d015c066018858e00c80923958532003965e18b8c5a3448d0e11280b2035801e015808e14b975e0f2a2128b2a0b68ae8d6e2748259035c13204a897a0b59ffe3daa95e2e4aaf102cc066018858e00c809214c800e597862e7e7a00a796a052795a04a002806f02c806e42540b3018800e597862e2e28732095885a0354093003806218b83a6a5ba96611384521459e5a8149e567f080da343aa76035862680f815e8204033003806218b83ea33f8fde1118e52a589e9619a801a00b8032aee850a01d842a9dd9faea3283e257780065b64077811a0527f0893a27984be00196dd019c00e018862e1b740630038062120849204686d201d811a1b480660038062120a3b20249f7e7e084929058e5602ca04e058a3b2003819e18583b28fa40b3032868a022814a04c409384f84923f78e3e394a1b2905a406087809214c86d202c4093394849209ea4ea0f8824a577406700380621208492019864601dcd0a115801a1cd4067003811a1b48062120849201980760589772317a96e3d89fe202487361d7aa420f482e20ec83ad058c48239580e60038f62a57a85600680a61158c5e34480923c1880e2e98255024e856029848d01dc11a003806212084921b4809202280763118419024c11a1b480621208162024819d058c876067411b003806212084920468cca3d8411b95f8481019c00e3f7866a019800e018848212486d2a58801ab064067018848232d800e3f784920fa827aa6fa4eaa65863e18a855a39483e210a96fe5c18faa5b6406300384a201981b28ec85ae8d2853200386d20468e3e34280c639086729038456813a40686c80ae10880621218942089a98d046c6d216ba34a14c9f7e7e0800e905811a9038e563358142813a75e25c814ba5aa9660b5897a503414312188923bb80ee0c8813f3b88c15046ce5202ca405019c00e1288066003864634280f34e58455024e02203ca051019c00e1288066395800e02486420348152210a96ea9e883a05082e2046809a266813e90484868d3413f1cc88de121a312185a339046c00e190872e2ff97720fa830e808a05250380d603cc6160af40d71fc8f063d840930198e5600381b216b86d2024a75e25ca96aa59808222b82d625ea95e3da8b92503409300380924e5800b00388f200240934e58532024844e1158cd202680d6904a34e22484863bb80ed035c532035a1ae86384867fe40d7184861a1cca3a1026c46a233878a1fc80f2001875e5df4093220a052431806f48c8811019e00209e800e12a86d2005d396a58400f01b800e00580661318c49019c016003806613180d5019c06e00380161338065005c01601ba36a01ca012024a0fa08b8159024c06e00380921388096005a386804a36a118a8d68d986cea16a191024c06e003809a005a01201ba36a01c80060038462132a3060698712088823a864a23e8df81a238e83a21aea38901ec5d60b4405b2c88ff1005c06e0248c4a00384c604f806e00380921508e5a3668e6a3128072005805a1d8807a2998b5605685d619987d6046407b0f485423968d9a39a807200188aa29c8eea223405b003806e024813e0058c4a11880721508e5a052840a14c8d9a39a805a01e8a6605685d608b86661f5811a82d8b5a0f4415b001968d01ec06e1508e5a3668e6a312807200188aaa2fa52229c87aa045a852382841298f85d61fb969e23196d5016c46201c8542396814a14c8d9a39a8c4a0019f9e812807a7f0a85219987d629c811604689661e94017312a11200587620f4a281005e032016a3ce8f48c8201c8006118801624a909a0629c95005c072001a8be94881160628015052c00609e9f2e092a086844a13a7e785d617d86c904fc06e024800e026c4ca312409301b800e1188092035813e14c859a131809601c8006a168096026840205283da11f414b8f48162338a3cd04fc09243980d701b800e1018361024c00e1328091026e03280885e61af90da945a85a052409301b806601b800e11881b2035809a024a3d20c1823a38ea405024c00e01b83623588d5e3548d4205e809208086663668e3a056807200188aa3d89fe23cc81aa4e5813e00aaa420a38c7a3848e7a04587ce0e7888905ec00e01b81b2035809a0248e3a1b081770c7a3c9024c06e00381b203585320d8815a11881aa02487228c9409b0d8815a3588d5e05d807200188aa11892da5b596e25b98fa215c8f6a06a96ea2f9809a5b6969e25188c65b7a3c63848091035c00e01b81b214c83620568d5e354807200188aa118a0328139e56796a00a32681e2) (ReplayFast.packedGroup 6 0x8f287c281141b708c823680c417b84487c27e741470028e46392800a37481b206d40ff0b780fe23b969d04bcdd24294097051812e8da406f05e800a01b8096374827a07d876207a41f7067800907ac3d230d41e38f189c68f2419f374a87905ec06e12e819d050c4c6105412f051848a80440cf825a1322a6a145031c79a80ca11208ca3c9025c00a01b817a033812e02583e63749ba209e940a03180ea4b781fa0f28c3504bc0ce05e866a04b40c703188a214f8141068c00a374827a33085c610580ee02281a6844a0fa11c9f9d033c00a374827a05e80ce1fc80c61a5869a18140cf05e867e00280ce374827a0688c3506dcdd209e88b206980068449f9e1f08605025c0967c341ab374827a22c81a6001a1121ab8605069c8b20018192045417b002817a067c06e00285b2a1e4187181800622c417b1b5881604c41438d985fa8ed412f00284021a08141033c4021a087f1020c12e29c80ce289406f01b8179000c0021549e9901bc00a01b86d606186da09e819e02086fa04c419f01b86da00281861b5827204c827a01b80831d883d202041331fc81321e44197345a029061c47a01b41835029ba105ec15e00241773748009057c1020f7414b8d1a13a152a3ad035e33a8e8854a84b408356ba0b501bc06e035808205785c902cc14a02c93dd058c0ee0468d5a6ac9aa62919aa1054c15209e415f0028dc23748dca61a827aa31814a9ab88ce03181531a68696588414b03ba60e0c841436e8940a04cd4525128fae51640c78daa392183a3d5020c00a01b80de3918a1603680d63708dd2031827a100a7c6020a8c606b81323568d3e1fc8ed66e8411b00187b9035c06e03585ca041c00a040cdd206c40f334e8d2291f40df119a36a6d4a3cd036c426159a369035c00a01b8682031cdd209ea7c6054a61e10985468c140b34fa8fae4fc406f01b800a02bcdd21b7407380aa47d01bc06e19285e20028e4a39386d209e807265d80ee3bb809201f809a900a0e68dfa342323a02e10d80b6811409b02693ea6b38ede2928a366b19ada24492262d5808663e409b3ea8cf9024dab25889aa66ae8a4e8f88f82902406f09c806e002807223393da1e4408f247a19101cc00a392856901bc2720028e4a3938072864a1b6863a1aa86b8cea323846e01b800601f98563ea8fae2908df2a648d2501bdab201b962101cc00a3938e4a09c806201c807e023a38a904a34e90282462948a4a6b3408f09c808e8dfa3428eaa40202e8d7a323a02e3e9820d023c9e60239ada9959ace2929ac5023c9e63ea8fae2948df248f824e4288d32a4ba38101fd2b258d8faa1e4963d01cc2726ac962201ba37e8d0a3aa90080ba323a02e3e8a40a35e820d01bca4e6a940630028e4e39282a228e8072279806e01883f623a831a0f3813607da06a5c48faa5c240738e2a41211ba34d01bc00a3928e4e28e82a201883f65b7a65606588e9018c00a39282a202088eab0a802e9ea405703fa28100ec50615540171b1a32680c84868f3400f001826a2a7400b005803a3858e12002805639a800e3428072001808e0dd806255481b601f845d00ec00a0158e6a0038016023834a2998a02024837600e8d0a01c8006026849aa35807a4b6806d026c00e005a92600e8d0a0028c4a21c94364e5817e1178b922f987561d687421cf8b61023c03a002808e003409300e800a005800e196808f125836100ec00a003801600e8e162628581018c3ca0d7403b003801619c800a34280720018062150865aa5a845601e803a01bc87e18140630038016342806219680f1018c00a0d8809600287360d8405700384b2005800a01c800600386720188542312865a0418d9a32d898a01e8056950406300380160028062385a962262801ab068361018c01638e800e34283ea018865a0d2a9621ff803a2e59fad018c00a01840671b0817680c4017002800e3968e620058542312849e32d828a01b866a003800a1508c4a127828a33f807200183ea023807a0198736006a961023c49e25f808aa93406718188621449111005c00e0028e5a12c8016019800e0028e5a9dd806f0a2866a33f83ea970a83eaaa86527a54017003800a39684b20028e5a9dd800e0058066003800a01c80063968e620a2866a1938cfe0fa81b24e58512a5f84f631e8a8e01581860f483ca0b58c06256875e35a40575b896ea3d88e9201540670028e5a018c00e0d8849e45f40573e896e500cc42a24e400b00284a2003400b002800e018862e00c84da18e8d0a031898a0d28672390a13e115a04e278a1b21ff80ae03680562ed81020ea4033002a4160038062597a34a7df9f8218b86de14c858e00ca40e3958cd6050a04e02480caa5a91fe3448d0e01582e203580de007897a14b81360c0a4c5015c3ca8b1400b003806218b800a18e8d0a26280ee115803a21f400b0198062003862e01580e601b800a1c3977208481663168d12343852e217a4c60d383d230a872a2ea87cd002c0e601b8062003862e))) (q (q (ReplayFast.packedGroup 6 0x1580661718012a5d898225886861d2874e374904609e8a8e7ca8b09024c00a38b866a39280fe32a802a0fa8dd237080de09e80f22e7810a1d7a87a0f484fe024410b00a83ea0028e2e19a8caa37080f22e38cfe4118a8e03f8431041c18206140ff12c8029022c08a80c40df32a8cfe0fa8dd2370a02a41184129728e7e06ba97e1bf8746a7540bb80a9355025c75e02540b77cd9e9e7d4409f04f9ba1025c0ca2d78fd1018c0627e7408b8088536802407f8cf807e8f1407310480720f5a82a1c04083125a7c5011c49600ac106002804638d80820f7802a3858c0236080b9020c00a330808202280b6131808300a800a0118e323ff8e123858e2e38d8d8205e809602084e20f792b2027820a7cb8dce983409f00a8046385961a384962e58d800a38c8e2e38d809ea20922e054a7d257c409f14c962a0274083002804638d8e3205e802a3ff8e123858d820f98cc2983a83e037820a64e808211a40df00a80460f9800a330836e2a38e0638c8ffe9708e3605e8e163008d82374846a10080de0d540bb05d827a02e8522368814605b8f3e2ef80df38583ee38c8ffe3728f4ea0f9a7a94440cf33080c702280b73748415027e3ca86aa40263ba37d015c05625f8079020e23e8a085e68984063808854a8024057018816202d402b0028dd2015800a0118e367cb808200a406f063a7e500ac04601b800a38c8d8238b80fe26a827a0159f2e0378cc20f98e369e98ede04baa86031801a007802a027820611a969e49d8e92033aa26092869657540ff002804601b827a0159f2e0378e361fc8262069a11283e85e684040df38d8e2e0258e3236083de8c782ae13880ee26a84c21b980db6a89aca3ea9ac501bc00a374804601586660028e3601b80830208cc2037408310d83dd01bc27a0118e1a03a8e0e015866619d800a360806e0f98cc22158082026c3e610480720f5a82a92e875a95f4083002827a020806f002804638d8e2e0258e1a015866638c82ae13880eea47809aa5040570028dd2002805633080de01b800a015804638d812e9e9801e01e82fe100846901bc00a0158cc20118e3201d8d82383868e036806e037c08a050406f00280560f980463308e3201d8e0e198a8d699c8e2e38d8d82025806e01e818604ba5ca80a80721d8809e3c38b9e16880dd036c05600280463608e3201d8e0e1a3a6720f98cc2104885638b8e3619e80da04ba7a6972a02a0f5809e0228f0e1c9a4ba2d78866037c3d203f40db015800a0118e3606884c6015800a020c04638d8e3200281869e980c5015c00a0118e3201d805501fc5368e9407722e88be07140570028dd209e8dca0118e2e38d80de38c8d82015815e0fb85a61499e86051a12200780a63d3a8ca14e8076069808297295a6078a3ca8f1893623e40570028dd209e8dca0118e2e38d80561388e323608e0e03683ee2158412042875a1d8a5ca80a83d63c387062bb8c1201f410b37484e2023827a0618c120638063018a085036c0460028dd238d81b20f74057011800a38b8e360378dd201580da38680ea01b40db09e80de1699e86051a12202987ba3d3800614e9aa6064807501bc00a3728d820fb80ee9728e3238b86623868e0e80a80723c38b9e2bb8b5e1ee84f20f18006a47a2bd015c00a0118e2e38d80de374827a38c82ae10088ce386811aa474047002806e011805502ec2fe971aa6d02de19a087a3c9011c3ee0608dd27c1804622f871a19782fd029cd8e1bd4083158879501fc6e20438091018e11208aa135015c07e118808201b800a018859e036a8d6313812e007808a02982fe17887620f4805682d9fee8b0a23e1f4a2b9023c1167348fa63ea9e19020c06212e807f002806ea34806101de11283e8c868214063036800a01b8dd209e806201d807e0028dd21388c121d88e663728d8e0fb80823cc86e202381660bf865e024842e0b6a6b607e812229c40930bd82dd023c66a972808e80a8f0e5698f662b99bae29c408f345895e1eb40830fba80a14a9662079801e0118082972895e06595a501fc0620368076002806e1388dd2304827a06986e282d407703680620378999018c00a3748dca036806e36383ee39385920428ede01886d612d8da20bf8a1e007a5a21348032359807611a85da06693121884063002806e03680b60fb810a3b78eee1648e4e37486de178863204c8086018809201f809a8df841e02ea1a9018c06e0028592018808d04cce4e0a8803201f809102dc3ee0428ede3bb85923938dd21698c12a7485e218c82a2024807e026839681180b6107410b1648dd209e8d8e04286d612d813206985d9042cdd209e80ee0a88c120698109036c00a01b80da06da8d69258e4605ea8d23578185058c236086a1a9036c1aa036806e058800a3928d5a357860106ac0da137800a39280da03b800a374806e30481a9051df327dc85627a640db01b814606d80da058cd5a0028e4635783ee3b7811a6a98162abb9aae9d19aa106dce4a002417b05e81b6) (ReplayFast.packedGroup 6 0xab380fa45b80461d89809020c762613407322681d2607881a01c404b00e89ae29a9b3e9288be21f783c25cd804a5ca88062068f1a37480825c880fa01c973a3a8896e1d98ed216f40831d68d5e1b697263968ec23768f6d01ccb162318016226a65a08689be45a404b00e89ae29a973628a87de20081ba09e973a56886b22f488c62c5801691d80fa460972244c875a4cc972500ec9ae29a9b3e28a972e649939243e89a2609992a20c81d229e8bd27f2901200d827a20098ea3c683420be4037063aba1006d5ca629800a92882ea0f089ae29a98ae1f7804a0208b3203d880600d8ea200698b100dc9ae29a803662d80f623198b262782c201c403737480f62cc89ae29a80ea28a8be22d38bfa3b482e21d680363a08e9e3a4808a4de994a63d98522068f1a1ad93f62298ad6449a43e456803a623408b03d8b32231803f418803e62c40870d285d1012c9ae29a87de20081ba09e818e1ac80822cc80f60129056404a67e62c801604e9b1263640836cf98a901eca4a28d992501ccb324eea659015c0060a09795002c056001800a5a3405700295ea1fe800b1f7800a0158072770991a4e49a2246180e27734073015800a001995e01e99524e4983620c8b525a08a2a6509b3eab7992e65389060749fcaab590120b1a75201c407b001939260d883265098366cf80e264b994e24181d2ab5889a0b180fa01cd8de1d59859015c00a4e480561f798a672599c246180e272640670cc8cad002c0665e5807a019800a1f798a601c80126cf85021739c720cfaade0208f1a72a40831bb90520628bda72480f6790882e72640736cf807101fc33e20b407b0199c95012c0f6aae403b9918d1ab00401ba818fbe2308276459a659002c0665e580661f788026c59c9606381b23cc8be22fe9b3e62980720048a862cea05a36daade0c2850225b834e3d4801a002803a4c880f601286d676a9bfe13b9db501cc28225d9c9101bc00662f406700198be015c00601540632418b2e2fd82c63ad8b7a49e40573e998c1014c3424d14047ae58f827f2403f81ba65900ecbfa2a180520068bad00cd512001936d00bd6c200195d100ada120019825008d6d600195d9007c00620c8826606401b1ed919d005cbd244040130559911002df8e7ec854e7e44003000800a004802a1908dd21b780121288029004c00a00a80020048016007801a034a96219c8e663748fc221083dd006d77231180c5005c02a0048002007977234380d2a5886720fa800a027801a17185a600583223748ede399827aa74807ea038a66036401f0028102000802a1958012002819e0f7401b002802a00080123748fc2a1e83dd004c02a000800a011815e3749ff1000c02a0048002002801a12980ad006c02a00480020fa800a007801aa5a8c62342809e374827a041808e1fc803a169806d007c02a00480ca000800a006a9661d780ce50991460f78dd20bf401b00a84ae004c00a004800200780ad004c01e0028dc23748dca004800200a801a171986a06ba962115801634280b1006c01a007c00a37481b2004802a0fa800a0078e4e1e48032061401f004802a0fa800a01e818600f807a00481860028dd209e800200a87da02040130028dd206c80120028dd200086de004801b002800200a807a006a9621158d0a01c401b374801a00b812e0bf83dd004c00a37481b200a84a2357800a374802a0048e66125875a40b83dd004cd5e0028dd209e802a0fa8dca0008e320158d1212583de0519e860bf8da2029801ea32880d000c02a00886460fa8062129866a032845a00285de18b863e000809239386d209e808e06c818e84d80d60708a362938a4a3e080669959e25000c02200a806212980120fa800a000a75e25c8b5a1d78e4e3b783a64234003008800a01885de00a84a6191866a18b80120fa8e4e1b48dca3708ede09e808602d800202581362d589863449069019de067828fa676c4063018800a16e8021018c02a008864618b863e00483ea0028e4e1b586d200c827a0248326a50a87a00c814a839806203581c212189423e0a18e5be89e69959711008c00a040800a00a83ea00880920228dd2019827a03b808e1ab818e84440930198185022c02a12b802a00883ea0028dd2019818606c8079019ce1600fc66a06040230028dd206c800a00a801200f8066022866a3708dd209e83ea372a5ca39980ce0f781467a186520258dd20328136451812a2b88b56a9b80222c2855e9ff873e0b9408b032865aa62875e509868a0f740670028102019407f022a31e24f807d019c06600f801201e807319a802a0fa800a3748182a50a87a005406700f801200a83ea0028d82342865a19b8e323858076019a9420058cc231e8cc23608dd2026403f00a84ae002802a0fa8012110803e015ce6619a8dca370885202e906a2b98b56abb880d00fc02a110843e0fa800a38c865a19b80763608dca3749046026807200f83dd004c02a0fa800a33f8caa03f8e4a38b8e4619a809235a8106)) (q (ReplayFast.packedGroup 6 0x1ba817e46387be2e4801e022808e7264087006802a1d7800600e815a71580a63568a4e2d680861ef93fa662876206f809a69f80931ab9b09021e74e47d9026001801e49c8c66726402b0568fa2001802a00ea666478915634d808602a9dd9021c15a00e800600aa6664788d3645591de99f8a4e029801a02a809270293fa48e81be0214093001815a00e802a99991e24558d3600680aa76b91f640980921d89aad02ac18a0019c9209a9062277a42a3a08daa2e08f621f78dc5029c00e027c00671c409b0019c99021c0067729cc68059dad007ca420758de69d391de99f928227c8b7e021400f003800651d400f001800e02782b60078b26729401f302809a027800e2f9aa921f7815a0cf801e00e40a303a8ffe0a48669027c01a0038c0a026877e3748c4e025cbe60b3a6a63a8a8ee1d78f5e22d8bba0c499921aa83a9003cc0a026815a0288dd29b9800d007d776999400f0cf8bce0019c9e51e947e51c8a7a2c4800e725818a2938dc6999a78a02591de478828609f9c9a007a67e455882e26899a2ab0a7ea3c78f221e3814e2348ce6242400f2c48bce0019c9216a91e27f68d36725809e00340a33028c4e056833e0068bce00180a21d78d5a2d7877e0b39c9e51f9caa29e8b123c680a6726998a9e68886047831a0ed82da07b40a72908c0e477abfa72540a30568006302809a374833e7279c9216a91e27f68d3609a9c962f1809f1bb8e829e340672d7832a3b2ac220198f0d026c77e2018352000409740ea4be06f86927f9404f2398be62a18d5a9a98ea2022804e9789069024c6a233b404f01388b6a3b82a9022cece595401b30280060f4968e5e5801a3629fbe71c833e1db8b2a001808a024401b00194765e5968e30283d2313808a02580520a99c9e725801a2009241025c0065e58c0a313808a2ca968e71c833e024e78a725408f0e6a029022c00609d828205c40873b0884e678407f28d808901ecbde0e240730029299019cd3a0b240632f28a31014c90e0dc404b3d18519011cbce00a8046303a66629196d5011d6da16a9da500dca7a0a083ba46e892e0bc40332e69f0500bd382001952100acb12a5540270fc83ee01794e1008c3322d2401f726968e0759bc9002c0264e4800a00787de0088039009c01e00180260c29c9e007802600b87de1fd800668887c65f440270028f26484876e007800600a9b160028f26009402f3bb802e007800a1f78b76008402f002ab1203a801e001803200b8252770402f00780065f2800aac49dba3c9802e731913e0c29da6484a6de5b69d162539c0100bc01e0018eee0028f261f787c668592120ba876d00ac01e1f7800a14c88066dca5c62f8920a00a8023ac48006008968d00adb3eac480ea001803276e9d167009da668582520b181de2128332770838e3ad8b2ea0d96d9007c00a3c9802e00787ca09e80366cf804a018802a011802664b81d264698fe500a71500dc06209e94164e48f26ac49b3e012a6e600d804601e80260149919009cbe23748f5e9a289ae0ca8e4201080260f983ee21e4053625973e387992d011eb1203a936e011403763298d2635806500bd5ca00d800a1f78eee3c9ab126cf98ae01c805260898e664399060d0802e3b89345014d8ae01c9b3eac4805262c98aa605989e42e98a1014c07a3c98ee2a8fa636aaa880a376805260b98f262283420cd8579014c9a201486a607592522294053604987a014988101cceee4e48b75019d8ce5c99876241919500dc7ca007c532201800a9719b72007ab1203a80362f8920a3088a2a00a804a018806664693620944067ac88089018eb1203a92a209495e9012eb1203a994e4dd825100aeb1203a933e0949835007c532201800a9719b72007ab1200d95d664398ca61f8be26cf807a2688eb6075920a641a4666088b2e24182c62128771007c00aac4803614c87de2018be26cf9b72971920a3088a2a00795be11a95e20a795cd007c6b2007802a60b981a6048906268881e0758c2627b401f1acab220ce801d011c2526504037577990a002ab1264d85321f786b22018be26dca5c648298d262181da60a402f0cb991a57598ca641990e01e8061007c8a64088035006c1b24688279002c01a0019caa00680065a3800a006801e00ea4a20f087de1d78006715806667040230019c9a46199c1007c00a2f8801a4e49b3e0078ea206e8502173896e20185be3b487663a8896e9a9a8ee028a6f294889ae29a86da65a8086072401f00e939204489ae28a8be21f78a6a0078056012804600b80aa00840470158a7a001818a25d80460d99daa7568f1201f9051012cbe200187de3cc8802011824a6c54047001805624683665f19daa416905e26891ae45e82ed00ec006725401f0019c9d005cb16005401b63095ca629801a00289ae29a8a2a62b803a012939243e98b21f7808e09e880200798324eb98f5007c0721d78046007822e0858c2604e408f063804660c8832022c1d27f2901200d40472f488c62c58016) (ReplayFast.packedGroup 6 0x19c960628bda006803a5e580f62cc9b0e005915e6709c9e2308a862f785ce14091ea7e785f200b802240080866cb808a00280120148d4201e402f0068bfa219804a26da81d001d68e000c006572800600b800262e402f028802d000c02e3c98006000981600e801aac498b262b8be201c804e010807d00bc0066308faa01840030018046627801a572800262e802e62b98c23c9a6deac4987262c881e075805a023a002063809a008a08684b84ea024a101016c00600098ba00b98c23c98071000c03a00680063028faa3eb800263098be443832a0089b35011c0060118006016806300b98b9016c0063ea804750598c100fcb221c7400b002809500bdb3e3e9800662f806a00198aa00198ae00b8fa601b402f00198b62c588c62d3805a001803a5a0802e0118a6a3a080f600f40472c588c62d38a4a0028bfa2f89682aa1a4a200b8a6a3a08e923a7906201191b23b3a4a6018a65a2529736240831a7988c29018c0fa01880825cd406346c917a469a67e2318bd2ab3821604e405b00195c9015cd42004402f2d3800a00b8f629948f2a016404701680463da40370a998a65a39c9e7259c9209a8056292a1fd00cca6a386803207e80e100cca222878ae69d9402302687ea1f898a5007e4aa477907697f89322af9fcd006c00a006803200880ae003809e0cc801e1f79b7271587ca9719bca00dab75008c03200e8062019801e00c87ca72a80ae003809e0cc87de0089c56794803741b9fdaaab9c95008c01e72a80ae7278b12003809e0cc8bea1f78ed21d797960ae80221ce926a414905a3df8e8297391ae00d80a900cc01e00c809e029c00e629403300780a67298b2671c8fa272a98a613e8f2600c8f9e71582c620d8ffa28a9b2e385808a39840330079bca0299ca63e89caa3c9837a00c801e71c883e62980a67298fa272a8b2602c904a92a91de3849c9a24c9c9502cc01e073968d029c01e02f9c9e02c80a602d9caa21187de6298bce9a9827649b838202e40bf02c80a600798a60d0801e1f79c96371968d02ec5fe5e540b7007805f3b2803a9ab9ba60178dda7269c9608f9c9102cc09e00380af00798a502ad5a672440a70079c71018c00a313401f018800a0288faa00740a33eb800662f803a9ab8ddab08805e62c98aa08f98ad018c0063eb98be018802a0c580a5018c09e00180a262883423eb98be0298006b0898b201898ad028c00602880a73ea98c1028c09e3eb800662f87de94c9b721f2886a627802a1a581dab0898b1027c00a675803a6708faa3eb99de676a6ae017ac2237699c6672823e673409b02798a1023c08e47540130048279025c1f209e409314c81e5023c532b104053014827901cc07209e408b1b48279021c00a8e68eaaa8140772678bb2980406b0028ea2a3ba39a25b402713987a246181d2404856e9a740130048025019c0120ff405f0048c7d016c0124114053004ac01013c012a944047004841100bc00a94f402b1ef9871006dca200198b9004c01a22d80122cea36e47a8312232401b00480ea2ff8c722a28c763148be60118f260db8d2e02881fe9718359004c0ea22f8c7231d8c52004802a18d836e3c99f06aaa880a00b801a001800e52f951654393b20b18059006c01a4e18fae4d9402b011801300680eaac48a6a2f89b3e5a08b52014802a00492da82e804e4d995165439246539402b03a8a6a01d81be0139366545951e54393b2915828200a4053006800645840471ea801b00692e600b401b00680eab08952a0019389006cfaa00693b20039365006c0462ca88b63ea92daa3b951e545a6660069365011c046013d31e0019301011c04e92888b6a3b8b5e03a8bfea7a802e014805e00193b252f806654a9e5292a91de2da8045019ec2203a405f013a4a200b80ea4d98faab089389014c04e928802e4d48051013c04e4d483be00b80530038385013d2e60f24043001981620a987100ed476001934d00acb6e41b40272f98dd5007d8c20039cf5006d1e697391e27f691de92a83320a082ba91590ee0da400f006800e3028006029834e007802621b82b23cf9b72971a53a147a8423b58e120db82661c288da017828eb1080c216285961da8d52138401f007800672a401b0078006006910e72a401b006801e00380065388066757401f3028f76313801a0078be600eab16001800e3dd802a2d18a860b38c06a3b8ea29a988b60a5804e0d38f320148bbe3d780be0fa80420f98c6e5448dd226d8d5a1d88a4e29993de1b788e1013c006538804d00ec006006800e3dd801e302803a313402b00a96c24b5805100ee6a60a6a8ee01a94e29bc809500acc0a061401f3dd8c0a313803a006802a2d6815a0b38c0600180a6007951a54780861ba817e4639c0a2e487620229aae80a86a20e687527724087001801a6c580864fe998a1d881be77280926ab408706c818a293801a0019c0a1a687527728a6604986de847401f006802a029875e2d6815a0b38c06001947651f9c560219b16))))) (q (q (ReplayFast.packedGroup 4 0x72681d60059ca272598a66cf9392724979604e80f659a9199007c0020059ca2008800229a801a6cfaade007402300080160389ca1007d392aa18035005c0020059c567298b26302800a00a80063139b725059c72725850e67040170009ca62c9800a00a80067259646004c0a6670400b0018002629800a728800e67083320049c9a0749c96ae3801e2b1a725004c002725800600280026299ca200383ca293818a0048a66244a49a830a8f22ba8b56a858c4d004c0026298006062800a7288a4e386800e67083322f3801a724921e47791e292a915600489022b4837e06f8a262e58075004c00262980060029ca200399c20cc8bce724921e4789fda1bb91f6409818a293801a00e801200896f29719a7e3138ede1d89139004c0020029ca262980062f3921e479915a2c88a4e006803a6cb808a3968d1a9ddab9200f9a7e0159c9d002c0320009c9662980067269b3e0028bba00499c20098071004cb9e0009c926298006725818a2f6801a2e1834e0d1979671c80f62cc92464579c9e230a36e1738502a0c91ea0e49f9e3f19fa21e09f99002c0027269c966299c9200280124e499c1004c90600180026c385b603e82c669f8756715400b0009c9272698a6) (ReplayFast.packedGroup 3 0x801e7288012000801e728800e5e58b2a002802a00182ba0059caa9cfa4aa477a6667254017000801e728805e005400f0009c960008016006803a0038ede727400f000801e7288b120018016002802a629800e670964617f401f00580022d3801e7268a6a5a0401f6cf800a00a8006075800272598a60629c9204e918a466915640999a2230826a727a36e47a82767c585c25e583be670401700098a60008022670800a00a80060079c9a07580167289c9628d818a13985c26c3901245b8276039824266886a22309a7e47a9c9e05a8269008c00a00a8006000801e)) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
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
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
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
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1848:=zu 35 0 [33,39,43] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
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
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3361:=zb 4 0 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  intro h16 h26 h64 h72 h78 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32660 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 5 4 (by decide)),(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨(R Z908 u26 26),(zp true [21,26] [32] 0 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R Z908 u26 26)⟩,⟨(R u126 Z1554 126),(zp true [11,47,62] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z162,(zb 26 2 (by decide)),(zp false [5,20,29] [] 0 0 (by decide)),Z162⟩,⟨Z1067,(zp true [28,59] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨Z1784,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1784,Z1784⟩,⟨bk113.2.1.1.2.2.1,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 48 4 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R Z348 u72 72)⟩,⟨Z1158,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),Z1158,Z1158⟩,⟨Z2028,(zp true [14,28,35] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u120 Z2817 120),(zp true [35,41,62] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z596,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z596⟩,⟨(R Z1301 u90 90),(R (R (zp true [7,37,59] [] 0 0 (by decide)) u72 72) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk107.1.2.1.2.2.1,(zp true [21,22,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u92 Z3093 92),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 11 1 (by decide)),(zp false [3,29,33] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z969,(zp true [22,26] [32] 0 1 (by decide)),Z969,Z969⟩,⟨Z1587,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨(R u49 Z2505 49),(zp true [22,41,62] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 33 2 (by decide)),(zp false [5,29,54] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1099,(zp true [35,59] [32] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1856,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1856,Z1856⟩,⟨(R u120 Z2661 120),(zp true [26,38,62] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z377 u16 16),(m.conC 3 (by decide)),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R Z377 u16 16)⟩,⟨Z1180,(R (zp true [7,21,22] [] 0 0 (by decide)) u72 72),Z1180,Z1180⟩,⟨Z2058,(zp true [14,38,59] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u120 Z2876 120),(zp false [3,5] [40] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [17,29,39] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1395 92),(zp true [11,14,21] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.2.1.2.2.1.1,(zp true [21,26,47] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 17 0 (by decide)),(zp false [5,6,23] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1002,(R (R (zp true [25,35] [16] 1 0 (by decide)) u26 26) u90 90),Z1002,Z1002⟩,⟨(R Z1619 u96 96),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z257,(zb 37 5 (by decide)),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z257⟩,⟨Z1115,(zp true [41,59] [32] 0 1 (by decide)),Z1115,Z1115⟩,⟨Z1883,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1883,Z1883⟩,⟨bk113.2.2.1.2.1,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z472,(zb 62 0 (by decide)),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z472⟩,⟨Z1197,(R (zp true [7,22,62] [] 0 0 (by decide)) u72 72),Z1197,Z1197⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2946,(zp false [5,17] [40] 1 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(zp false [18,29,51] [] 0 0 (by decide)),(R Z747 u16 16)⟩,⟨Z1467,(zp true [11,22,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.1.2.1.2.1,(zp true [21,35,47] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3220 64),(zp false [29,53] [46] 0 1 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 20 4 (by decide)),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.2⟩,⟨Z1028,(zp true [26,35] [32] 0 1 (by decide)),Z1028,Z1028⟩,⟨Z1731,(R (R (R (zp true [13,25,62] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(R (R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z304,(zb 42 3 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z304⟩,⟨Z1139,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u72 72) u78 78),Z1139,Z1139⟩,⟨Z1955,(R (R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1955,Z1955⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [7,25] [16] 1 0 (by decide)) u26 26) u72 72) u90 90),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk43.1.1.1.1.2.2⟩,⟨(R Z1224 u56 56),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u72 72) u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk43.2.1.1.1.1,(zp true [19,35,41] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(zp true [14,47] [32] 0 1 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1507,(zp true [11,28,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨Z2329,(zp true [21,59,62] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3320,(zp false [3,6,29] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 7 0 (by decide)),(zp false [3,18,29] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R Z931 u90 90),(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),(zp false [29,51,54] [] 0 0 (by decide)),(R Z931 u90 90)⟩,⟨Z1574,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1574,Z1574⟩,⟨Z2476,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z2476,Z2476⟩⟩,⟨⟨Z167,(zb 29 0 (by decide)),(zp false [5,23,29] [] 0 0 (by decide)),Z167⟩,⟨Z1072,(R (R (zp true [31,37] [16] 1 0 (by decide)) u96 96) u102 102),Z1072,Z1072⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z352,(zb 51 2 (by decide)),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z352⟩,⟨Z1162,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z1162,Z1162⟩,⟨Z2041,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z2041,Z2041⟩,⟨(R u120 Z2821 120),(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u92 Z603 92),(R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [17,20,29] [] 0 0 (by decide)),(R u92 Z603 92)⟩,⟨Z1360,(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),Z1360,Z1360⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3105,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 13 0 (by decide)),(zp false [3,29,54] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z984,(zp true [22,47] [16] 1 0 (by decide)),Z984,Z984⟩,⟨Z1591,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 34 4 (by decide)),(zp false [5,33,39] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1103,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z1103,Z1103⟩,⟨Z1864,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1864,Z1864⟩,⟨(R u120 Z2667 120),(zp true [26,47,59] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 57 2 (by decide)),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk1.2.2.2.2.2.1⟩,⟨Z1185,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),Z1185,Z1185⟩,⟨Z2067,(zp true [14,41,62] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u120 Z2885 120),(zp false [3,23] [46] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (zp true [13,25] [32] 0 1 (by decide)) u26 26) u78 78) u90 90),(zp false [17,29,57] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨Z1412,(zp true [11,19,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u126 Z3202 126),(zp false [20,29] [46] 0 1 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 17 4 (by decide)),(zp false [5,9,23] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1016,(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),Z1016,Z1016⟩,⟨(R Z1623 u96 96),(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk49.1.2.2.2.1,(R (R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z267,(zb 38 3 (by decide)),(zp false [6,18,29] [] 0 0 (by decide)),Z267⟩,⟨Z1125,(zp true [47,62] [16] 1 0 (by decide)),Z1125,Z1125⟩,⟨Z1887,(zp true [14,21,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.2.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z485 u26 26),(zb 63 2 (by decide)),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R Z485 u26 26)⟩,⟨Z1201,(R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u126 Z2973 126),(zp false [5,23] [40] 1 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z753,(zp true [14,21] [16] 1 0 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z753⟩,⟨Z1477,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1477,Z1477⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3260 u128 128),(zp false [3,5,20] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 22 3 (by decide)),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.1.2⟩,⟨(R u92 Z1032 92),(zp true [26,47] [16] 1 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1748,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1748,Z1748⟩,⟨Z2575,(R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2575,Z2575⟩⟩,⟨⟨Z309,(zb 44 2 (by decide)),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z309⟩,⟨Z1144,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u72 72) u78 78),Z1144,Z1144⟩,⟨Z1962,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1962,Z1962⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk107.1.1.1.1.2.1⟩,⟨(R u120 Z1231 120),(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,23] [40] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(zp true [14,59] [32] 0 1 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1516,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1516,Z1516⟩,⟨bk45.2.1.2.2.1,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3325,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 7 4 (by decide)),(zp false [3,20,29] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z936,(zp true [21,47] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1578,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1578,Z1578⟩,⟨(R Z2485 u128 128),(zp true [22,35,47] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z183,(zb 31 1 (by decide)),(zp false [5,23,51] [] 0 0 (by decide)),Z183⟩,⟨Z1090,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z1090,Z1090⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2649 u56 56),(zp true [26,35,38] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z359,(zb 53 0 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z359⟩,⟨Z1167,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u96 96),Z1167,Z1167⟩,⟨Z2047,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z2047,Z2047⟩,⟨Z2831,(zp true [38,41,59] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u92 Z610 92),(zp true [11,35] [32] 0 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),(R u92 Z610 92)⟩,⟨(R Z1385 u28 28),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 13 4 (by decide)),(zp false [3,33,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z989,(zp true [22,62] [16] 1 0 (by decide)),Z989,Z989⟩,⟨Z1611,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1611,Z1611⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 35 2 (by decide)),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.1⟩,⟨Z1107,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z1107,Z1107⟩,⟨Z1873,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1873,Z1873⟩,⟨(R u120 Z2673 120),(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z429,(m.conC 2 (by decide)),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z429⟩,⟨Z1189,(R (zp true [7,21,47] [] 0 0 (by decide)) u72 72),Z1189,Z1189⟩,⟨Z2080,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z2080,Z2080⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [3,33] [40] 1 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z688,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(zp false [18,20,23] [] 0 0 (by decide)),Z688⟩,⟨(R u92 Z1459 92),(zp true [11,21,35] [] 0 0 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨Z2294,(zp true [21,28,59] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨(R (R u126 Z3206 126) u128 128),(zp false [20,51] [40] 1 0 (by decide)),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 18 2 (by decide)),(zp false [5,9,54] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u92 Z1020 92),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u64 Z1640 64),(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.2.2.2.1,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z272,(zb 39 4 (by decide)),(zp false [6,29,30] [] 0 0 (by decide)),Z272⟩,⟨Z1129,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),Z1129,Z1129⟩,⟨bk45.1.1.2.2.1,(zp true [14,22,28] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp true [28,59,62] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,13] [16] 1 0 (by decide)) u72 72) u78 78),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R Z507 u78 78)⟩,⟨Z1207,(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1207,Z1207⟩,⟨Z2177,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z2177,Z2177⟩,⟨(R u126 Z2984 126),(zp false [5,30] [40] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z764,(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [20,29,30] [] 0 0 (by decide)),Z764⟩,⟨Z1493,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1493,Z1493⟩,⟨bk109.2.1.1.2.2.2,(zp true [21,38,47] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u64 Z3270 64),(zp false [3,5,30] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z139,(zb 23 2 (by decide)),(zp false [5,17,30] [] 0 0 (by decide)),Z139⟩,⟨Z1038,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z1038,Z1038⟩,⟨Z1756,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z322,(zb 47 1 (by decide)),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z322⟩,⟨Z1148,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78),Z1148,Z1148⟩,⟨Z1996,(zp true [14,26,28] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2804,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z2804,Z2804⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,37] [32] 0 1 (by decide)) u72 72) u102 102),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk107.1.1.1.2.2.1⟩,⟨Z1254,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u72 72) u96 96),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.2,(zp true [19,38,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,29] [40] 1 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(zp false [29,30,39] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1521,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1521,Z1521⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp true [22,26,28] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3333,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 2 (by decide)),(zp false [3,23,29] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z959,(zp true [21,62] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1582,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1582,Z1582⟩,⟨bk49.1.1.2.1.2.1,(zp true [22,38,47] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 31 5 (by decide)),(zp false [5,29,33] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨Z1095,(zp true [35,38] [32] 0 1 (by decide)),Z1095,Z1095⟩,⟨Z1848,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1848,Z1848⟩,⟨(R Z2653 u56 56),(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z366,(zb 53 5 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z366⟩,⟨Z1176,(R (zp true [7,19,41] [] 0 0 (by decide)) u72 72),Z1176,Z1176⟩,⟨Z2051,(zp true [14,35,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2869 120),(zp true [41,47,62] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,47] [32] 0 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk45.1.1.1.1.1⟩,⟨(R u92 Z1391 92),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [17,29] [40] 1 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 14 2 (by decide)),(zp false [3,39,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z995,(R (R (R (zp true [25,31] [16] 0 0 (by decide)) u26 26) u90 90) u96 96),Z995,Z995⟩,⟨Z1615,(R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1615,Z1615⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 37 1 (by decide)),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.1⟩,⟨Z1111,(zp true [38,59] [32] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1879,(zp true [14,21,26] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk49.2.1.2.2.2.2,(zp true [28,35,62] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z455,(zb 59 3 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z455⟩,⟨Z1193,(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),Z1193,Z1193⟩,⟨(R (R Z2097 u72 72) u102 102),(zp true [19,22,59] [] 0 0 (by decide)),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨bk49.2.2.2.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(zp false [18,23,39] [] 0 0 (by decide)),(R Z695 u16 16)⟩,⟨(R u92 (R Z1463 u90 90) 92),(zp true [11,21,59] [] 0 0 (by decide)),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨bk45.2.1.1.1.2.1,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨(R (R u126 Z3210 126) u128 128),(zp false [23,29] [40] 1 0 (by decide)),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 0 (by decide)),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨(R u92 Z1024 92),(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (R (zp true [13,25,38] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(zb 41 3 (by decide)),(zp false [6,29,53] [] 0 0 (by decide)),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1134,(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),Z1134,Z1134⟩,⟨bk109.1.2.1.1.1,(zp true [14,22,47] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z512,(R (zp true [7,19] [16] 1 0 (by decide)) u72 72),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),Z512⟩,⟨Z1215,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u72 72) u102 102),Z1215,Z1215⟩,⟨Z2203,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z2203,Z2203⟩,⟨Z2999,(zp false [5,33] [40] 1 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z774,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(zp false [20,29,53] [] 0 0 (by decide)),Z774⟩,⟨Z1500,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1500,Z1500⟩,⟨bk109.1.2.1.2.1,(zp true [21,41,59] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(zp false [3,5,53] [] 0 0 (by decide)),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z158,(zb 24 3 (by decide)),(zp false [5,17,57] [] 0 0 (by decide)),Z158⟩,⟨Z1056,(zp true [28,41] [16] 1 0 (by decide)),Z1056,Z1056⟩,⟨(R Z1779 u102 102),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z343,(m.conC 10 (by decide)),(zp false [9,29,33] [] 0 0 (by decide)),Z343⟩,⟨Z1153,(R (zp true [7,14,19] [] 0 0 (by decide)) u72 72),Z1153,Z1153⟩,⟨Z2020,(zp true [14,26,41] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2811 u56 56),(zp true [35,38,59] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,59] [32] 0 0 (by decide)) u72 72),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R Z587 u16 16)⟩,⟨(R Z1278 u26 26),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.1.2.1,(zp true [19,59,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3063 64),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [19,59] [16] 1 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1540 u26 26),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3357,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 6 0 (by decide)),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨Z921,(zp true [21,28] [16] 1 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z921⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(zp true [11,59,62] [] 0 0 (by decide)),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z164,(zb 28 0 (by decide)),(zp false [5,20,30] [] 0 0 (by decide)),Z164⟩,⟨Z1068,(zp true [28,62] [16] 1 0 (by decide)),Z1068,Z1068⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(zp true [26,28,38] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 48 5 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z349 u72 72)⟩,⟨Z1159,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u72 72) u96 96),Z1159,Z1159⟩,⟨Z2032,(zp true [14,28,41] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2818 120),(zp true [35,47,59] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u92 Z597 92),(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),(R u92 Z597 92)⟩,⟨(R Z1302 u90 90),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u72 72) u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk107.2.1.1.2.1.2,(zp true [21,22,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u92 Z3094 92),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 11 2 (by decide)),(zp false [3,29,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z980,(zp true [22,28] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1588,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1588,Z1588⟩,⟨bk113.1.1.1.2.1,(zp true [22,47,59] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 33 3 (by decide)),(zp false [5,29,57] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1100,(zp true [35,59] [32] 0 1 (by decide)),Z1100,Z1100⟩,⟨Z1858,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1858,Z1858⟩,⟨Z2663,(zp true [26,41,47] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R Z378 u16 16),(zb 54 5 (by decide)),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R Z378 u16 16)⟩,⟨Z1181,(R (R (R (zp true [7,21,25] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1181,Z1181⟩,⟨Z2060,(zp true [14,38,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u120 Z2878 120),(zp false [3,5] [40] 1 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(zp false [17,29,51] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1397,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z1397,Z1397⟩,⟨bk107.2.1.2.1.1,(zp true [21,26,59] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 1 (by decide)),(zp false [5,6,29] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1005,(R (R (zp true [25,38] [16] 1 0 (by decide)) u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z1620 u96 96),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk49.1.2.2.1.1,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z261,(zb 38 0 (by decide)),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z261⟩,⟨Z1122,(zp true [41,62] [32] 0 1 (by decide)),Z1122,Z1122⟩,⟨Z1884,(zp true [14,21,38] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.2,(zp true [28,38,41] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z477,(m.conC 6 (by decide)),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z477⟩,⟨Z1198,(R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1198,Z1198⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(zp false [18,29,53] [] 0 0 (by decide)),(R Z748 u16 16)⟩,⟨Z1468,(zp true [11,22,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.1.1.2.2.2,(zp true [21,35,59] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3237,(zp false [3,5,6] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 20 5 (by decide)),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.2⟩,⟨(R u92 Z1029 92),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1742,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(R (R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z305,(zb 42 5 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z305⟩,⟨Z1140,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78),Z1140,Z1140⟩,⟨Z1956,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1956,Z1956⟩,⟨(R u126 Z2769 126),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [7,25] [32] 0 0 (by decide)) u26 26) u72 72) u90 90),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk43.1.1.1.2.2.1⟩,⟨(R Z1225 u56 56),(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨bk43.1.2.2.2.1.1,(zp true [19,35,47] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,54] [40] 1 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(zp true [14,59] [16] 0 0 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),(R (R Z826 u78 78) u96 96)⟩,⟨Z1513,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1513,Z1513⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u90 90),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3322,(zp false [3,6,30] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 7 1 (by decide)),(zp false [3,18,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z932,(zp true [21,41] [16] 1 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z932⟩,⟨Z1575,(R (R (R (zp true [13,14,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1575,Z1575⟩,⟨Z2479,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z2479,Z2479⟩⟩,⟨⟨Z176,(zb 29 2 (by decide)),(zp false [5,23,30] [] 0 0 (by decide)),Z176⟩,⟨Z1077,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),Z1077,Z1077⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2626,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z2626,Z2626⟩⟩,⟨⟨Z354,(zb 51 3 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z354⟩,⟨Z1163,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z1163,Z1163⟩,⟨Z2043,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z2043,Z2043⟩,⟨(R u120 Z2822 120),(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [11,26] [32] 0 1 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),(R u92 Z605 92)⟩,⟨Z1371,(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.1,(R (R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 13 1 (by decide)),(zp false [3,30,39] [] 0 0 (by decide)),Z35⟩,⟨Z985,(zp true [22,47] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1592,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1592,Z1592⟩,⟨bk113.1.1.1.1.2.1,(R (R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 34 5 (by decide)),(zp false [5,51,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1104,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z1104,Z1104⟩,⟨Z1866,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1866,Z1866⟩,⟨Z2669,(zp true [26,47,62] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zb 57 3 (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk1.2.2.2.2.2.2⟩,⟨Z1186,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u72 72) u102 102),Z1186,Z1186⟩,⟨(R Z2072 u56 56),(zp true [14,47,59] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [3,29] [40] 1 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [17,30,53] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1447 92),(zp true [11,21,22] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.2.1.1.2.2.2,(zp true [21,28,38] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u126 Z3203 126),(zp false [20,30] [40] 1 0 (by decide)),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 17 5 (by decide)),(zp false [5,9,29] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u92 Z1017 92),(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1627,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1627,Z1627⟩,⟨bk49.1.2.2.1.2.2,(R (R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90) u96 96) u102 102),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z268,(zb 38 4 (by decide)),(zp false [6,20,29] [] 0 0 (by decide)),Z268⟩,⟨Z1126,(zp true [47,62] [32] 0 1 (by decide)),Z1126,Z1126⟩,⟨Z1888,(zp true [14,21,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.2,(zp true [28,41,59] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z489,(R (zp true [31] [16,32] 0 1 (by decide)) u96 96),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z489⟩,⟨Z1203,(R (R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u26 26) u72 72) u90 90) u102 102),Z1203,Z1203⟩,⟨Z2155,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z2155,Z2155⟩,⟨Z2975,(zp false [5,23] [46] 0 1 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z755,(zp true [14,21] [32] 0 1 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z755⟩,⟨Z1489,(R (R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1489,Z1489⟩,⟨bk109.1.2.2.2.1,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3261 u128 128),(zp false [3,5,23] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 22 4 (by decide)),(zp false [5,17,20] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u92 Z1033 92),(zp true [26,47] [32] 0 1 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1749,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1749,Z1749⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z310,(zb 44 5 (by decide)),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z310⟩,⟨Z1145,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u72 72) u78 78) u96 96),Z1145,Z1145⟩,⟨Z1965,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1965,Z1965⟩,⟨(R u126 Z2778 126),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,31] [16] 1 0 (by decide)) u72 72) u96 96),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk107.1.1.1.1.2.2⟩,⟨(R u120 Z1234 120),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u72 72) u96 96),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,62] [32] 0 1 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1517,(zp true [11,35,41] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3326,(zp false [3,9,29] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 7 5 (by decide)),(zp false [3,20,30] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z941,(zp true [21,59] [16] 1 0 (by decide)),Z941,Z941⟩,⟨Z1579,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1579,Z1579⟩,⟨(R Z2486 u128 128),(zp true [22,35,59] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z187,(zb 31 2 (by decide)),(zp false [5,23,53] [] 0 0 (by decide)),Z187⟩,⟨Z1091,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z1091,Z1091⟩,⟨Z1833,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1833,Z1833⟩,⟨(R Z2650 u56 56),(zp true [26,35,41] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z360,(zb 53 1 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z360⟩,⟨Z1168,(R (zp true [7,19,35] [] 0 0 (by decide)) u72 72),Z1168,Z1168⟩,⟨Z2048,(zp true [14,35,41] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2833,(zp true [38,47,62] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(zp false [17,23,29] [] 0 0 (by decide)),(R u92 Z611 92)⟩,⟨(R u92 Z1387 92),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [17,20] [40] 1 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 13 5 (by decide)),(zp false [3,39,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z990,(zp true [22,62] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1612,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1612,Z1612⟩,⟨bk113.1.2.1.1.1,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 35 3 (by decide)),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨Z1108,(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),Z1108,Z1108⟩,⟨Z1874,(zp true [14,19,47] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2674,(zp true [28,35,41] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 59 1 (by decide)),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk65.2.2.2.2.2.1⟩,⟨Z1190,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z1190,Z1190⟩,⟨(R u120 Z2081 120),(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [3,39] [40] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(zp false [18,20,29] [] 0 0 (by decide)),(R Z692 u16 16)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨bk45.1.2.2.2.1,(zp true [21,28,62] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R (R u126 Z3207 126) u128 128),(zp false [20,53] [40] 1 0 (by decide)),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 18 4 (by decide)),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨Z1021,(R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90),Z1021,Z1021⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u26 26) u78 78) u90 90) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk49.1.2.1.1.2.2,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zb 41 0 (by decide)),(zp false [6,29,33] [] 0 0 (by decide)),(R (R Z294 u72 72) u78 78)⟩,⟨Z1131,(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),Z1131,Z1131⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2731,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),Z2731,Z2731⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (zp true [7,13] [32] 0 1 (by decide)) u72 72) u78 78),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),(R (R Z508 u78 78) u90 90)⟩,⟨Z1209,(R (R (R (zp true [7,25,59] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1209,Z1209⟩,⟨Z2178,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z2178,Z2178⟩,⟨Z2986,(zp false [5,30] [40] 1 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z767,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [20,29,33] [] 0 0 (by decide)),Z767⟩,⟨Z1494,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1494,Z1494⟩,⟨bk109.1.2.1.2.2.2,(zp true [21,38,59] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3271 64),(zp false [3,5,33] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z141,(zb 24 0 (by decide)),(zp false [5,17,39] [] 0 0 (by decide)),Z141⟩,⟨Z1042,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z1042,Z1042⟩,⟨Z1771,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1771,Z1771⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z323,(zb 47 2 (by decide)),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z323⟩,⟨Z1149,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u72 72) u78 78),Z1149,Z1149⟩,⟨Z2006,(zp true [14,26,35] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2807,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z2807,Z2807⟩⟩,⟨⟨Z559,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z559⟩,⟨Z1270,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u72 72) u96 96),Z1270,Z1270⟩,⟨bk107.1.2.2.2.1.2,(zp true [19,41,47] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [19,37] [16] 1 0 (by decide)) u102 102),(zp false [29,30,51] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1522,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1522,Z1522⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp true [22,26,38] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3337,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 9 3 (by decide)),(zp false [3,23,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z960,(R (R (zp true [22,25] [32] 0 0 (by decide)) u26 26) u90 90),Z960,Z960⟩,⟨Z1584,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1584,Z1584⟩,⟨bk49.1.1.2.2.2.2,(zp true [22,38,59] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z192 u72 72),(m.conC 11 (by decide)),(zp false [5,29,39] [] 0 0 (by decide)),(R Z192 u72 72)⟩,⟨Z1096,(zp true [35,41] [32] 0 1 (by decide)),Z1096,Z1096⟩,⟨Z1849,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1849,Z1849⟩,⟨(R Z2654 u56 56),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z369,(zb 54 0 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z369⟩,⟨Z1177,(R (zp true [7,19,47] [] 0 0 (by decide)) u72 72),Z1177,Z1177⟩,⟨Z2053,(R (zp true [14,37,38] [] 0 0 (by decide)) u102 102),Z2053,Z2053⟩,⟨(R u120 Z2870 120),(zp true [41,59,62] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [11,59] [32] 0 1 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk45.1.1.1.2.1⟩,⟨(R u92 Z1392 92),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.2.2.1.1.1,(zp true [21,26,35] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,29] [46] 0 1 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 14 3 (by decide)),(zp false [3,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z996,(R (R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90) u96 96),Z996,Z996⟩,⟨Z1616,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1616,Z1616⟩,⟨bk113.1.1.1.1.1,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z247,(zb 37 2 (by decide)),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z247⟩,⟨Z1112,(zp true [38,62] [16] 1 0 (by decide)),Z1112,Z1112⟩,⟨Z1880,(zp true [14,21,28] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk49.2.2.1.2.2.1,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z459,(m.conC 0 (by decide)),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z459⟩,⟨Z1194,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u72 72) u96 96),Z1194,Z1194⟩,⟨Z2102,(zp true [19,22,62] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨bk49.2.2.2.1.1,(zp false [5,6] [40] 1 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(zp false [18,29,30] [] 0 0 (by decide)),(R Z697 u16 16)⟩,⟨(R (R u92 Z1464 92) u96 96),(zp true [11,21,62] [] 0 0 (by decide)),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk45.1.2.2.1.1,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3211,(zp false [23,29] [46] 0 1 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 20 1 (by decide)),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨Z1025,(zp true [26,28] [16] 1 0 (by decide)),Z1025,Z1025⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [13,25,41] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 41 5 (by decide)),(zp false [6,29,54] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102)⟩,⟨Z1135,(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),Z1135,Z1135⟩,⟨(R Z1939 u102 102),(zp true [14,22,59] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2757 u56 56),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [7,21] [32] 0 1 (by decide)) u72 72),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk43.1.1.1.2.1.1⟩,⟨Z1218,(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),Z1218,Z1218⟩,⟨Z2204,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z2204,Z2204⟩,⟨bk43.2.2.2.1.2.1,(zp false [5,39] [40] 1 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z775,(zp true [14,35] [32] 0 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z775⟩,⟨Z1501,(zp true [11,26,28] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk109.1.2.1.1.2,(zp true [21,41,62] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3317,(zp false [3,5,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,(zb 24 4 (by decide)),(zp false [5,18,23] [] 0 0 (by decide)),Z159⟩,⟨Z1063,(zp true [28,41] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨(R Z1780 u102 102),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.2.2.1,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z344,(zb 47 5 (by decide)),(zp false [9,29,39] [] 0 0 (by decide)),Z344⟩,⟨Z1154,(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),Z1154,Z1154⟩,⟨Z2021,(zp true [14,26,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2812 u56 56),(zp true [35,38,62] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1279 u26 26),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3076 u28 28),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z883,(R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [29,33,51] [] 0 0 (by decide)),Z883⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [11,41,47] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [22,28,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3361,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z3361,Z3361⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 6 1 (by decide)),(zp false [3,17,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z922,(zp true [21,28] [32] 0 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z922⟩,⟨Z1572,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨Z2435,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z2435,Z2435⟩⟩,⟨⟨Z165,(zb 28 1 (by decide)),(zp false [5,20,39] [] 0 0 (by decide)),Z165⟩,⟨Z1070,(zp true [28,62] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨bk43.1.1.2.2.2.1,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z350 u72 72),(zb 51 0 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R Z350 u72 72)⟩,⟨Z1160,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u72 72) u102 102),Z1160,Z1160⟩,⟨Z2035,(zp true [14,28,47] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R u120 Z2819 120),(zp true [35,47,62] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u92 Z599 92),(zp true [11,22] [32] 0 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),(R u92 Z599 92)⟩,⟨(R Z1304 u90 90),(R (zp true [7,38,47] [] 0 0 (by decide)) u72 72),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2241 107),(zp true [21,22,62] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u92 Z3098 92),(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 11 3 (by decide)),(zp false [3,29,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z982,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),Z982,Z982⟩,⟨Z1589,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.1,(zp true [22,47,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 33 4 (by decide)),(zp false [5,30,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1101,(zp true [35,62] [32] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z1859,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1859,Z1859⟩,⟨(R u120 Z2665 120),(zp true [26,41,59] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z379 u16 16),(m.conC 9 (by decide)),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R Z379 u16 16)⟩,⟨Z1182,(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),Z1182,Z1182⟩,⟨Z2062,(zp true [14,41,47] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u120 Z2879 120),(zp false [3,20] [40] 1 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(zp false [17,29,53] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨Z1403,(zp true [11,14,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.2.2.2.1,(zp true [21,26,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u126 Z3191 126),(zp false [20,24] [40] 1 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 17 2 (by decide)),(zp false [5,6,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1008,(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),Z1008,Z1008⟩,⟨(R Z1621 u96 96),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z262,(zb 38 1 (by decide)),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z262⟩,⟨Z1123,(zp true [47,59] [16] 1 0 (by decide)),Z1123,Z1123⟩,⟨Z1885,(zp true [14,21,41] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.1.2.1,(zp true [28,38,59] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z483 u26 26),(zb 62 3 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z483 u26 26)⟩,⟨Z1199,(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1199,Z1199⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2970 u26 26),(zp false [5,18] [40] 1 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(zp false [18,29,54] [] 0 0 (by decide)),(R Z749 u16 16)⟩,⟨Z1471,(zp true [11,22,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u45 Z2312 45),(zp true [21,35,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3255,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 22 0 (by decide)),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.1⟩,⟨(R u92 Z1030 92),(zp true [26,41] [16] 1 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1743,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1743,Z1743⟩,⟨bk113.1.2.2.2.2.2,(R (R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z307,(zb 44 0 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z307⟩,⟨Z1142,(R (R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u26 26) u72 72) u78 78) u90 90),Z1142,Z1142⟩,⟨Z1959,(R (R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1959,Z1959⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [7,25] [32] 0 1 (by decide)) u26 26) u72 72) u90 90),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk107.1.1.1.2.1.1⟩,⟨(R Z1226 u56 56),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u72 72) u102 102),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨bk43.1.2.2.1.2.1,(zp true [19,35,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(zp true [14,59] [16] 1 0 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1514,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1514,Z1514⟩,⟨bk45.2.2.1.1.1,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3323,(zp false [3,6,39] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 7 2 (by decide)),(zp false [3,18,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z933 u90 90),(zp true [21,41] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1576,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1576,Z1576⟩,⟨(R Z2482 u128 128),(R (zp true [22,35,37] [] 0 0 (by decide)) u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z177,(m.conC 5 (by decide)),(zp false [5,23,33] [] 0 0 (by decide)),Z177⟩,⟨Z1083,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z1083,Z1083⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2628,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z2628,Z2628⟩⟩,⟨⟨Z356,(zb 51 4 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z356⟩,⟨Z1164,(R (zp true [7,19,22] [] 0 0 (by decide)) u72 72),Z1164,Z1164⟩,⟨Z2044,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z2044,Z2044⟩,⟨(R u120 Z2823 120),(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u92 Z608 92),(zp true [11,28] [32] 0 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),(R u92 Z608 92)⟩,⟨(R Z1383 u28 28),(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 13 2 (by decide)),(zp false [3,30,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z986,(zp true [22,59] [16] 1 0 (by decide)),Z986,Z986⟩,⟨Z1609,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1609,Z1609⟩,⟨bk113.1.1.2.1.2.2,(R (R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 35 0 (by decide)),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨Z1105,(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),Z1105,Z1105⟩,⟨Z1869,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1869,Z1869⟩,⟨(R u120 Z2671 120),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 57 4 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk1.2.2.2.2.1.2⟩,⟨Z1187,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z1187,Z1187⟩,⟨(R Z2074 u56 56),(zp true [14,47,62] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [3,29] [46] 0 1 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [17,39,51] [] 0 0 (by decide)),(R Z665 u78 78)⟩,⟨(R u92 Z1448 92),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk107.2.1.1.2.2.1,(zp true [21,28,41] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u126 Z3204 126),(zp false [20,33] [40] 1 0 (by decide)),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 18 0 (by decide)),(zp false [5,9,30] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1018,(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),Z1018,Z1018⟩,⟨(R u64 Z1629 64),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.1.2.1,(R (R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z269,(zb 38 5 (by decide)),(zp false [6,23,29] [] 0 0 (by decide)),Z269⟩,⟨Z1127,(zp true [59,62] [16] 1 0 (by decide)),Z1127,Z1127⟩,⟨Z1889,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.1,(zp true [28,41,62] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z500,(zp true [59] [16,32] 0 1 (by decide)),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z500⟩,⟨Z1204,(R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1204,Z1204⟩,⟨Z2175,(zp true [19,28,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u126 Z2978 126),(zp false [5,29] [40] 1 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z756,(zp true [14,22] [16] 1 0 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z756⟩,⟨Z1490,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1490,Z1490⟩,⟨bk109.2.1.1.1.1,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3262 u128 128),(zp false [3,5,24] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 23 0 (by decide)),(zp false [5,17,23] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1034,(zp true [26,59] [32] 0 1 (by decide)),Z1034,Z1034⟩,⟨Z1754,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1754,Z1754⟩,⟨bk49.2.1.2.1.2.2,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z318,(m.conC 4 (by decide)),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z318⟩,⟨Z1146,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u72 72) u78 78),Z1146,Z1146⟩,⟨Z1967,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1967,Z1967⟩,⟨Z2787,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,31] [32] 0 1 (by decide)) u72 72) u96 96),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk107.1.1.2.1.1⟩,⟨(R u120 Z1240 120),(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u72 72) u96 96) u102 102),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2225 43),(zp true [19,38,47] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,22] [16] 1 0 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1518,(zp true [11,35,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.2.1.2.1.1,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u90 90),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3327,(zp false [3,9,39] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 8 0 (by decide)),(zp false [3,20,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z954,(zp true [21,59] [32] 0 1 (by decide)),Z954,Z954⟩,⟨Z1580,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z1580,Z1580⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z188 u72 72),(zb 31 3 (by decide)),(zp false [5,23,57] [] 0 0 (by decide)),(R Z188 u72 72)⟩,⟨Z1093,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1837,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1837,Z1837⟩,⟨(R Z2651 u56 56),(zp true [26,35,47] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z363,(zb 53 2 (by decide)),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z363⟩,⟨Z1173,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u102 102),Z1173,Z1173⟩,⟨Z2049,(zp true [14,35,47] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2839,(zp true [38,59,62] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z613,(zp true [11,41] [16] 1 0 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z613⟩,⟨(R u92 Z1388 92),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [17,20] [46] 0 1 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 14 0 (by decide)),(zp false [3,39,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z992,(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),Z992,Z992⟩,⟨Z1613,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1613,Z1613⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 35 5 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk65.2.2.2.1.1⟩,⟨Z1109,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z1109,Z1109⟩,⟨Z1875,(zp true [14,21,22] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2678,(zp true [28,35,47] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 59 2 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk65.2.2.2.2.2.2⟩,⟨Z1191,(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),Z1191,Z1191⟩,⟨(R u120 Z2083 120),(zp true [19,22,41] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [3,39] [40] 1 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [18,23,29] [] 0 0 (by decide)),(R Z693 u16 16)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(zp true [11,21,38] [] 0 0 (by decide)),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨bk45.2.1.1.1.1,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R (R u126 Z3208 126) u128 128),(zp false [20,54] [40] 1 0 (by decide)),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨Z87,(zb 18 5 (by decide)),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z87⟩,⟨Z1022,(R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90),Z1022,Z1022⟩,⟨Z1678,(R (R (R (zp true [13,25,35] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1678,Z1678⟩,⟨bk113.1.2.2.1.1,(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zb 41 1 (by decide)),(zp false [6,29,39] [] 0 0 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1132,(R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1132,Z1132⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [14,22,37] [] 0 0 (by decide)) u102 102),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z2734,Z2734⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [7,14] [16] 1 0 (by decide)) u72 72),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R (R Z510 u78 78) u90 90)⟩,⟨Z1212,(R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1212,Z1212⟩,⟨Z2201,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z2201,Z2201⟩,⟨(R u126 Z2989 126),(zp false [5,30] [46] 0 1 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z772,(zp true [14,28] [16] 1 0 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z772⟩,⟨Z1495,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1495,Z1495⟩,⟨bk109.1.2.2.1.1,(zp true [21,38,62] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3274 64),(zp false [3,5,39] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z146,(zb 24 1 (by decide)),(zp false [5,17,51] [] 0 0 (by decide)),Z146⟩,⟨Z1044,(zp true [28,35] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨Z1772,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1772,Z1772⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z340,(zb 47 3 (by decide)),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z340⟩,⟨Z1151,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78),Z1151,Z1151⟩,⟨Z2017,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z2017,Z2017⟩,⟨(R Z2809 u56 56),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z565,(R (zp true [7,59] [16] 0 0 (by decide)) u72 72),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z565⟩,⟨(R Z1275 u26 26),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u72 72) u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.2.1.1.1.1,(zp true [19,47,59] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3047,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [19,47] [16] 1 0 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1527,(zp true [11,38,41] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [22,26,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3339,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 9 4 (by decide)),(zp false [3,24,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z962,(R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u90 90),Z962,Z962⟩,⟨Z1585,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk49.1.1.2.2.2.1,(zp true [22,38,62] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨(R Z193 u72 72),(zb 33 0 (by decide)),(zp false [5,29,51] [] 0 0 (by decide)),(R Z193 u72 72)⟩,⟨Z1097,(zp true [35,47] [32] 0 1 (by decide)),Z1097,Z1097⟩,⟨Z1850,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1850,Z1850⟩,⟨(R u120 Z2659 120),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z372,(zb 54 1 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z372⟩,⟨Z1178,(R (zp true [7,19,59] [] 0 0 (by decide)) u72 72),Z1178,Z1178⟩,⟨Z2054,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z2054,Z2054⟩,⟨(R u120 Z2872 120),(zp true [47,59,62] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [11,62] [32] 0 1 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk45.1.1.1.1.2.2⟩,⟨(R u92 Z1393 92),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 14 4 (by decide)),(zp false [5,6,9] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z999,(R (R (R (zp true [25,31] [32] 0 0 (by decide)) u26 26) u90 90) u96 96),Z999,Z999⟩,⟨Z1617,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,(zb 37 3 (by decide)),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z255⟩,⟨Z1113,(zp true [41,47] [16] 1 0 (by decide)),Z1113,Z1113⟩,⟨Z1881,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1881,Z1881⟩,⟨bk49.2.2.1.2.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z463,(m.conC 1 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z463⟩,⟨Z1195,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u102 102),Z1195,Z1195⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,9] [40] 1 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z724,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [18,29,33] [] 0 0 (by decide)),Z724⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u90 90),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨bk45.1.2.1.2.2.2,(zp true [21,35,38] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u64 Z3213 64),(zp false [29,30] [40] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 20 2 (by decide)),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1026 92),(zp true [26,28] [32] 0 1 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(zb 42 0 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1137,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z1137,Z1137⟩,⟨Z1949,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1949,Z1949⟩,⟨(R Z2759 u62 62),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,22] [32] 0 1 (by decide)) u72 72),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk43.1.1.1.1.1⟩,⟨Z1222,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z1222,Z1222⟩,⟨Z2206,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z2206,Z2206⟩,⟨bk43.2.2.1.2.2.2,(zp false [5,51] [40] 1 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z776,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(zp false [20,30,53] [] 0 0 (by decide)),Z776⟩,⟨Z1503,(zp true [11,26,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.2.1.2.1.1,(zp true [21,47,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3318,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,(zb 24 5 (by decide)),(zp false [5,18,29] [] 0 0 (by decide)),Z160⟩,⟨Z1064,(zp true [28,47] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨Z1781,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1781,Z1781⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z346,(zb 48 0 (by decide)),(zp false [9,29,51] [] 0 0 (by decide)),Z346⟩,⟨Z1155,(R (zp true [7,14,22] [] 0 0 (by decide)) u72 72),Z1155,Z1155⟩,⟨Z2022,(zp true [14,26,59] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2815 120),(zp true [35,41,47] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨Z1292,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z1292,Z1292⟩,⟨bk107.1.2.2.1.1,(zp true [21,22,26] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u92 Z3082 92),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z906,(R (R (zp true [21,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,33,53] [] 0 0 (by decide)),Z906⟩,⟨(R (R Z1544 u26 26) u62 62),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [22,28,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3372,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 6 4 (by decide)),(zp false [3,17,54] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨(R Z930 u90 90),(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),(zp false [29,51,53] [] 0 0 (by decide)),(R Z930 u90 90)⟩,⟨Z1573,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1573,Z1573⟩,⟨(R Z2457 u16 16),(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z166,(zb 28 5 (by decide)),(zp false [5,20,53] [] 0 0 (by decide)),Z166⟩,⟨Z1071,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z1071,Z1071⟩,⟨Z1807,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1807,Z1807⟩,⟨bk113.2.1.1.2.2.2,(zp true [26,28,59] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z351 u72 72),(zb 51 1 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R Z351 u72 72)⟩,⟨Z1161,(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72),Z1161,Z1161⟩,⟨Z2038,(zp true [14,28,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2820 120),(zp true [35,59,62] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z602,(R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [17,20,23] [] 0 0 (by decide)),Z602⟩,⟨(R Z1305 u90 90),(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2242,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z2242,Z2242⟩,⟨(R Z3099 u128 128),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 11 5 (by decide)),(zp false [3,29,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z983,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z983,Z983⟩,⟨Z1590,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1590,Z1590⟩,⟨bk113.1.1.1.2.2.2,(zp true [22,59,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z218,(zb 33 5 (by decide)),(zp false [5,30,54] [] 0 0 (by decide)),Z218⟩,⟨Z1102,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z1102,Z1102⟩,⟨Z1862,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1862,Z1862⟩,⟨(R u120 Z2666 120),(zp true [26,41,62] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z406,(zb 57 0 (by decide)),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z406⟩,⟨Z1184,(R (zp true [7,21,28] [] 0 0 (by decide)) u72 72),Z1184,Z1184⟩,⟨Z2064,(zp true [14,41,59] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u120 Z2882 120),(zp false [3,23] [40] 1 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [13,25] [16] 1 0 (by decide)) u26 26) u78 78) u90 90),(zp false [17,29,54] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1404,(zp true [11,14,59] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.2.1.2.2.2.2,(zp true [21,28,35] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u126 Z3201 126),(zp false [20,29] [40] 1 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 17 3 (by decide)),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.1⟩,⟨(R Z1014 u28 28),(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1622 u96 96),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.1.2.1.2.1,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z263,(zb 38 2 (by decide)),(zp false [6,17,29] [] 0 0 (by decide)),Z263⟩,⟨Z1124,(zp true [47,59] [32] 0 1 (by decide)),Z1124,Z1124⟩,⟨Z1886,(zp true [14,21,47] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.1.1,(zp true [28,38,62] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z484 u26 26),(zb 62 4 (by decide)),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R Z484 u26 26)⟩,⟨Z1200,(R (R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u26 26) u72 72) u90 90) u96 96),Z1200,Z1200⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [5,20] [40] 1 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z750,(zp true [14,19] [32] 0 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z750⟩,⟨Z1475,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1475,Z1475⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3258 u128 128),(zp false [3,5,17] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 22 2 (by decide)),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.1⟩,⟨Z1031,(zp true [26,41] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1744,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1744,Z1744⟩,⟨bk113.1.2.1.2.1,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z308,(zb 44 1 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z308⟩,⟨Z1143,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u72 72) u78 78),Z1143,Z1143⟩,⟨Z1961,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1961,Z1961⟩,⟨(R u120 Z2773 120),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk107.1.1.1.1.1⟩,⟨(R Z1227 u56 56),(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk43.1.2.2.1.1,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(zp true [14,59] [32] 0 0 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),(R (R Z828 u72 72) u96 96)⟩,⟨Z1515,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1515,Z1515⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u90 90),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3324,(zp false [3,6,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 7 3 (by decide)),(zp false [3,20,23] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z934 u90 90),(zp true [21,47] [16] 1 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1577,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1577,Z1577⟩,⟨(R Z2484 u128 128),(zp true [22,35,38] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z182,(zb 31 0 (by decide)),(zp false [5,23,39] [] 0 0 (by decide)),Z182⟩,⟨Z1089,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z1089,Z1089⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2648,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z2648,Z2648⟩⟩,⟨⟨Z357,(zb 51 5 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z357⟩,⟨Z1166,(R (zp true [7,19,28] [] 0 0 (by decide)) u72 72),Z1166,Z1166⟩,⟨Z2046,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z2046,Z2046⟩,⟨Z2828,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),Z2828,Z2828⟩⟩,⟨⟨Z609,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(zp false [17,20,51] [] 0 0 (by decide)),Z609⟩,⟨(R Z1384 u28 28),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk43.2.1.2.1.1,(R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 13 3 (by decide)),(zp false [3,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z988,(zp true [22,59] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1610,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1610,Z1610⟩,⟨bk113.1.1.2.2.1,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 35 1 (by decide)),(zp false [6,9,29] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1106,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z1106,Z1106⟩,⟨Z1870,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1870,Z1870⟩,⟨(R u120 Z2672 120),(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 57 5 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk1.2.2.2.2.1.1⟩,⟨Z1188,(R (zp true [7,21,41] [] 0 0 (by decide)) u72 72),Z1188,Z1188⟩,⟨(R Z2075 u56 56),(zp true [14,59,62] [] 0 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2889 120),(zp false [3,30] [40] 1 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z677,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [17,51,53] [] 0 0 (by decide)),Z677⟩,⟨(R u92 Z1449 92),(zp true [11,21,28] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk107.2.2.1.1.1,(zp true [21,28,47] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [20,39] [40] 1 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 18 1 (by decide)),(zp false [5,9,33] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1019,(R (R (zp true [25,47] [32] 0 0 (by decide)) u26 26) u90 90),Z1019,Z1019⟩,⟨(R u64 Z1634 64),(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.2.2.2.2,(R (R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z270,(zb 39 2 (by decide)),(zp false [6,23,30] [] 0 0 (by decide)),Z270⟩,⟨Z1128,(zp true [59,62] [32] 0 1 (by decide)),Z1128,Z1128⟩,⟨Z1890,(zp true [14,22,26] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.2,(zp true [28,47,62] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R (R Z506 u78 78) u90 90)⟩,⟨Z1206,(R (R (R (zp true [7,25,41] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1206,Z1206⟩,⟨Z2176,(zp true [19,28,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u126 Z2983 126),(zp false [5,29] [46] 0 1 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z758,(zp true [14,22] [32] 0 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z758⟩,⟨Z1492,(R (R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1492,Z1492⟩,⟨bk109.1.2.2.1.2,(zp true [21,38,41] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3263,(zp false [3,5,29] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 23 1 (by decide)),(zp false [5,17,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u92 Z1035 92),(zp true [26,62] [32] 0 1 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1755,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1755,Z1755⟩,⟨bk49.2.1.2.1.1,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z320,(zb 47 0 (by decide)),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z320⟩,⟨Z1147,(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u72 72) u78 78) u102 102),Z1147,Z1147⟩,⟨Z1969,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1969,Z1969⟩,⟨Z2801,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z2801,Z2801⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk107.1.1.1.2.1.2⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u72 72) u96 96),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨bk107.1.2.2.2.2.1,(zp true [19,38,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(zp false [23,39,51] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1519,(zp true [11,35,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.2.2.1.1.1,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u90 90),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3328,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 0 (by decide)),(zp false [3,20,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z958,(zp true [21,62] [16] 1 0 (by decide)),Z958,Z958⟩,⟨Z1581,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1581,Z1581⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 31 4 (by decide)),(zp false [5,29,30] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨Z1094,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z1094,Z1094⟩,⟨Z1841,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1841,Z1841⟩,⟨Z2652,(zp true [26,35,62] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z365,(zb 53 4 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z365⟩,⟨Z1175,(R (zp true [7,19,38] [] 0 0 (by decide)) u72 72),Z1175,Z1175⟩,⟨Z2050,(zp true [14,35,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2867 120),(zp true [41,47,59] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z618,(zp true [11,41] [32] 0 1 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z618⟩,⟨(R u92 Z1390 92),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [17,23] [46] 0 1 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 14 1 (by decide)),(zp false [3,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z993,(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),Z993,Z993⟩,⟨Z1614,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1614,Z1614⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 37 0 (by decide)),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk65.2.1.2.2.2.2⟩,⟨Z1110,(zp true [38,59] [16] 1 0 (by decide)),Z1110,Z1110⟩,⟨Z1877,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1877,Z1877⟩,⟨bk49.2.2.1.1.2.2,(zp true [28,35,59] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 8 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk65.2.2.2.2.1.2⟩,⟨Z1192,(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1192,Z1192⟩,⟨(R u120 Z2092 120),(zp true [19,22,47] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2893,(zp false [3,39] [46] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),(zp false [18,23,30] [] 0 0 (by decide)),(R Z694 u16 16)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(zp true [11,21,47] [] 0 0 (by decide)),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u126 Z3209 126),(zp false [20,57] [40] 1 0 (by decide)),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨Z88,(zb 19 3 (by decide)),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z88⟩,⟨(R u92 Z1023 92),(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u26 26) u78 78) u90 90) u102 102),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.1,(R (R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(zb 41 2 (by decide)),(zp false [6,29,51] [] 0 0 (by decide)),(R (R Z296 u72 72) u102 102)⟩,⟨Z1133,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u102 102),Z1133,Z1133⟩,⟨bk109.1.1.2.2.2.1,(zp true [14,22,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R (R Z511 u78 78) u90 90)⟩,⟨Z1213,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z1213,Z1213⟩,⟨Z2202,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z2202,Z2202⟩,⟨(R Z2996 u90 90),(zp false [5,33] [40] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z773,(zp true [14,28] [32] 0 1 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z773⟩,⟨Z1497,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1497,Z1497⟩,⟨bk109.1.2.1.2.2.1,(zp true [21,41,47] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 Z3283 64),(zp false [3,5,51] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z152,(zb 24 2 (by decide)),(zp false [5,17,53] [] 0 0 (by decide)),Z152⟩,⟨Z1045,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z1045,Z1045⟩,⟨(R Z1778 u102 102),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk49.2.1.1.1.1,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z341,(zb 47 4 (by decide)),(zp false [9,23,29] [] 0 0 (by decide)),Z341⟩,⟨Z1152,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78),Z1152,Z1152⟩,⟨Z2018,(zp true [14,26,38] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2810 u56 56),(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [7,59] [16] 1 0 (by decide)) u72 72),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1276 u26 26),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u72 72) u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.1.2.2.2.1.1,(zp true [19,47,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3052,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [19,47] [32] 0 1 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1533,(zp true [11,38,59] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [22,26,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3351,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 0 (by decide)),(zp false [3,29,30] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z967,(zp true [22,26] [16] 1 0 (by decide)),Z967,Z967⟩,⟨Z1586,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1586,Z1586⟩,⟨bk49.1.2.1.1.2.1,(zp true [22,41,59] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z194,(zb 33 1 (by decide)),(zp false [5,29,53] [] 0 0 (by decide)),Z194⟩,⟨Z1098,(zp true [35,59] [16] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1853,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2660 120),(zp true [26,38,41] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z375 u16 16),(zb 54 2 (by decide)),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z375 u16 16)⟩,⟨Z1179,(R (zp true [7,19,62] [] 0 0 (by decide)) u72 72),Z1179,Z1179⟩,⟨Z2056,(zp true [14,38,41] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u120 Z2873 120),(zp false [20] [40,46] 1 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(zp false [17,29,33] [] 0 0 (by decide)),bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1394 92),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.2.1.2.1.2.1,(zp true [21,26,38] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 14 5 (by decide)),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨Z1001,(R (R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90) u96 96),Z1001,Z1001⟩,⟨Z1618,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1618,Z1618⟩,⟨Z2522,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),Z2522,Z2522⟩⟩,⟨⟨Z256,(zb 37 4 (by decide)),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z256⟩,⟨Z1114,(zp true [41,47] [32] 0 1 (by decide)),Z1114,Z1114⟩,⟨Z1882,(zp true [14,21,35] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk49.2.1.2.2.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z466,(m.conC 7 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z466⟩,⟨Z1196,(R (zp true [7,22,59] [] 0 0 (by decide)) u72 72),Z1196,Z1196⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2942,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [18,29,39] [] 0 0 (by decide)),(R Z746 u16 16)⟩,⟨Z1466,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1466,Z1466⟩,⟨bk45.1.2.1.2.2.1,(zp true [21,35,41] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u64 Z3218 64),(zp false [29,53] [40] 1 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 20 3 (by decide)),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk1.2.1.1.1.2.2⟩,⟨Z1027,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z1027,Z1027⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 42 2 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z300⟩,⟨Z1138,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78),Z1138,Z1138⟩,⟨Z1950,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1950,Z1950⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (R (zp true [7,25] [16] 0 0 (by decide)) u26 26) u72 72) u90 90),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk43.1.1.1.1.2.1⟩,⟨(R Z1223 u56 56),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.2,(zp false [5,53] [40] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z810,(zp true [14,41] [32] 0 1 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z810⟩,⟨Z1506,(zp true [11,28,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R u109 Z2328 109),(zp true [21,47,62] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(zp false [3,6,20] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,(zb 26 0 (by decide)),(zp false [5,20,23] [] 0 0 (by decide)),Z161⟩,⟨Z1065,(zp true [28,59] [16] 1 0 (by decide)),Z1065,Z1065⟩,⟨(R Z1782 u102 102),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.2.1.1,(zp true [26,28,35] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 48 2 (by decide)),(zp false [9,33,39] [] 0 0 (by decide)),(R Z347 u72 72)⟩,⟨Z1157,(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u26 26) u72 72) u90 90),Z1157,Z1157⟩,⟨Z2026,(zp true [14,26,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u120 Z2816 120),(zp true [35,41,59] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨Z1293,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u72 72) u102 102),Z1293,Z1293⟩,⟨bk107.1.2.1.2.2.2,(zp true [21,22,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u92 Z3087 92),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [21,26] [16] 1 0 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R Z907 u26 26)⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [11,41,62] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3375,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
