import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846250171) (lf 846766894060372004) (lf 57349)) (node (lf 88521357582479) (lf 16643981379) (lf 88521357582479) (lf 88521357582479)) (node (lf 11511308769138041061416) (lf 9150539922645040398388) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 16711885001) (lf 1071972722408276028) (lf 16711885001) (lf 16711885001))) (node (node (lf 40133852274697) (lf 3178789) (lf 8707908135768241799218) (lf 40133852274697)) (node (lf 8486322021408760414342) (lf 6641584554839210524696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356260913) (lf 136353669906516) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 1044909887320358920) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204103) (lf 3539287) (lf 17043571204103) (lf 17043571204103)) (node (lf 59926403915789) (lf 819754091852234780) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 1062965520066510862) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 7231925394598193938444) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108257235077) (lf 109964249595932) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 7822230227550390878248) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712273) (lf 950362886608748582) (lf 1712273) (lf 1712273)) (node (lf 16846332147) (lf 7674692292762348781588) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1204359) (lf 3162371) (lf 1044926379994775590) (lf 1204359)) (node (lf 864779649745617040) (lf 6641539514444890226704) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 138001394393267) (lf 9371846809433940754486) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827019) (lf 1099005866588143720) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325701) (lf 3309867) (lf 92919001325701) (lf 92919001325701)) (node (lf 7046766629) (lf 9371720692151699734552) (lf 7046766629) (lf 7046766629)) (node (lf 1630403) (lf 950352988990685192) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 8560226073697495678984) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3342691) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062952877763625100) (lf 1116998268757737500) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027366541) (lf 1062965520469164052) (lf 14027366541) (lf 14027366541)) (node (lf 16846250155) (lf 6936714440123032567822) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 878307491728326696) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 7600923341861002149928) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 950367284923760682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 91270202916902) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 7231925411090868355114) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 9150404794865009737744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064438813) (lf 9371873833230728282170) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810645) (lf 6936615357632695353352) (lf 1810645) (lf 1810645))) (node (node (lf 5033271307) (lf 3359035) (lf 5033271307) (lf 5033271307)) (node (lf 10994520700901422022666) (lf 7822284261949826400280) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302198343) (lf 1062972116733624328) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 9002677717688710758412) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059469) (lf 3342703) (lf 114908697059469) (lf 114908697059469)) (node (lf 1369129474381414416) (lf 9371702681051725103134) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 61028331806735) (lf 14966587454) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 801728704534691860) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954929289) (lf 12215148598) (lf 88520954929289) (lf 88520954929289)) (node (lf 7986405427) (lf 136350717116456) (lf 7986405427) (lf 7986405427)) (node (lf 1777875) (lf 114354779979824) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 134151156957232) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 936852081955274800) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 116557896908816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105565801316524) (lf 9371954901322555981888) (lf 105565801316524) (lf 105565801316524)) (node (lf 1013431976446263456) (lf 738665108900970504) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 24740957921293) (lf 3293509) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 819747494782369820) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 122604942245900) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 6936723446222775697420) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 7822284265248361283614) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 122606552858660) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 8560054943508725055508) (lf 17114718443) (lf 17114718443))) (node (node (lf 12550660251) (lf 1117002669690388552) (lf 12550660251) (lf 12550660251)) (node (lf 4362526745) (lf 116559775957036) (lf 4362526745) (lf 4362526745)) (node (lf 5973385289) (lf 1062965522482430002) (lf 5973385289) (lf 5973385289)) (node (lf 991337) (lf 8707628904894762926116) (lf 991337) (lf 991337))))) (node (node (node (node (lf 90119) (lf 8523735103) (lf 8707709969688055742500) (lf 90119)) (node (lf 999887088878010510) (lf 17046683715) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 129756532932670) (lf 761931) (lf 761931))) (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 8707746011679214305340) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 7379454317788934766616) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592305) (lf 9372063005305799114848) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 7674647250169005228040) (lf 1925283) (lf 1925283))) (node (node (lf 9961376916589078724614) (lf 3318163) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739125925) (lf 837769590141796380) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175328513094792527882) (lf 950350790772703252) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835670185) (lf 7231970430594467725324) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954846693886673028) (lf 1597468) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094074901) (lf 6863008542915004121128) (lf 4094074901) (lf 4094074901)) (node (lf 1728595) (lf 950367284655325222) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 8707745989688981749780) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335435) (lf 3227907) (lf 7674692302657953431590) (lf 1335435)) (node (lf 8265006124671624741008) (lf 7084306408210998558736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 138001260109995) (lf 123157516910646) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 1099009165123027054) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 3244337) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 7822230218754297856024) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953940559313576148996) (lf 1004400582565707784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 720654015100207116) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898505) (lf 3260777) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040386703) (lf 13825064988) (lf 16040386703) (lf 16040386703)) (node (lf 15906611397) (lf 1099000914557960212) (lf 15906611397) (lf 15906611397)) (node (lf 200118431989860) (lf 846754799298150414) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 10671546515) (lf 13087604776) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 9371810772940340330536) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406084) (lf 1062965521945559082) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 846770199171924010) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 7231970447087142141994) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 9150422809263519252496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33538661785629) (lf 139650460008506) (lf 33538661785629) (lf 33538661785629)) (node (lf 778271) (lf 6272559592575707807752) (lf 778271) (lf 778271))) (node (node (lf 9597722763) (lf 3195197) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 7822320290746845429784) (lf 12550774955) (lf 12550774955)) (node (lf 6912794631) (lf 1004384090159480844) (lf 6912794631) (lf 6912794631)) (node (lf 16040927463) (lf 846764700271607820) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817677) (lf 3228021) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439284441139) (lf 94568603549726) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 134155385176180) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648378493627318350) (lf 6567779561946705330196) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 119307817394313) (lf 927843788759089210) (lf 119307817394313) (lf 119307817394313)) (node (lf 65425170161703) (lf 98967589650476) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777815) (lf 129756532932656) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 1099005863165591656) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 1098981670956531760) (lf 10134560903)) (node (lf 10847144912192706764834) (lf 9372062961325334003728) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 35738356211743) (lf 113263120072776) (lf 35738356211743) (lf 35738356211743)) (node (lf 827427) (lf 8707601867903835865096) (lf 827427) (lf 827427))) (node (node (lf 9887652997285959254020) (lf 3457353) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 954855485616750620) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877768) (lf 1062972117002059788) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757367775272) (lf 765688906628022284) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 15944596496389) (lf 878288798419763216) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929061901273753084066) (lf 109961766567966) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448521) (lf 1044951123033391140) (lf 14027448521) (lf 14027448521)) (node (lf 16040960209) (lf 846758097833033748) (lf 16040960209) (lf 16040960209))) (node (node (lf 33537050976269) (lf 954876381639639118) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120623129) (lf 7084369478396991160372) (lf 8120623129) (lf 8120623129)) (node (lf 8120967257) (lf 1099000916571226162) (lf 8120967257) (lf 8120967257)) (node (lf 136905708437736) (lf 90164114620452) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 548883) (lf 140204511772894) (lf 8707745998485074772004) (lf 548883)) (node (lf 123705863954585) (lf 7822104113566684741648) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064422427) (lf 102266795671606) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007691) (lf 950373883738456132) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432583) (lf 3227943) (lf 8781713131959281877052) (lf 84122371432583)) (node (lf 57727649128487) (lf 92369177608216) (lf 57727649128487) (lf 57727649128487)) (node (lf 532529) (lf 1004379691844468744) (lf 532529) (lf 532529)) (node (lf 8929278100447367282850) (lf 846751500897583112) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671497359) (lf 3473761) (lf 10671497359) (lf 10671497359)) (node (lf 103915460010125) (lf 1144014369366392860) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772278987) (lf 950362885400789012) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 8781496932788888633356) (lf 7315742763) (lf 7315742763))) (node (node (lf 954862087250813060) (lf 878301993499017246) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7852171285) (lf 8264961092519480180776) (lf 7852171285) (lf 7852171285)) (node (lf 1990867) (lf 1098994318696153126) (lf 1990867) (lf 1990867)) (node (lf 66528306045013) (lf 765702107344224292) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 9002857875967457067046) (lf 7158066364012550996100)) (node (lf 352291) (lf 9371702673355143708688) (lf 352291) (lf 352291)) (node (lf 1126003273486385306) (lf 7822284280641524072506) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 2056347) (lf 6051162634893771505672) (lf 2056347) (lf 2056347))) (node (node (lf 7379454313395251101828) (lf 3162419) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 7822239225953552613400) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369576645) (lf 122604673810440) (lf 15369576645) (lf 15369576645)) (node (lf 16443613413) (lf 6051198665889813790732) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398541) (lf 3195245) (lf 44533509398541) (lf 44533509398541)) (node (lf 15973302414) (lf 17046683676) (lf 15973302414) (lf 15973302414)) (node (lf 1062970472298791108) (lf 116009886548010) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1639370194860933164) (lf 7231970431693979353102) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12282159239) (lf 12080021539) (lf 12282159239) (lf 12282159239)) (node (lf 1098981675319574692) (lf 9371846801737359360040) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002017000365523092) (lf 116010422517808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 1098971778305130538) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 1062942977796063274) (lf 10000375941)) (node (lf 99517145063557) (lf 8265006115321614434320) (lf 99517145063557) (lf 99517145063557)) (node (lf 11658630518499183001628) (lf 109964048269376) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1826975) (lf 8707529810309797806088) (lf 1826975) (lf 1826975))) (node (node (lf 10403045515) (lf 3211583) (lf 10403045515) (lf 10403045515)) (node (lf 129205167038635) (lf 9150539907251877609496) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 950352989259120652) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 738667307924226060) (lf 16040911047) (lf 16040911047))) (node (node (lf 936836693155233932) (lf 3252619) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 92487031301390908245950482) (lf 7084369466302363254814) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 1004396186398179364) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 8707601874500905631764) (lf 16040943823) (lf 16040943823))) (node (node (lf 972865490711134344) (lf 1008913531800387648) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135252212596886) (lf 9371765739143089799212) (lf 135252212596886) (lf 135252212596886)) (node (lf 1827015) (lf 134154579509296) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 7674593222366639472676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 1062977062656868400) (lf 11208351879)) (node (lf 11342766215) (lf 810731499300290584) (lf 11342766215) (lf 11342766215)) (node (lf 69823216705591) (lf 139651399532616) (lf 69823216705591) (lf 69823216705591)) (node (lf 876611) (lf 8560036922513145774088) (lf 876611) (lf 876611))) (node (node (lf 11610988683) (lf 3457359) (lf 11610988683) (lf 11610988683)) (node (lf 33538393350181) (lf 1144006672784883740) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 950349690858405902) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 801717702841729036) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190509573) (lf 1008913528579162128) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 1071972720797663268) (lf 14027448521) (lf 14027448521)) (node (lf 15973843176) (lf 1098959680723877908) (lf 15973843176) (lf 15973843176))) (node (node (lf 10478164998020038606860) (lf 14228676692) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3557105689) (lf 102266661453876) (lf 3557105689) (lf 3557105689)) (node (lf 8120901657) (lf 950373883201585212) (lf 8120901657) (lf 8120901657)) (node (lf 136905574121688) (lf 1062939679261065252) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 1204357) (lf 8523817025) (lf 765703199339659302) (lf 1204357)) (node (lf 106113677861009) (lf 1008885487810871312) (lf 106113677861009) (lf 106113677861009)) (node (lf 94905178124558541550600218) (lf 9150449851752004452406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 1098994321514725456) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370119) (lf 3162411) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288670245) (lf 7822194189957278826520) (lf 3288670245) (lf 3288670245)) (node (lf 1581216) (lf 122606285029384) (lf 1581216) (lf 1581216)) (node (lf 7047258181) (lf 8707709954294892953608) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3162467) (lf 10671480967) (lf 10671480967)) (node (lf 846771849111306380) (lf 1144016568389681180) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906463941) (lf 1004410478975811604) (lf 15906463941) (lf 15906463941)) (node (lf 15906726059) (lf 6936642382528994508814) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691192343) (lf 1008913529518686238) (lf 3691192343) (lf 3691192343)) (node (lf 64324987297813) (lf 8264979106917989695528) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 950362886877184042) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724904574675183108148) (lf 90170691403812) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 882798990016774186) (lf 2483101701)) (node (lf 1400995) (lf 8264952072126085890064) (lf 1400995) (lf 1400995)) (node (lf 35738222026805) (lf 9150485882748046737466) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321693) (lf 6936606350433440595976) (lf 6510321693) (lf 6510321693))) (node (node (lf 1138699) (lf 3178809) (lf 1138699) (lf 1138699)) (node (lf 1044928033423917192) (lf 7084387477402337886232) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295801989) (lf 936823495659749384) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 6936642381429482881036) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605750792) (lf 3342701) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416572945) (lf 7600815249972386922526) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062970471896088716) (lf 116010423418930) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726061) (lf 8781496933888400261134) (lf 15906726061) (lf 15906726061))) (node (node (lf 1677893641) (lf 900827140072210486) (lf 1677893641) (lf 1677893641)) (node (lf 1098981675319459988) (lf 116559507521576) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 778311) (lf 5570543664) (lf 778311) (lf 778311)) (node (lf 8523817079) (lf 107762877497392) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 1062947375842476080) (lf 13221666949)) (node (lf 125906229436549) (lf 7822320286348798918672) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557138605) (lf 116561118134336) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709622460577) (lf 846764700003172360) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 139648178307096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453701) (lf 1004400582834143244) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 8560027917512914272268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 133602945179827) (lf 7084387480700872769566) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 1004400584444756004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958119) (lf 765693303735009300) (lf 1958119) (lf 1958119))) (node (node (lf 3959660571) (lf 12885450816) (lf 3959660571) (lf 3959660571)) (node (lf 3691421737) (lf 109962706092076) (lf 3691421737) (lf 3691421737)) (node (lf 1630359) (lf 122607492382770) (lf 1630359) (lf 1630359)) (node (lf 8121147497) (lf 6567806592340562624548) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 7674728338052042227762) (lf 7305658333200028598407)) (node (lf 12282290311) (lf 10200776728) (lf 12282290311) (lf 12282290311)) (node (lf 11732696719620923932726) (lf 136353267253326) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1925349) (lf 7674611221371986198536) (lf 1925349) (lf 1925349))) (node (node (lf 11610988677) (lf 3539285) (lf 11610988677) (lf 11610988677)) (node (lf 59927477755949) (lf 954857684640038940) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769540) (lf 122605076348942) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016101) (lf 936825693676109836) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (node (lf 7852171315) (lf 9150359772062875484200) (lf 7852171315) (lf 7852171315)) (node (lf 1712329) (lf 950352991003951142) (lf 1712329) (lf 1712329)) (node (lf 15839592656) (lf 8707664924895688933396) (lf 15839592656) (lf 15839592656))) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8120705065) (lf 109963242962996) (lf 8120705065) (lf 8120705065)) (node (lf 14564368537) (lf 1062952873400885308) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 801730897786585124) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 90117) (lf 1144052310303654074) (lf 7231970443788607258660) (lf 90117)) (node (lf 8191075032088930599054) (lf 16644595832) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11511308769138041061400) (lf 116560312827956) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 14564270233) (lf 1098994320172548156) (lf 14564270233) (lf 14564270233))) (node (node (lf 40134926016521) (lf 3195173) (lf 8781713126461723738162) (lf 40134926016521)) (node (lf 1384489) (lf 6715371531134182948888) (lf 1384489) (lf 1384489)) (node (lf 4362592317) (lf 9372062998708729348180) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 1062924286098276360) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 3359067) (lf 43432789811215) (lf 43432789811215)) (node (lf 59927477723149) (lf 837768490630152220) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443753096) (lf 122606285127700) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016073) (lf 8560090967907697573900) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136316053) (lf 116559171977244) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412517) (lf 8264952085320225423400) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206729) (lf 1004406082137194534) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 8560136008302017871892) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335431) (lf 3187075) (lf 6936777503711955402790) (lf 1335431)) (node (lf 1008894837821472912) (lf 9150296708473952649232) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916399583387) (lf 113261912113206) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056415) (lf 1071986467847127148) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370117) (lf 3326251) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 6715425574329711493144) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 116007603929096) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8707800026287440527368) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854093) (lf 3178857) (lf 26939175854093) (lf 26939175854093)) (node (lf 11476983951) (lf 12885426204) (lf 11476983951) (lf 11476983951)) (node (lf 15906611409) (lf 1062972117538930708) (lf 15906611409) (lf 15906611409)) (node (lf 15772246187) (lf 6936723447322287325198) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 900827139132686376) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573477) (lf 8265006128515753967656) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 1004410480452206634) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641205973) (lf 846768000148668454) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 8560090984400371990570) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 100065222246416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738221977645) (lf 116560715481146) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 7674485120582419595272) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3391803) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380184383522) (lf 9150449835259330035736) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 4899528711) (lf 1071972718918615048) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 738678309214519308) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417992841) (lf 3482023) (lf 88520417992841) (lf 88520417992841)) (node (lf 1369129474381381648) (lf 6715389548831227346974) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 61028197556295) (lf 122608701145156) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 846764700808478740) (lf 1957999) (lf 1957999))) (node (node (lf 88520954912905) (lf 13087719478) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228309031) (lf 139649252048936) (lf 4228309031) (lf 4228309031)) (node (lf 1827033) (lf 122609505796144) (lf 1827033) (lf 1827033)) (node (lf 17114800375) (lf 846774597218435122) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 1044938474622779440) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 123154966773776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244535) (lf 136352327729216) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 6936714436824497684488) (lf 843877) (lf 843877))) (node (node (lf 80999653353768227677749252) (lf 3342661) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 837761893560287260) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 1004410478438940684) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004648) (lf 765688905688498188) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 133602945163411) (lf 105563719991326) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523123217) (lf 950367284521107492) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 8707628896098669903892) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627475) (lf 13423108168) (lf 12550627475) (lf 12550627475)) (node (lf 8120705079) (lf 123156845821996) (lf 8120705079) (lf 8120705079)) (node (lf 8120901717) (lf 1062972119552196658) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 9002776810074652622884) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 155655) (lf 115457101795695841518534718) (lf 8781496945983028166692) (lf 155655)) (node (lf 999886538786652302) (lf 17047249022) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638710399027) (lf 139650057355316) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 129757338239038) (lf 761883) (lf 761883))) (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 8781532987974186729532) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 7822176175558769311768) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362575921) (lf 139653010145376) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 8560090965708674318344) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 3375457) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460059277) (lf 864791188308672540) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695947) (lf 950352989795991572) (lf 1695947) (lf 1695947)) (node (lf 9150634525732254580904) (lf 7674692288364302270476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954862087250813074) (lf 139651063988252) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7852236853) (lf 7084369471799921393704) (lf 7852236853) (lf 7852236853)) (node (lf 696403) (lf 1044951123167608870) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 9002947938064399990804) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 3252619) (lf 8560136018197622521894) (lf 1597579)) (node (lf 1008911880453030032) (lf 7822176171160722800656) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 846779546229620890) (lf 9371954895824997842998) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1728667) (lf 5239505895649074839560) (lf 1728667) (lf 1728667))) (node (node (lf 110512261243017) (lf 3260721) (lf 110512261243017) (lf 110512261243017)) (node (lf 7046766601) (lf 9150395792063801491480) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115941660810297348) (lf 950362884595482632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 639588116121894924) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398543) (lf 3309929) (lf 44533509398543) (lf 44533509398543)) (node (lf 11409866894) (lf 14227767324) (lf 11409866894) (lf 11409866894)) (node (lf 14832672909) (lf 116009483894820) (lf 14832672909) (lf 14832672909)) (node (lf 1639370194860933164) (lf 936826793187737614) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12282159251) (lf 1144021519011135528) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460757) (lf 7822320299542938452008) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 1062972119015325738) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1117027414004498644) (lf 882798996190953514) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 8560136020396645777450) (lf 10000343173)) (node (lf 99517413531813) (lf 102264245534736) (lf 99517413531813) (lf 99517413531813)) (node (lf 95507501207548606221221916) (lf 7600959383852160712768) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843423) (lf 666607514862911496) (lf 1843423) (lf 1843423))) (node (node (lf 10403029131) (lf 3244349) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 8265042148516679974936) (lf 11611234443) (lf 11611234443)) (node (lf 13893181639) (lf 122606285062156) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1062937482385784844) (lf 16577798375) (lf 16577798375))) (node (node (lf 114909770817673) (lf 3277173) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439150206995) (lf 6862999530218191224862) (lf 32439150206995) (lf 32439150206995)) (node (lf 100949364644900102929465358) (lf 950350791846445092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648386740300103758) (lf 6936714443421567451156) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 720660063086346376) (lf 12483584058) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100617327796375) (lf 6863008545114027376684) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728711) (lf 129757338239024) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 6272640672762163413028) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 129749620342832) (lf 11208302727)) (node (lf 10847144904496058220550) (lf 139647641436176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 69823350956087) (lf 116561655005256) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 747672308155727880) (lf 876647) (lf 876647))) (node (node (lf 9887652997286160605188) (lf 3342667) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538124898317) (lf 1008898681950502940) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485861384) (lf 1099000914021089292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757233557544) (lf 7231889365801174908940) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 29139004497941) (lf 878301992559493136) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 9150512888952648220702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206735) (lf 1044957720103157796) (lf 15101206735) (lf 15101206735)) (node (lf 16040927441) (lf 882786895388868628) (lf 16040927441) (lf 16040927441))) (node (node (lf 10478020865789331144716) (lf 13825761358) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362510377) (lf 9150404814656219037748) (lf 4362510377) (lf 4362510377)) (node (lf 6510288921) (lf 116011093704764) (lf 6510288921) (lf 6510288921)) (node (lf 136905708437720) (lf 882795691481890852) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204511707358) (lf 8707800041680603316260) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 83572547584016) (lf 106113677910161) (lf 106113677910161)) (node (lf 67624059232299) (lf 9371783759039157452854) (lf 67624059232299) (lf 67624059232299)) (node (lf 614427) (lf 1044951125180874820) (lf 614427) (lf 614427))) (node (node (lf 92918464454791) (lf 3260711) (lf 9003074060844199149628) (lf 92918464454791)) (node (lf 2751782921) (lf 9371702677753190219800) (lf 2751782921) (lf 2751782921)) (node (lf 1581244) (lf 950340894362599432) (lf 1581244) (lf 1581244)) (node (lf 1876069) (lf 7231970428395444469768) (lf 1876069) (lf 1876069))) (node (node (lf 113810124972175) (lf 3490145) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884133) (lf 864793387331960860) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 116008409350164) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 9002857861673805905932) (lf 7449960491) (lf 7449960491))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 9150404808059149271080) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 116009885630506) (lf 1728659) (lf 1728659)) (node (lf 66528305913909) (lf 90170691289124) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1089541) (lf 3318163) (lf 801734195516145706) (lf 1089541)) (node (lf 417827) (lf 6641602564839673528336) (lf 417827) (lf 417827)) (node (lf 9224218816401005428890) (lf 8265006138411358617658) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 6272523563778688778248) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454317793297612932) (lf 3195187) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 8264961083723387158552) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495621) (lf 950367282642059272) (lf 13490495621) (lf 13490495621)) (node (lf 15906676933) (lf 6272559594774731063308) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398537) (lf 3244397) (lf 44533509398537) (lf 44533509398537)) (node (lf 15973269646) (lf 6715371534432717832222) (lf 15973269646) (lf 15973269646)) (node (lf 990906280788394124) (lf 122606956314666) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 200118431940652) (lf 7674692289463813898254) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 6715326495144419672198) (lf 12080930868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675319574676) (lf 113260972589096) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729159) (lf 122607492284464) (lf 729159) (lf 729159)) (node (lf 1103514964915290292) (lf 97867272699952) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 9003074050948594499626) (lf 11074117765)) (node (lf 125906229469349) (lf 9150449830861283524624) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187765) (lf 8265069192104676802624) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 738678308946083848) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3277119) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 116558433779736) (lf 12550758539) (lf 12550758539)) (node (lf 15503777927) (lf 1004396184787566604) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 6567779557548658819084) (lf 16040911015) (lf 16040911015))) (node (node (lf 936836693155233928) (lf 3449251) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 92487031319405306755432466) (lf 9150404802561591132190) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532684431) (lf 116009482977316) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958123) (lf 8781388850795878055956) (lf 1958123) (lf 1958123))) (node (node (lf 972865490711117960) (lf 1116999922857476160) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107986125593821334) (lf 7600896322462261133356) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023647) (lf 134155384815664) (lf 2023647) (lf 2023647)) (node (lf 9372063017957968363702) (lf 8560036937906308562980) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 1099008059235991600) (lf 13355835527)) (node (lf 15503532199) (lf 864774695634042904) (lf 15503532199) (lf 15503532199)) (node (lf 69823216705567) (lf 116562057658446) (lf 69823216705567) (lf 69823216705567)) (node (lf 942147) (lf 765686706665242632) (lf 942147) (lf 942147))) (node (node (lf 95117487743109) (lf 3375445) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 810742494416699420) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 1004392886386851854) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 846753699786522636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801187861) (lf 10939924496) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074931) (lf 136350046027806) (lf 4094074931) (lf 4094074931)) (node (lf 15101206735) (lf 1071979317867429924) (lf 15101206735) (lf 15101206735)) (node (lf 130857723298000) (lf 6936777493816350752788) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10478164998020038557708) (lf 1144030862041055267) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8120606761) (lf 9150449850652492824628) (lf 8120606761) (lf 8120606761)) (node (lf 15101272277) (lf 1004417078730031164) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 1071946878650023972) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 8523620417) (lf 6936741474914936373286) (lf 1335429)) (node (lf 123705863905425) (lf 1116971880478375952) (lf 123705863905425) (lf 123705863905425)) (node (lf 94905178115550791936065562) (lf 105565330604086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810635) (lf 1062977069569114216) (lf 1810635) (lf 1810635))) (node (node (lf 110512261111943) (lf 3195179) (lf 110512261111943) (lf 110512261111943)) (node (lf 26940786647049) (lf 8264916047727113371672) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953551008) (lf 950349690455752712) (lf 12953551008) (lf 12953551008)) (node (lf 7047258149) (lf 8781496930589865377800) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892837519) (lf 3195235) (lf 13892837519) (lf 13892837519)) (node (lf 1062952877763674276) (lf 900825483422728220) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13624713357) (lf 950373880517230612) (lf 13624713357) (lf 13624713357)) (node (lf 16846282987) (lf 765699907113009166) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080563207) (lf 10940039198) (lf 2080563207) (lf 2080563207)) (node (lf 103915996995749) (lf 102265856147496) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 1004406082405629994) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087123332661300) (lf 1044925284241702948) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 1044928579018031146) (lf 4630585349)) (node (lf 1466531) (lf 9150395787665754980368) (lf 1466531) (lf 1466531)) (node (lf 35738222026797) (lf 109963645616186) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820701) (lf 7674476113383164837896) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3211577) (lf 1006739467) (lf 1006739467)) (node (lf 127554691580040) (lf 8264979098121896673304) (lf 127554691580040) (lf 127554691580040)) (node (lf 15369543813) (lf 1004417075240370184) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605734408) (lf 3162479) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11215908654132547092496) (lf 8264898036627138740254) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1062970472298741900) (lf 122607493185586) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1941733) (lf 738678309751390228) (lf 1941733) (lf 1941733))) (node (node (lf 10330573011789929414664) (lf 1008906383028650038) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499191) (lf 9371900844932887904296) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 14965784624) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 114359947362352) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 1098976173398310960) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 109960827043856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105565801365684) (lf 9371900858127027437632) (lf 105565801365684) (lf 105565801365684)) (node (lf 1013431976714764496) (lf 1044923083607834632) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 864777994168942620) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 950362884863918092) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 8707601870102859120652) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 102816485367955) (lf 9150422816960100646942) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125265038) (lf 950362886474530852) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 6567806583544469602324) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959676955) (lf 13087801408) (lf 3959676955) (lf 3959676955)) (node (lf 3691421721) (lf 113261241024556) (lf 3691421721) (lf 3691421721)) (node (lf 2023575) (lf 950367285460631602) (lf 2023575) (lf 2023575)) (node (lf 8121131113) (lf 6936741473815424745508) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1122313) (lf 3473695) (lf 8560172053591711318066) (lf 1122313)) (node (lf 15503646887) (lf 7084261376612771282968) (lf 15503646887) (lf 15503646887)) (node (lf 11732696719620923932702) (lf 139651802185806) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1990885) (lf 801715503818473480) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3359063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416781) (lf 1116987273641295900) (lf 59926672416781) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 950357387439915022) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241481) (lf 1044912086343614476) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 107212987154460) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661834789) (lf 94569274638376) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 116009617195046) (lf 14027399313) (lf 14027399313)) (node (lf 1990771) (lf 9002812830075578630164) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399822) (lf 1144037461594194016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8120705049) (lf 9371846808334429126708) (lf 8120705049) (lf 8120705049)) (node (lf 15101272265) (lf 1062965523153518652) (lf 15101272265) (lf 15101272265)) (node (lf 17114816747) (lf 7674647265562168016932) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 7674692301558441803812) (lf 155653)) (node (lf 999887088878043286) (lf 17046683683) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11511308763640348606488) (lf 123157382692916) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 16711884953) (lf 122608700391486) (lf 16711884953) (lf 16711884953))) (node (node (lf 40134926082057) (lf 3227941) (lf 9003074055346641010738) (lf 40134926082057)) (node (lf 26940786663461) (lf 6862945483724127797272) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592305) (lf 139652204838996) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 6936777487219280986120) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794827) (lf 3391835) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915460059301) (lf 1116991671687872540) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 950349691261059092) (lf 1663051) (lf 1663051)) (node (lf 16712016041) (lf 8707664920497642422284) (lf 16712016041) (lf 16712016041))) (node (node (lf 117110136283269) (lf 116561319460892) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412501) (lf 9150395800859894513704) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 116009617309734) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 8707709960891962720276) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 1597575) (lf 3195139) (lf 846767993571999782) (lf 1597575)) (node (lf 1008911880453079192) (lf 86871082516496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 138001394393259) (lf 9371873831031705026614) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826971) (lf 1099008065611399276) (lf 1826971) (lf 1826971))) (node (node (lf 92919001391241) (lf 3178801) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670217) (lf 7084360455804573614104) (lf 3288670217) (lf 3288670217)) (node (lf 1613893) (lf 122604673695752) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 8781587002582412951560) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898509) (lf 3211625) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040419495) (lf 1144019866924613660) (lf 16040419495) (lf 16040419495)) (node (lf 14832771213) (lf 1071972719723921428) (lf 14832771213) (lf 14832771213)) (node (lf 9224444023324234301610) (lf 747675607630135310) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 1008913530189774888) (lf 10268893319) (lf 10268893319)) (node (lf 134702322573461) (lf 9150449844055423057960) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206549) (lf 950373881993625642) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205941) (lf 93469226172458) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 8707664936990316838954) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 9371765723749927010320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977629) (lf 123157785346106) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 720657313366704136) (lf 778319) (lf 778319))) (node (node (lf 5033287691) (lf 3506491) (lf 5033287691) (lf 5033287691)) (node (lf 10994736873683535806474) (lf 105563317338136) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6912860231) (lf 1098994316682887176) (lf 6912860231) (lf 6912860231)) (node (lf 7449927751) (lf 765699906978791436) (lf 7449927751) (lf 7449927751))) (node (node (lf 88520417976457) (lf 3178869) (lf 88520417976457) (lf 88520417976457)) (node (lf 11215908654132547092496) (lf 6862963501421172195358) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028197556239) (lf 127557510103144) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324303) (lf 6272631656766815633428) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119307817394325) (lf 1144021519950659638) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638307680295) (lf 6715425585324827770924) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 127557509644336) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 103364830937148) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 1062952873400696880) (lf 2617368583)) (node (lf 1368103) (lf 9371954874934276915216) (lf 1368103) (lf 1368103)) (node (lf 35738356244511) (lf 139650862661696) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 7674584199774221926408) (lf 876645) (lf 876645))) (node (node (lf 9887580933094851559428) (lf 3408201) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538124898341) (lf 864783491727163420) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 1044957718492545036) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 6567806579146423091212) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944596496403) (lf 3178881) (lf 15944596496403) (lf 15944596496403)) (node (lf 133603213598867) (lf 9371810767442782191646) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412305) (lf 950373881590972452) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 9002776801278559600660) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 3691323417) (lf 136350985551916) (lf 3691323417) (lf 3691323417)) (node (lf 5973385241) (lf 1071972721737187378) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238745) (lf 801730896981262372) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 155659) (lf 140204578889967) (lf 9002857874867945439268) (lf 155659)) (node (lf 88521357598865) (lf 6346364587667236257808) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638710399019) (lf 7084387493895012302902) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 130856044576830) (lf 680011) (lf 680011))) (node (node (lf 79791760605869320014209030) (lf 3162407) (lf 8707800054874742849596) (lf 79791760605869320014209030)) (node (lf 3288670247) (lf 8264898033328603856920) (lf 3288670247) (lf 3288670247)) (node (lf 532541) (lf 139654620758136) (lf 532541) (lf 532541)) (node (lf 1990819) (lf 8707664918298619166728) (lf 1990819) (lf 1990819))) (node (node (lf 9731956875) (lf 3408225) (lf 9731956875) (lf 9731956875)) (node (lf 130304812884139) (lf 1116992771199516700) (lf 130304812884139) (lf 130304812884139)) (node (lf 1925323) (lf 116008409235476) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 8560136003903971360780) (lf 1925227) (lf 1925227))) (node (node (lf 7822230218758660702340) (lf 878300893987373086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557072917) (lf 7600878305864728363048) (lf 3557072917) (lf 3557072917)) (node (lf 1745107) (lf 1062965521677123622) (lf 1745107) (lf 1745107)) (node (lf 66528306159701) (lf 8707908119275567382548) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1335443) (lf 3260675) (lf 8707709970787567370278) (lf 1335443)) (node (lf 303139) (lf 9150341744470226436112) (lf 303139) (lf 303139)) (node (lf 1126003273486450858) (lf 136351656640566) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 2056395) (lf 5460866824533992112136) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 98966247473176) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910645915652) (lf 1004406080123928584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 6936615359831718608908) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175837705) (lf 3342697) (lf 26939175837705) (lf 26939175837705)) (node (lf 15973302438) (lf 15033171996) (lf 15973302438) (lf 15973302438)) (node (lf 15906414733) (lf 122606553661476) (lf 15906414733) (lf 15906414733)) (node (lf 1639370194860933164) (lf 8560090969007209201678) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671546503) (lf 11544059948) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 9150485872852442087464) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1071972721200316458) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027414004498612) (lf 1044928582776586282) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 8707709972986590625834) (lf 11074084997)) (node (lf 95119098552453) (lf 9371783738148436525072) (lf 95119098552453) (lf 95119098552453)) (node (lf 11658630518499585720364) (lf 8265042170506912530496) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1827023) (lf 6936642379230459625480) (lf 1827023) (lf 1827023))) (node (node (lf 11476770955) (lf 3277117) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 109961363914776) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 950349690724188172) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 6125057699778824273932) (lf 15638257863) (lf 15638257863))) (node (node (lf 720655664502898824) (lf 3309941) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92484965266054652776169490) (lf 98966650126366) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 1004393987374891044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740300070990) (lf 738671706910261268) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 972865490711134356) (lf 13087752250) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 100617260679318) (lf 9150404810258172526636) (lf 100617260679318) (lf 100617260679318)) (node (lf 2023635) (lf 130856044576816) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 747687701318516772) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 1062957271447273520) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 756688302966538264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956063) (lf 123158724870216) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 6936723444023752441864) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3359055) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723179) (lf 1116985074618007580) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147913) (lf 950340894765252622) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 8707628891700623392780) (lf 16712016103) (lf 16712016103))) (node (node (lf 46731190542357) (lf 878307490117713936) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061900174174208146) (lf 113260301500446) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1712335) (lf 1062965521542905892) (lf 1712335) (lf 1712335)) (node (lf 15906709713) (lf 1044916484390125588) (lf 15906709713) (lf 15906709713))) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362510361) (lf 100067638165556) (lf 4362510361) (lf 4362510361)) (node (lf 8120901705) (lf 122608163471420) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521933528) (lf 936838887815643172) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1106053) (lf 140204243271902) (lf 8707908128071660404772) (lf 1106053)) (node (lf 123705863954577) (lf 756683904920027152) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576115755) (lf 7822284278442500816950) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 1062972120760156228) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110510650499207) (lf 3309863) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046766631) (lf 6641602569237720039448) (lf 7046766631) (lf 7046766631)) (node (lf 12953551008) (lf 1004384089891045384) (lf 12953551008) (lf 12953551008)) (node (lf 7315726437) (lf 7674692286165279014920) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892722831) (lf 3514795) (lf 13892722831) (lf 13892722831)) (node (lf 130303739076749) (lf 1008908577555300380) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513099) (lf 122605479116820) (lf 15906513099) (lf 15906513099)) (node (lf 7181262891) (lf 8707745985290935238668) (lf 7181262891) (lf 7181262891))) (node (node (lf 1677910035) (lf 900827138461597726) (lf 1677910035) (lf 1677910035)) (node (lf 64325524299813) (lf 100066832859176) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 122606955397162) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272316468) (lf 801730904363253796) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 872488965) (lf 3326211) (lf 846770192460939306) (lf 872488965)) (node (lf 1351843) (lf 6862963493724590800912) (lf 1351843) (lf 1351843)) (node (lf 1126002723126591642) (lf 105565599039546) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810525) (lf 630578717843881992) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399558) (lf 3227955) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919873962120) (lf 9150404799263056248856) (lf 92919873962120) (lf 92919873962120)) (node (lf 117111478853765) (lf 936823494854443016) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 666609713886167052) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035244958226898321416) (lf 3260781) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 26941055115281) (lf 6862945487022662680606) (lf 26941055115281) (lf 26941055115281)) (node (lf 1062963874826322060) (lf 10738098224) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941739) (lf 8560136005003482988558) (lf 1941739) (lf 1941739))) (node (node (lf 1253401) (lf 13087703092) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 9371873823335123632168) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729111) (lf 116011093688368) (lf 729111) (lf 729111)) (node (lf 1117027413064843444) (lf 103364830920752) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 13221601413) (lf 3522833) (lf 882803388063301680) (lf 13221601413)) (node (lf 99517413499013) (lf 105562780467216) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557187757) (lf 9150512907644345892928) (lf 106115557187757) (lf 106115557187757)) (node (lf 12986944728738600517712) (lf 765699906710355976) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476885643) (lf 3350935) (lf 11476885643) (lf 11476885643)) (node (lf 15772115115) (lf 123155503644696) (lf 15772115115) (lf 15772115115)) (node (lf 8486430125394151096454) (lf 116007872364556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 6936714439023520940044) (lf 16577781927) (lf 16577781927))) (node (node (lf 936836693155217544) (lf 3187075) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 102816619602099) (lf 100066161770526) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297862) (lf 122606552743972) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 9002749779680795328532) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 12885426211) (lf 1269787) (lf 1269787)) (node (lf 135252212498582) (lf 102266124582956) (lf 135252212498582) (lf 135252212498582)) (node (lf 1826967) (lf 950362887414054962) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 9002758795676143108132) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 846774590641766450) (lf 11208417415)) (node (lf 100616656707719) (lf 900803493189877784) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216672799) (lf 9371900865823608832078) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 6567806576947399835656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731940485) (lf 3391829) (lf 9731940485) (lf 9731940485)) (node (lf 59926672416805) (lf 819749693805658140) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 950350790370050062) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 76969975087116) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83417800140907063963435012) (lf 13087408144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187621) (lf 139648580960286) (lf 3557187621) (lf 3557187621)) (node (lf 14027448465) (lf 1098994318561935396) (lf 14027448465) (lf 14027448465)) (node (lf 15973843152) (lf 801722101693562900) (lf 15973843152) (lf 15973843152))) (node (node (lf 1302559) (lf 1144030862041055299) (lf 1302559) (lf 1302559)) (node (lf 8120606745) (lf 105565196386356) (lf 8120606745) (lf 8120606745)) (node (lf 14564368585) (lf 1044951124644003900) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 1098968476816900132) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597573) (lf 8120967233) (lf 846767993437683750) (lf 1597573)) (node (lf 123708011454617) (lf 9663905808) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399648939) (lf 9371810780636921724982) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056413) (lf 1062977070374420584) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432581) (lf 3244331) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128485) (lf 9150359763266782461976) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 1004392885984198664) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 936823494652968968) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600770206283894702214) (lf 3228003) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1062944631225090188) (lf 954868679756480540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906463885) (lf 1044951121959649300) (lf 15906463885) (lf 15906463885)) (node (lf 16040943819) (lf 87970460073998) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 13087522846) (lf 3691241495) (lf 3691241495)) (node (lf 103915996995733) (lf 9371783751342576058408) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632900) (lf 116009885745194) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 1062939682751217700) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1062942977795948586) (lf 1409392645)) (node (lf 1351717) (lf 98965710602256) (lf 1351717) (lf 1351717)) (node (lf 35738222026781) (lf 9150512904345811009594) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305045) (lf 720654014831771656) (lf 15101305045) (lf 15101305045))) (node (node (lf 1812045835) (lf 3227961) (lf 1812045835) (lf 1812045835)) (node (lf 127554691563656) (lf 102264782405656) (lf 127554691563656) (lf 127554691563656)) (node (lf 8412670170696942895236) (lf 1044951121154342920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 8559955859918876213260) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 3244399) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369129474381414440) (lf 9150341752166807830558) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 44535523139655) (lf 122608164274236) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906676909) (lf 765699907515662356) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954929301) (lf 1008913531129298998) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228309043) (lf 123156577386536) (lf 4228309043) (lf 4228309043)) (node (lf 974871) (lf 116011630624816) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 127554087092272) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 103358254252080) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 9150512881256066826256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 105565801365676) (lf 9150593972437638709312) (lf 105565801365676) (lf 105565801365676)) (node (lf 1013431976714764448) (lf 6125057697579801018376) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 15944059559947) (lf 3227973) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055131685) (lf 10603446300) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 1004406080392364044) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 9002749775282748817420) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 133603213615283) (lf 102265185058846) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 1004406082002976804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2089199) (lf 6936741465019331723284) (lf 2089199) (lf 2089199))) (node (node (lf 10671579283) (lf 1144021520621748288) (lf 10671579283) (lf 10671579283)) (node (lf 8120623157) (lf 8265096202707324796972) (lf 8120623157) (lf 8120623157)) (node (lf 9076798002143725928598) (lf 950373882530496562) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 991349) (lf 765702100767555620) (lf 991349) (lf 991349)))) (node (node (node (lf 40134925950983) (lf 3490079) (lf 8707746006181656166450) (lf 40134925950983)) (node (lf 15503515783) (lf 9150296712871999160344) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 846751500763267080) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 33538124849165) (lf 11543085084) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560226109437932765320) (lf 950362884998135822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241449) (lf 1062926485121531916) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283283) (lf 107214597963804) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 7084360464600666636328) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843409) (lf 122606686961702) (lf 1843409) (lf 1843409)) (node (lf 7852679219) (lf 846758097967349780) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777367054) (lf 16643981347) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8120508441) (lf 113261777895476) (lf 8120508441) (lf 8120508441)) (node (lf 16711950553) (lf 1062952873400983612) (lf 16711950553) (lf 16711950553)) (node (lf 17114816699) (lf 8707664933691781955620) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 286725) (lf 8523800639) (lf 8560136017098110894116) (lf 286725)) (node (lf 999887088878043278) (lf 17046986878) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 11511308769137906745368) (lf 9371954894725486215220) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 761939) (lf 127558314950718) (lf 761939) (lf 761939))) (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 1062952873400713276) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 7084306412609045069848) (lf 2751782949) (lf 2751782949)) (node (lf 532543) (lf 136354475212896) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 7231925392399170682888) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794823) (lf 3539291) (lf 43432789794823) (lf 43432789794823)) (node (lf 95119232770189) (lf 12080021532) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181295691) (lf 1004392886789505044) (lf 7181295691) (lf 7181295691)) (node (lf 15638012073) (lf 9002812825677532119052) (lf 15638012073) (lf 15638012073))) (node (node (lf 810731505810817156) (lf 1335324) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094074917) (lf 98967321215016) (lf 4094074917) (lf 4094074917)) (node (lf 15101206673) (lf 122606687076390) (lf 15101206673) (lf 15101206673)) (node (lf 16846315699) (lf 9002857866071852417044) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1204363) (lf 3219847) (lf 7231970444888118886438) (lf 1204363)) (node (lf 1008911880453079184) (lf 6862945479326081286160) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 102816351084699) (lf 116560447045686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 1099008066416705644) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3211569) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046832169) (lf 7379508360984463310872) (lf 7046832169) (lf 7046832169)) (node (lf 46734143692805) (lf 950357387037261832) (lf 46734143692805) (lf 46734143692805)) (node (lf 6778560549) (lf 9002947931467330224136) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854089) (lf 3228009) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040419471) (lf 13422362652) (lf 16040419471) (lf 16040419471)) (node (lf 15906513037) (lf 1098994317488193556) (lf 15906513037) (lf 15906513037)) (node (lf 1941613) (lf 6936741461720796839950) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 11275624488) (lf 12282175639) (lf 12282175639)) (node (lf 103915996881045) (lf 105564391079976) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 1044951123436044330) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641074869) (lf 801734202898137130) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 9002812842170206535722) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 8264979093723850162192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738221912093) (lf 136351925076026) (lf 35738221912093) (lf 35738221912093)) (node (lf 1040479) (lf 6051198663690790535176) (lf 1040479) (lf 1040479))) (node (node (lf 5033517067) (lf 3178813) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 9371810764144247308312) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302181895) (lf 1004380791624548364) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 87970325856268) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697043081) (lf 3195253) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 9150359766565317345310) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 129757338665068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648386740300103782) (lf 738671705970737172) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 119307280490633) (lf 878307492936286266) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680279) (lf 7822230229749414133804) (lf 34638307680279) (lf 34638307680279)) (node (lf 2023641) (lf 127558314950704) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 1062952876890751036) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 1071960072789655600) (lf 9597689991)) (node (lf 10846928731713944436742) (lf 136349106503696) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 69823350956091) (lf 9150512912042392404040) (lf 69823350956091) (lf 69823350956091)) (node (lf 942181) (lf 8560027915313891016712) (lf 942181) (lf 942181))) (node (node (lf 9887652990688889487364) (lf 3424585) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 900812289282998300) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 1062965519932293132) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 6936741460621285212172) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46731190509587) (lf 107212047613968) (lf 46731190509587) (lf 46731190509587)) (node (lf 6863008549520194945170) (lf 9150485867354883948574) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750363153) (lf 1004417077119418404) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960233) (lf 801722100888240148) (lf 16040960233) (lf 16040960233))) (node (node (lf 837756402512576650) (lf 1144024269602144328) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120623145) (lf 139649520484396) (lf 8120623145) (lf 8120623145)) (node (lf 6510288969) (lf 1098994319501459506) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521933528) (lf 846766893926055972) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 548875) (lf 1148555360443678942) (lf 1062939679261179940) (lf 548875)) (node (lf 106113677910169) (lf 7084234350616960499728) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064487979) (lf 9150422830154240180278) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007699) (lf 134155384815678) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605869320014209028) (lf 3211559) (lf 8707908141265799938108) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 9150341748868272947224) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362575921) (lf 116009886015530) (lf 4362575921) (lf 4362575921)) (node (lf 1597603) (lf 8781451894593591590920) (lf 1597603) (lf 1597603))) (node (node (lf 9731956871) (lf 3440993) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125901) (lf 12214255644) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 950357387842568212) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 8707709956493916209164) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087049461892) (lf 819744752982736926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7852171301) (lf 7822239234749645635624) (lf 7852171301) (lf 7852171301)) (node (lf 1728707) (lf 1071972720931880998) (lf 1728707) (lf 1728707)) (node (lf 64329148440629) (lf 9003074038853966594068) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8781496947082539794470) (lf 1597587)) (node (lf 319523) (lf 92368640737296) (lf 319523) (lf 319523)) (node (lf 1126003273486450842) (lf 139650191573046) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1663131) (lf 720652915320127496) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 3326257) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 7084369463003828371480) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295834821) (lf 116007604043784) (lf 14295834821) (lf 14295834821)) (node (lf 15638241445) (lf 7674485122781442850828) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361882121) (lf 3178861) (lf 44531361882121) (lf 44531361882121)) (node (lf 130853293572238) (lf 16643981340) (lf 130853293572238) (lf 130853293572238)) (node (lf 15906611341) (lf 122606687879206) (lf 15906611341) (lf 15906611341)) (node (lf 200118431989804) (lf 8707664921597154050062) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 12282224791) (lf 13087637548) (lf 12282224791) (lf 12282224791)) (node (lf 846776247694688404) (lf 109962437656616) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9002984002601856041108) (lf 1098994318964588586) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117027414004367540) (lf 1062942981286101034) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 9002857878166480322602) (lf 13221568645)) (node (lf 125905692598437) (lf 7379562399781945344016) (lf 125905692598437) (lf 125905692598437)) (node (lf 11658617006051033448476) (lf 9150485886046581620800) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 2089183) (lf 7674512142180183867400) (lf 2089183) (lf 2089183))) (node (node (lf 13624254603) (lf 3162431) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 113259898847256) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 1004392886252634124) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 6272631652368769122316) (lf 15638257831) (lf 15638257831))) (node (node (lf 936828446616682632) (lf 3342709) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031319406406334308386) (lf 6863008537417445982238) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858300559) (lf 950352990869733412) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718443) (lf 7674584206371291693076) (lf 17114718443) (lf 17114718443))) (node (node (lf 972861642219094152) (lf 954870336271843392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135252212596902) (lf 100067101294636) (lf 135252212596902) (lf 135252212596902)) (node (lf 1728663) (lf 130856849883184) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 6936723459416915230756) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 1062963868517138480) (lf 10134610055)) (node (lf 12282306727) (lf 774702701744455704) (lf 12282306727) (lf 12282306727)) (node (lf 34638576148511) (lf 136352864600136) (lf 34638576148511) (lf 34638576148511)) (node (lf 942187) (lf 7674593206973476683784) (lf 942187) (lf 942187))) (node (node (lf 9731940491) (lf 3440975) (lf 9731940491) (lf 9731940491)) (node (lf 59926403964941) (lf 11274616860) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 122606285078542) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 9002776796880513089548) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 900827137522073616) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061901273685835922) (lf 116558836432926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027448465) (lf 1062972118612672548) (lf 14027448465) (lf 14027448465)) (node (lf 130857723298000) (lf 1062930883168043028) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10478164998020038606868) (lf 14228414548) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8120705077) (lf 7084387492795500675124) (lf 8120705077) (lf 8120705077)) (node (lf 5973286937) (lf 950367286131720252) (lf 5973286937) (lf 5973286937)) (node (lf 136905708339416) (lf 1044925280483147812) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 1138821) (lf 8523817057) (lf 9003074047650059616292) (lf 1138821)) (node (lf 123708011454623) (lf 864770297587531792) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178124558541550665754) (lf 8265006136212335362102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827037) (lf 1044951125986181200) (lf 1827037) (lf 1827037))) (node (node (lf 92919001325703) (lf 3326247) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 6715389545532692463640) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953551008) (lf 116009215262728) (lf 12953551008) (lf 12953551008)) (node (lf 7852597349) (lf 8560136001704948105224) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 3539297) (lf 10671480971) (lf 10671480971)) (node (lf 130304812884109) (lf 12482723868) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027415693) (lf 950367283447365652) (lf 14027415693) (lf 14027415693)) (node (lf 16040960235) (lf 9003074034455920082956) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 2080579607) (lf 2080579607)) (node (lf 64325524299797) (lf 7600896320263237877800) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 950357389318963242) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434528969722038816768052) (lf 846766900637040676) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 93462649503786) (lf 1409359877)) (node (lf 1368227) (lf 94567664025616) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 9371810782835944980538) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 6567671468958578475016) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793767399556) (lf 3277107) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 127554691580068) (lf 100065759117336) (lf 127554691580068) (lf 127554691580068)) (node (lf 15369674949) (lf 950373879711924232) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 6567707499954620760076) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389073414974177288) (lf 3309933) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416605713) (lf 7084306415907579953182) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472298791052) (lf 14966587440) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15906726061) (lf 8707709957593427836942) (lf 15906726061) (lf 15906726061))) (node (node (lf 1677910025) (lf 878307492667850806) (lf 1677910025) (lf 1677910025)) (node (lf 9002857884217955877012) (lf 9150539916047970631720) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680007) (lf 122608163455024) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 10737926192) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 1044932977064558640) (lf 11074183301)) (node (lf 125906229502117) (lf 9371810759746200797200) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665325) (lf 113262583201856) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890896033) (lf 87970057420808) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624500363) (lf 3547567) (lf 13624500363) (lf 13624500363)) (node (lf 129205167022219) (lf 136349643374616) (lf 129205167022219) (lf 129205167022219)) (node (lf 1646665) (lf 122604942131212) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 738667308863750156) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 100617462112403) (lf 9371765731446508404766) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 950357388916310052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 6936723450620822208532) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080612379) (lf 12886237248) (lf 2080612379) (lf 2080612379)) (node (lf 4362526773) (lf 105564659515436) (lf 4362526773) (lf 4362526773)) (node (lf 2023623) (lf 116010422616114) (lf 2023623) (lf 2023623)) (node (lf 991351) (lf 765702099828031524) (lf 991351) (lf 991351)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 9002857882564526833714) (lf 13356032135)) (node (lf 127005875314855) (lf 954846689523630104) (lf 127005875314855) (lf 127005875314855)) (node (lf 11732417495893935570974) (lf 123159127523406) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892581) (lf 6936741458422261956616) (lf 1892581) (lf 1892581))) (node (node (lf 11611021453) (lf 3424597) (lf 11611021453) (lf 11611021453)) (node (lf 33538393350157) (lf 837764092583575580) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668906121) (lf 950352989393338382) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 882782497342357516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3557187605) (lf 7822194198753371848744) (lf 3557187605) (lf 3557187605)) (node (lf 15101206729) (lf 1099000915631702052) (lf 15101206729) (lf 15101206729)) (node (lf 15973810384) (lf 7674647256766074994708) (lf 15973810384) (lf 15973810384))) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362412057) (lf 9150485879449511854132) (lf 4362412057) (lf 4362412057)) (node (lf 16711885013) (lf 1044957721713770556) (lf 16711885013) (lf 16711885013)) (node (lf 8255266875) (lf 6936777502612443775012) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1138823) (lf 211114689232960) (lf 936839987327270950) (lf 1138823)) (node (lf 123708011454609) (lf 1143993478645252112) (lf 123708011454609) (lf 123708011454609)) (node (lf 103916399648923) (lf 109963377180726) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 1071984268823871592) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454789) (lf 3260715) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751766537) (lf 94568200896536) (lf 2751766537) (lf 2751766537)) (node (lf 1614019) (lf 950350789967396872) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3309923) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674252) (lf 1008911876090232860) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906513093) (lf 1044957719029415956) (lf 15906513093) (lf 15906513093)) (node (lf 16040943787) (lf 846764700405825550) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175943) (lf 878301994170105896) (lf 3691175943) (lf 3691175943)) (node (lf 134702859460787) (lf 7379562412976084877352) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762089264516544363790356) (lf 122606955511850) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 765703206855852070) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 1098971775351783466) (lf 2483134469)) (node (lf 29140078370853) (lf 8264961079325340647440) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504349) (lf 113262180548666) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843421) (lf 639585917098639368) (lf 1843421) (lf 1843421))) (node (node (lf 2885787659) (lf 3277113) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1062965519663857672) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8707529812508821061644) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992845) (lf 3285391) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369121227708629008) (lf 92369580261406) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 44535523139599) (lf 10738098238) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941677) (lf 87970862727188) (lf 1941677) (lf 1941677))) (node (node (lf 84122774184073) (lf 1116992771199623222) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405351) (lf 9371954888128416448552) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038938879508502) (lf 122608700391472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 129753110380592) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1105927) (lf 3293461) (lf 882808885621522480) (lf 1105927)) (node (lf 8412490009117514285188) (lf 113259361976336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916332548268) (lf 123158187999296) (lf 103916332548268) (lf 103916332548268)) (node (lf 1013431976714698912) (lf 6272631650169745866760) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 15944059559941) (lf 3260741) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538393350187) (lf 810740295393411100) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120437257) (lf 116007872479244) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 747674507178983436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (node (lf 102816619585683) (lf 9371783745845017919518) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 116009483092004) (lf 1712209) (lf 1712209)) (node (lf 1958095) (lf 7231889370199221420052) (lf 1958095) (lf 1958095))) (node (node (lf 10671579275) (lf 954873085252239432) (lf 10671579275) (lf 10671579275)) (node (lf 4362526761) (lf 9150539918246993887276) (lf 4362526761) (lf 4362526761)) (node (lf 6510288981) (lf 1044951123972915250) (lf 6510288981) (lf 6510288981)) (node (lf 8121131113) (lf 8560054952304818077732) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 22541666230281) (lf 3522847) (lf 8560226096787239862322) (lf 22541666230281)) (node (lf 127005875298439) (lf 86871619387416) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592317) (lf 9371954912317672259668) (lf 4362592317) (lf 4362592317)) (node (lf 1876131) (lf 936823494652854280) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204107) (lf 3473751) (lf 17043571204107) (lf 17043571204107)) (node (lf 59927477723173) (lf 1144008871808172060) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 116008006696974) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1098955282677366796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516071190661) (lf 107214866432028) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325524299827) (lf 7379508369780556333096) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101206673) (lf 950357389050527782) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 7231970434992514236436) (lf 16577896691) (lf 16577896691))) (node (node (lf 88521357615247) (lf 16644333688) (lf 88521357615247) (lf 88521357615247)) (node (lf 11511056562061215858712) (lf 9371873829932193398836) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 15101272217) (lf 1062972120223285308) (lf 15101272217) (lf 15101272217)) (node (lf 16846315707) (lf 9002812838871671652388) (lf 16846315707) (lf 16846315707)))))))
set_option maxRecDepth 524288 in
private def p36904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3e11a8371059e429420490d521ae0b6c426826100322114753883321c60c241898e891cf2103c74a484586e2435411a884d04c2015c72780531c7600cc86b82db228e3a7c24e82cf0d460e5c74a8305062639e489580bf058a43dc422484da1ae1ae4753884d1c760c4489e484da1ae0b6c86a86b5109a39e4751912b0d260b3c88ec0bf222f1cb4497882311320b1286bd0d506e239fc11a825d04b61ad40298ea32296451286ac2cf214a10241b8823521ae447474490d51d4e0e4488b50d5846a435288bce4f00ae0574131867b06d9434e11a90d2a1af44b474482cf214a10241b8823521ae3a8c1898e9507120e2c7278ea702ba438a86bd1171cf20b6c8968e8921ae3a541888e3b017e1c44167911ea25b0b3c16d9117214a39e42078e95062238ec05f83131d4639e4388911fa23e0b1288bc3051d2a435c89c8e88927320dc49c50d7a1ae05748a450d7859e42942048371046a44ba168c95511190b3e1b88235046208cc73c8e89222e435c12783051d2a0e241c58e4f1d4e05748718783059e0b4421484272259435e1198e89046239e41b8823521ae393c02b815d04c619ec35c836d227e3a9a88bc2311cf20dc411a9117109a1ad4184825ca22f08cc74482311cf208d416d912904b521364199145109a3a9a852c3711cfe08d488b90a505b6097412d86b500a63a8c8a5c2fb1c7542961b89117046a429435a825d04c20c4c02b8e9522930e2472750a5a22e20cc7539145109a39e4751869d214a24bc41188992245451e11a805b0d7609828a2c8331d4e0dc411a825b00ae0e44727512b90663a9c7518371046a1c4473c884d21c2096c0298534909b0c1489e48339d460dc411a86b904ba0984019805300b6015c71d8e9f1c9e20cc388912a90673a8c34f849d0e5a24cc49b882b1066237442684ad02e603a405f912ba25639e288bce7f0506445c74483732272447474a8e7905b60c4c8918ea31132226c3888823104e2294497888f067a1cb41eb86630d2a09a475082af1cdd450e4158890924319d441b8920a2830b6c73f8235002e03341318e3b0d6a0bec751511d86e208d41bb83791c9e4474753513986e208d41b9837706f23a547278ea7060a447602b86b904c5154e25080730aa61b4426a511786e239fc11a91171c9e015c0ae911d04c619ec35a86b906da3a8c75391392282436617182f921b239e28a0c283067a22944118899227639e489fc41d227b0e2c74a513b8e220b0a89cce7f090a3a7289bc899104644c6452833ca23b44c473c91231132208c45282db2239448e16d91231cfd44c688b8e4f02ba0dc411a83051d2a44c4897d0e3225d44c61828e95049e10a421382cf05a244c43c1912ea26b0cf4899c88d12aa2292898ce9506e244b4897c38b1d4d44b611a909702ba015c65b8cbb04fe128c31985a5031d09fe348803104fe1a4401887d103620f5288bd1171cf2435c895c30507123a5286bc23506e2435a894c0531c76005c73f823505ee0bec74a8ea321f7107487d5127846a1ae43c1826300320daa892c7830f594486247833ca22f448488b5123a2320b0c71d8711062a3a8a890c2db07123a5418883131c763a8c05f8711058e447e44c8823114a44761418e7f2237124419e51178722445c7535119817e0b84160511785060dc473f82350d72098c0298e3b017e0b8474e82c1222b226441188a52227121419e5111911e443e4ab889aa21b055c1a6510b905e22da884c26921ea0d32883c1e9017e0bac22582c1220b43dc4635103904622c41a65101880222c44aa88b8a1ff16542cd8e9f21fb127c02d86bb097943ee38c82d8a1f317dc2d7485f9066217a87bc955113143d644790f392ae22ca878c2330016017c1a883bb0501140e1198295077e140a877d0d121db223441189230dc5140e28190eb80160d4229dc5c907a914d629d861b0a6943a62878536a1cf242442650e592a22372871c78306d9438611a805b0d76097a86fc59b15314376499872392a2221206bc72301ae0b6286dc15d0f0610741b650d9883a3a5286bc38906ee0e4474a8e891d4e107486ac6b90f060db400c8262908b211446c80e902e612b248ec82b123a19d2869c36706d2006433d8262a1a308c4032826aa19f257443a50cd8b7e21e44a988fca1970fe41f183fb15052fde1f383fd155d28ee51d8aab01022fda864c0630d8609aa863c7830d561eaa32cc64b0cb2203c316855491d3250c47450c58c9617f432e4dbf8c9615ac28585569b7b36fc6de85dc99bf337c67085dca18720043ff8690a183428c10590bf83be00c2281c6c304d913f628185c509f91c7638e871b0c6542f630181cea177180c0e846eb92b223d2374c6eb0cc61ba285cc8f712a621b285bc63903da195485ac86b12b22432859c64d0996142c2b48556a163132c2ad50af8ffa204a2bbc64b0aee18fc32d50ad90ea257443150ab8c0a07424b0c87d122a2582854c1d9087e105a853c7230c65074e21682d9084a18ca0e5c1d30b92072a216c42301aa0b62215c42d0c6210aa852c7110e55428e0d481dd04152fae32481d717d542860f08204a13f175c2e3909d815613fa5f5c46921352ad655a8beb18320f6c5f94ab595862ad41eb8aaa97d70fb41f08beaa13706740fc40cf8196033c319509984621034161509782ba0daa84ac22d0489) (ReplayFast.packedGroup 6 0x14b475182e31cf20ea4753839b1d121df40ba8283059e39fc11a8cb71976033407d811f0a56146c0e987210c66108c41943c585b614a47278e7f046a0f1475182fb05c638ec73c8053019a098c07d811f07363a241d48ea71d461a740668175050639fc11a8cb7197620e42cd8e9f0a56146c0e9870d0e4218cc21188d90686229c41389310e5120e6751869d019a05d414182cf1cfe08d465b8cbb10ba146474f852b0a36074c3908633084620e41a188d988fa117242cc951126520e60ab877d046622944538823104e22c442c8947222d1a4e4a3895712490f1611a82db078a38ec029826307363a241d48ea70a52393c34981570efa08cc0ba82cf11b220e44118ea111620abc1a883bf1cdd1a4e2cd869290731a5c167885d1071236646c88398a321a4e2968e9e8a331274351859b09590f1616d85291c9e05d414182cf1cfe08d41708e790e32146475383a904c6450489482d91d12102411981571d3a1a4c0918e43064e0c8c7528e6f0d8e0f1488446938a52393c0ab8233075205d414182cf1cfe118423e8343114a0ef48814529846a015c1d382628a330b6c73f82e11cf208d438c842d059e32dc65d869304c60e6c744877d225a3a7c29485191096074c0698e43024620e242fc7df0dd120e60ab8838909714a428c8632907308cc0ba8283059e39fc212883388ba11f41a18e9d114a0ef4398c82311620d42349ce7f05c239e416d82cf046a005c02d912905b23a7c7448409093a1a8c2cd82330efa055c1a988b1104623642564175859e39fc11a817505b6438474f849d0d26097c12e803300a6015c71d8e4f05c20bdc73c8e9522520ea4744912b1d4d1a4e0ba82db21c23a7c24e82cf1cfe1a4c35a86b91d463a9c17d82f91c763a5446483a70736393c744859b008a4472334c9551161114631685368827217c4a64411882622c20bac8331d2a05d47538e7f0916104471d88391096199433486a31d3e43848a383091cf202fc16288991046231c2288e4f07421cc2228ce3b1d2a0b3c0f4845080e701cc2ee484b90721ad42088e3b1cfe20cc74a848b059e08d43988b7916ee098418483a11cf2393c05f81e9007a1144466882f109603a25bcc4111c7639fc4198e95091605d475382cf00b6015c74f8e4f03d2166c22888cb105625243ee879a8e6320e435a883302ea08d4744873116ee097402b83b28e6308cc41c8e7f10663a5424582cf06121cc473c494b80ee177241cc839228e39fc4198e95091605d47538ea30d3a104471d82cf16f23a241d08e4f03d211444a588cc96f305d47538ea30d3a0b3c3be8b79126620ac4a488de96f305d47538ea30d3a1cca41cc1751d4e3a8c34e8839129720bc49a873290733a7c2088e3b1d4605d4753869d1cfe20cc74a848b16f20b3c41c8e4f046a015c13083a11d121df44a588df8fba1e5242dc8df127e252a41cc041093a1a740f4859b08a212b487288ca882339fc4198e9509160b3c11a805316ee0c1c18a8e7904622de413084111c9e0e847448731881e448c2ccd1050899104e4aa88c6882339fc4198e950916014c5bb831502ea3a9c751869d060e39e4388823101b632e465a885b0b321cc449789311046209c44c88a722460b142088413018e030c30a89031072214409b834090b739fc4198e950916014c5bb831502ea3a9c751869d060e39e43888231059e44bc395892f1266208c415889910b62524162879b000600341fe8176a25f05d47538ea30d3a1c4473f90d78e560cf4852893096f31abc3bc4b77846a097c35786b50ef120ce0ba8ea71cfe08d465b8833074e393c86b80530622097c87086af1d3e3a842cd82a70fbe2ddc87c8b78a1af20cc1cd8e89074e393c0ba8ea7059e38ec01e90d721c23a7c896c49d22571a8c2cd911d895a21760ab877d0466236446f8823105e22c442e894b222f445c1a850d790660e6c74481751d4e08cc18283131cf23a8c38880bf0d3a0b1444c8823125e435a88bc79707d205da86bc72d1d4520ce8a388330d6a14d4464c23500a60c4412d484d8e2208c488e483382ea3a9c8a38e9f0d46127411a825d04c20c1418883130066015c73c8e3b1d46393c11880bf0e22166c16284ad1132255446c4175846a1ae441981751d2a0ea4182825c82eb20cc4268309060e38ec86b9117059e39fc1d683a31c9e3a240f4803d091608cc0ab844b118e23244658823104e20ac45888a710b6443419e83e502e9435e419884d060e0c2486b9117a28e14d286bc3a31d12102c74e50d5908e42964ab88a6909b20cc35c82cf1cfe08d4870825d04be0eb41d1801700a6393c7448e3b03d2122c426823508120b6438c8534909b08cc22588c7104622c48868845877a3a72419c6b9059e39fc11a8e79046220cc12e825f075a0e8c1d480531c9e3a2474a8e3b0916103c88348339cf208c435c82cf046a20cc7518711109a3a5418f884500a6448c1308899113a0eb41d188231056393c744892f116a055c1a986670e59213673c88331d461c4411883a90622451c71d8e9f017e1a7c88b48459cf21ae411a8437081e0c7c744805307460982419ce790d7208d41898e95106610242078e890746438c00c826090670c5471d83131d2a39e411882cf1cfe21141d68832908b0c5471d83131d2a39e411886b9059e39fc11a826100ae20ce727848f220d)) (q (ReplayFast.packedGroup 6 0x1dc7444885819a03ea1a0c89b12ae229c1a048478d6e169c3da48339106255c453833e904b22444048951127a1d1a411ce9d110a39bc4119099104a393c4408955113222340038e651cfe0a6411683c3106609a41338e790cd6211a465c6010fd522164428e9c904b39fc0038e6505e2209474a48859cfe12144119099000e399414c823b045a232c73c83231c863a9c71d90d91d461a8417a833d110a090a753c8232132001c7328e7f05323a9a86cc719019a0c3c16c48cb9cfe12144119099000e399414c82dd11953a9e17981231c9e3a7e442833a919720ac7274885a14a220a411c0071cca39fc2048e9d090a208c73c841d1d2a0e1c17890fb110a2544465844c904739fc74e8485000e399414c82dd10463a5441590fa904739fc0038e6505ba10241168cb71976108420f882321b2393a411ce7f000e399416e8299045a32dc65d8371071e3a9c4118e9f048a436644089551132446489d8e3b10723a8a74fc0071cca32dc65d8e9e9c9f43ec74a80071cca39fc14c8e4f21b143ee0038e651cfe0a641c387f0a1eb035431950eb8c0a073a74fc6a70d423a7c4258ea2a1b3001c732822d0486090435288231d4d393e0038e65045a0e7c1ce8ea71c9e1a940218246a133001c732838d071e393c7538cb9847632e2752c6b70f593a863898cb48fe3001c732822d0486090435087f11d4519662e285c70cb1233649f88cc997305741d290e2996b030c16244ad893a12b25e2c51b0c652de687b888091c324244704b7785a2220241cc51d107128ce2668500929f05744a6c051030d249e365869091a3133c0184845893a166c25548378e264262415c883214a0cf2413c1e90e51209611d80071cca0b6c17982dd05ea38ec73c8ea3019a43ea411c0071cca00cc02380431d3e393c2d3815d031d1fc60038e65008e00fc74f852d1c751cc6387872a8e5302ec09180e28b3317d42ee41d380b2169c0c741758e6e1a4203bc00706ea3992007c0770501001e73f81750506001c0e98e790462003c2cc8e9509163a742069137224516660ba800f03a639e41188007050639fc18983111d4638ec3888826801f20940e98e79046a003c38887131d463a9435a859904c6014c19487288b33003c33585991d2a0e6c74488450e611fa641b894e8b3339fc2458825001e19ac3328175055e3a8400382831cfe0cf4454882b0fc2249c371400f82ea20941578ea1001e1b0475281d31cf208c400382831cfe0ca474e8e43090a030c89b82c4859f1fa42e387f0801f166474a82cf0736003c74442cf82ea209473f8e9d090a074c73c8231000e0a0c167826f178a0ef474490d308122342398c1d31cf208c416783a70752393c75381570efa1cc44a6400f82ea20941578ea103a639e41188007074e0ea47278ea70efa1a5c4a6882311322464162800f0ce925360ba8825055e3a843ef869705060b3c49189450dce1e5c26b90fe928f254449348d1a26e0b0a45bc1e503c600c22ccce7f0916074c73c8231000e0b3c74e840d0b320b0a459c231081a120488348b180be00c2412c175050639bc74e83c31cfe12140e98e7904622094134888d1046001c898484780120b12417c957108d209673788b102ea209473781d31cf208c400382831cfe20bc00480bf04ce38ec4468311104620b474a482f82ea19ac0e98e790462001c88f48258cd605d40e98e790462001c1418e7f104a014c71d8827817e0b1488a8e9c904b19b40ba82bb0d5e074c7378e7904620a0c167823504c622cc4138e95073614a47448e4f105e055c0048824904f22cc0ba8e6f0cd6074c73c8231000e0a0c73f848b104e0b14004913504cd209e73f848b116608d40ba82bb0d5e098c73781d31cf208c414182cf1132226c41188271172223c2008267001220bc74483a30fba3a9a459ce6f11630f0c74e482f83a639bc73c8231000e05d414182cf0cd619b4162889b113a209c415888f116a0efc8758266905b2294890482586a243d413348219042004a0e9c1d31d391ca671d8007059e39fc721814f024628ca0e9c1750e520abc7378007050639fc24281d28e5305d415d8477864a1dda214c1e3085d0f1611783bf069d074e19e9133106504064468955114a0cea07fc8250025001e73f80070d6a3a8c1718e790cf20b6c11a82fb1c76033416c8e9d21b23a2420486b91d4e1abc750817505060b3c3ef8729090a0ef4880400785b605d414182cf1cfe08d40e98e9505ee0b7c17c8e3b1cf23a8c02980cd0e32098c16c84090a5a3a7c003849d078a3a9c1d683a31c9e3a24245823302ae10a473783231d3a390c1de834d116222cc45b8823104e20bc45288d1105a0d0c23b80ff0202004a214c23302ea0a0c16783bf069a22cc413888f10663a721e2c2db03a63a5473f82f91d460b7c73c82f71c7632dc0668719046a0b64204805304c605d414182cf19760f14411888d11621ca47448429084e0d6c74e88331cde09c401884a3107314bc3194833845e0f0c13482670d8e019475283271c851ca6119877d108a0d3a1e2ce7f0916033402981750506229407d811f0685001e0ba8283059e00040028007008a393c1d683a11d4e3a24351877d06a622c44598823104e251444787950fbe3a841578e6f077e099a0e9c2db1cfe08d42948e4f078a00140038033007a01141318e3b1d3e) (q (ReplayFast.packedGroup 6 0x255c46d488392ae220a47fc9571261214e4a18852906b254c41a48fd92b223f246ac95d11fd23064ae88c08a132354284490991aa2502483c8d51259238e46a88e29083242442048d3927e234a45fc93f117d19d64aa867490432554410490592aa24ea467c955119d213e4aa884e8ceb246433a4903923e19d2480c91b0ce91856483861491ff240c30a48fd920a18522dfc8ff0b7d23ae48085be906b23f42df450991d61422009c835002520a64148012a4271b0c136c22f04d948460ce81f98c9207e2907c5eb0cab190c32a520d804e0db22d4c5f50c8216a287fc64f21fd476e30291da92bf15c44af4e438ca2390a905c21f232d146602285189d4308c475050e38476438a893c3a3224d42be32790ae84c708d41314261846a098225ec49f09791e262c88788885b08e421641618b26058212ec23504b9097e11a825e84b708d412d4281846e0a0232fc64b0cbd1976325865c8cb7192c32d45b18b1a16c22d5c58d0b5516be2c685ae8aaf19342ab46618c96198226ac4a109a90b6611c82d88ab319342ac45558c9a15522adc64d0ab51576326855c901f193c40748138c9e204a1b6c23b06d90dbe11d836e86d708ec1b5436784760d9a1b4c23b06d1425e11d9096a157069c85542098ca20822101c651040508163288204840f194410348158c9e20528b5c7c922d5436611c90d881af08e406b45778bf615da851c6512145482636d82ce841719441055207899a1772902c1f70c261522901c50b0a6d480638187e6a3ff012405651fd8af613ea87fc7cd21fd47ee365870aa3f3193426585dca3ef1f0c8fac7eb0fde47ce3ce90faa3e3464c43b51ef8f8602da8f6c1cd03a205ec8ca51418ca245028f5c4ed0bb947a60d783d0a3cf1f0c3f748dd8e5a216642c88dca3cb1e2c167517b8c9645ea8f1c1a7039d47863e187eb0fde1e7c87d51df834642828cfc183233d4776324819703f145d631d816d22c142c62b091cc91cf08d48ba48d792a6239a2cfc58b02da458485c859e90e7235c439495f8ebe42c245ac9511169230e4af88c2a3b71f1c3f751d98fea11c48c350bf841a068c328811102a6080c048809d03ba42fa8c4c64b042a46228bfc64f0eb6203c2eb811522fd22663288898a163194485851d781ea00c2858c11b216147562c5859ea3a7192c32e865b23a3161c11051cf810604ea8e6c4c109d1440631d9100a39718143f551c9846a0ec28e3c7ef0d9a17728e2c1732201470e3e187eaa38305cc0f751bd876246f41d948318026242441851bf8d521a4284dc64908ea426a65dc64f197546f602b825ea297132c8a5485591ae2152476c95d11d946ee02480faa323192c1089190a367193c8d951b98b16178c0b987930c7616822d4c58d0b5138ee2c68e3aa36f1b7c2f680830982158c27451b5896214d28d9c75d102546c62e485db0fd546be3e286ed0fcd46b6088822a8217068c328820d040607440e6810b02f246528d5c16d03dd16b62c685aca35306140be8030a34f19440d781e1041546960ec843f02d607ba8d1c5d90bae0f428d0c50b0c65429643481f0879f05cc31d879322010f361e685db079d226e44d90a50675467e0d385f90399467630e861f085d447e328911ea337192c8c851498c3e185c8a45199814e42ea8cbc64b2311465604e80910061464e4ac88c2a32317fc32e47618ec246328c7c4c111f7257447d85bea31b1f243e68690a317192c2c185fb0cb523c64a188f0a313161c32f5187869242a22d6c1830b59460e8619182a30b16443195183885e10c41b09122a303033c018517f8aea156a8bec7c70fd545ee31f857d0cb545e62dd81baa2ef02040dd51758d5e0972850c651214145ce2f385670ca945c63a1833090ff235c43f486792a6219a8b7c7c50f821a424a4c9511291452e3ad85549023193c1028631102121d68a58874a2db1fec3fc8690a2d716443fc8788a1f3163487c51698b1a19042d651678b1a16b22d4c4af0b5145962458fb6a2c716342d44913922a244a8b0c1d9087a07ba8afc1ef22bb21ac432515b83ae065c73f81f8816f193c3ae8814816b02d400a80b6a1f71be487d51598f3e1e94348515782da44062c59100a2ab1aac3d95075869241d28a9c355085d45463a7914f8eaa1a428a6c6050399452e4ae890aa29306bc10251458c0a42628a0c1df0216080a89fc7c7227b180438187ee92b725744ad51398e061de2898c12103d944be3e381af22570d541e85129871206ea891c2d50d21447e0d790a0a23b1c0c3bb51198c9211940ed81f891eb23d44ac88e491ef254c47b5117873e0f424afc95912bd445647a895910c944263fe87c3220b193c408510391ea256443b51018b4223dc4a9886d03dd43fe364880ea1f71f0c32786ed0d221fec3a7880ea133069c0e64ea78b1a1e8c38e869090fb245443e4ea3a16a07ba435c95910d53a760d387cf07a13a260eb8beb1cff07bc73cc87512ba21a2737c7c31ccb1e9c727c5f70fd5390e0ef8204848b011c1224e3b8c8212bc2d546d78dae1b542ee4cbb8ffa22663e7881091231a5c3edc7db0dc5003e11b86d7001d1fc60038e65196e32ec73f87f105b60b7417a82f305e239e47518e3b1d2a08e438c90d9085a109441c488d8d421cb2415c2cd0d211fc603b8e7f1d3a001c7328299090a20ac3f840779046) (ReplayFast.packedGroup 6 0x4c36535881714c54c2e0cb8b52a61315cc32f5303859210c296dc57d0cbd46763c98ad29d53443c4534e3d9d5238f40968f1c89632f842588a9ea2e7114c1aa919c90cb21ac0f844b197ae12c410b821f10ca2bf28afc80b0e861dc25a2d15f037521964328a9b16922f5c2f29303032e075c5eb85e502da28dc5f28793179245cc8ee887910ce06ec0408b44a2e711cc9758bd4953717f48bd486590ca2f9c51ac7cf016d21969848be50bfa28d45f3419190ea4b520c5c1910032062a26cd0cf256112c657e8bd709622a7c54d8be309b22f3c96d8be302da18ec3e3913d17b245cc51b821310c945ce040893b0ace45ca432c16d0c762d240eb81972606124c3c58437059e07bc382886d16f6219c04281ba89b32f8c32387bf25b606640b6863b09b206ec03d83db07ca2f245bd8705059e0af41d4849289b3162c431886510ce23ec375890f097e475432a84a50abe13645ec93058c021c0c27c44b1953e2a6c57e863b02da4c145f189ad135e2f9c3e78cbb220a20545ea861d0c5a1fe43ad915103b22f6c98686550abe15845ec84b126154c3631d890d10d61bac0f691d501b6129439d8538a6171cec2985305a60a2f94984c3e9179d4c1e96c8bd4a60b47bc5f3530383ae4bc44ab53018b02053a97fc36106aa1eca97ec78b25f717f48be5131832e075c2f2816d0c7644542d088f311f2433c439913103ed498646a886897a707e488185a0968b15dc5ec4a358bca05b431d91090f8628d493087ea946b23cc8678a35169248445e74a35968a2f2c51a81d7032e07dc0818bd2a5f3014c07d52f781a600c297ac11b0ab94bce22991a706aa0f34191842aa5e310dc24952ef88de2562976c5730ebe1dda975c45309254ba62b68774a25306ec8948377082d45ce4869173121d4b9e3af92e58ada1562971d151101d4b862518632a5bf01ec27e52dd97c62f9c96dc81717c94b663ae90aea5af020c09c52d58c6e1952969c75b0aa91c0638082ce97a748445e992d18eca2052967d105102a470c3f787fb0ff24b3636486ab0d214b2e8b6880ea59317242e3912aa58f014c13152c584de0ada961c27105694b068678bdca57f1ac495ec7170d214aee13782ba9207240c47084a88ec71f3c3b19262a4cf040c933854a8e131c243f752b985aa10c295bc10303ed498e8b6910497bb076c9314a9b95362a642f58bdc953717942ef8a9aa56b238c44552b38bfe45ea958c1d721354abe0eb81f8a55b13542ee52ab8d061eb2954c50f0a714a9e3c087aca54b069405852a3819203ea950c7fd101d4a7e0d381d08997132c2aa529d83ae07ba94dc097034a43aa94cc75b101d4a5e302928f0bb6073294ac62f0a6d4a4e02a86b709794a4608181faa51f1814946c7050fdd4a2e25e86b30a6d4a261059287822e0464018528590ea1952941c0a503954a063e1880ea4ff02940e8527d8bae203a93dc3610f1149e62e285d9039d14262848012a4ef1c043485275815642f2863c3af218e0ee2939c5db03a149c60d181d0a4db49b42d0526fa3aa49b6375926b921a1952934c2510061484623781db2421499e30981f6a27717cc89d526580d60ada2fdc5fb0b061982862c63f2189498e23991dca4c31e2c2d0525f832e040c0dd8867247949762ed8204a4b71c1416752598982040c92c923ca22b44542d0525991ae13a28bcc8d709cd13ae27584e90b3645e292bc62d0a71495613b87d10db1494e07e820aa4a3019c057524f815e49360108186a4971ff48825249a14600c2923c05101f516fe2df88e909d1491628887510aa9490e0f0820aa4831a0c3d5523f8eca1562914c1ab245148f643c88ef216d48ee8c6880ea473143c29952378982152291ac6e312022492919c6b10fd943262868632836306c48645231832e075c0fb522f87520af2916c1a9006148ae317855ca4530d5c0b051738dd6235c43385a103761e2c2dd91728f6b142c2aa47af8f6a19ec3d752278bfa198274fce9f212948963098548a44706a40b048f591ea139a910c8311205487e3e79104a22b44540dd521d84de0cca90dc26f07a9486631e85f30cb5485e3ee85a0a42b016c35d8262a4130e8415783d2a40b18e490751ed86aa0f328f0c5d70fdd471613783cca2e74824274515b8bae1fb28abc5150c65452e31f865aa27718f432e512d8096013c2d5510d80da1772883c4b722c543c635886b30fce175c27c50db80ae16ba864c1ab006143061bc912c9d4f1e7475350b78c8a481265ac5f923d92fde30291e092bb18ec8e249598c92456a4abc63b22ad21761bc885c92ab08dc87849538462441a4a8c6512181250e32190b692830bbc426493f8ae2452a49dc64322e509163538244926308bc65a492d8d3e12b248fc3f917ed246e1ce90da846708cc8864919852e432248ac231227507ee32481fa84cf08bc133435184660d421a7c233069d0d4e1198352869b08cc1a6426b845e09aa134c22f04d10b1611882c4858308c416042c784620b1a161c231058512a624e84a8895712742554243845a090a124c22d0491152632285488b43162c2d0459d8b1616720fbc64903ed07f632481fc9017191c405454d8c8a15322a3c6450a8d152e322854a848f08b41234241845a0902438c91510e120a64a88828907f254441f48bd92a222f2480c957120103fe4ab80fe91b7)))) (q (q (ReplayFast.packedGroup 6 0x333c066864d0c9e24f46208b9d148a35cc38789051a9a0c8c67981030a8234b466c8a4c920b19343288904948b19343278c41064e0c9467981031a5a29340a282b4927b35bc6ae8ccf0c9a174c32785d527e224f46b98327064a35846798d4d08de1204032826705a2229419d810307aa309249ec0cd0c9a19443878a451a9a24163638747127a24148a188a504d60cfc02f8065023e04746794a458c9a193c191826f1ac233cc2378c251a5a040c2a08a4519b305246b34a2784964fc41258cd9060e289c9f685d10ba617542e1847319bd289e66c830706124f8c12582c927e6289c9fe864f173a194459a85d30baa338423a83d117112e5e23a8b88944f1934328814b144e2e5c66380d327cd4fce31086170a6d33669f98cd90e7e0c7a66cccd927e64f8c310864b0ca2185c22c8313044e052c29b4cd9a7c6192c2ea86510b86336422c83a727fd33669f98cd3049618943118cdd27f60e842198cd9081e2e6a9fdcc910baa170c9fd53ff839e08929fecc910baa170c1d093fb9992073c0dc8a90a7f3242c96a53f38622092c9f893f327ed4fd69fa87eea7ef192c5de53f58fd61bb48ac53f39036124c5d353b38f4e4eca9f8c64f17854b562ef92d4a7df1d4c39253ed8ca22cfa5cbc64d0ca22cd40818b96a7d703dc11353e9920e225a9f3c06702394f9607b82229d533aa419d53e385b6332c1838315062234cc6a38d3d1a6e122c388833d114a229c87b88ff0586103c69d83a31a924f8634e872aa7bf1c4c1b882db0c9a192c2ea86510b864f3405f811f024604b4162822719de326444e80670e46047400b93dd1a5a0e9c12581cd01594f7601f8240a7b718143f753d987120e348064dc7a7b2371c1508d54a7b30a641538d6aa7af180430280b2a7ab06fc98e53d3807242529e8d0dd0e594f3605f93cca79f00fc84a53cd8e264f2e19f8ea99d520b12899c06522654f2619f90d501cd44ce361833f226609aa9e3c6630cd61cb29e2c8e310854f0e05f82c4a78313042b08548a66f084c99b53bf8236469a9dec5db22094eee3c1836a9ff70e341bb8fe49eef4eec7bb838d1ff54eee1ba83771e9d4ee61c683771ff91d5e03481bf276113463ab84d10aa94ede320850b0ada1cec25b8530a76b13cc356804f09794ece302818322d148ce354923281a3056c068803090eb16cc2dd865510ea07e29c8cef31fce0c0483243c58efa0f1281dc145029614ca7efc309270539c67388fd30526399a738c287053e39c2735c01b005203ea145c28b053a0a441548e5c85173f7c151828b1cd53f7e9c88e609df73bec825900705ba418a77dcefb05be0bc47ef4efb9fde0b9481d4ed99db2401c78682f320c53b669d98efb05e23b629d9c2fd05ee3fba9d8c04b01654ebe1dc815d06dd4eb600a802103114eae14582911fcd421e0e180aca0bb4174843900f05f24002843c2f105ea421a82ecfe920d60bfc82e53a98d6a097a936c5df24d94e9e42a8916a74b083c10241918bbe06429d1c43f12b94e862b5865aa73f1ae412e539d9d8a0b94761539b80a6096a432c86510ed4e6694281f6a72f033c9235395a16a07c2935c86b24d5405e7f1901705c63fd29c9cedd202e0bec7fa5391852e3f327eccfd92722416416e8ffca7230b8c1748fe4a71f009c0c74fd9a08a40cc17a8fd8a71b033c9ab80faa7174e2c7ff83911e914e2e1c7838d1ef54e1e9c38ed305ba3bc29c4c5e3079d4e1e17382e11fc94e16772903305e63f629c1c6b504b907ce028818e83d707ac30581f2a703152c304c6090ca94dfe40988150f9a45b29bec7790aa21dc29bdc0570b614de602b805b0b554dde3ad85750eed4dd62579328a6a315b49a853738ac248129b8c6f10eb21dda9b7c87b11e221e43248103098220d43068548a6db1e0c9b5c6b10f594da62f9863d26c3458c9b09166a6cf19042d8536583c2088a9b1d16722c605749b0c059030d4d7e2c287070a014d76378935b84e61b629acc75d102a204c2e387cd0c3a16ac8b386b722d9156e2ad85590bb218bc1054e3b8bea38ea9abc05100aa16aa9aad18d1029043e086810f00614d4e04f809300614c4e0299312a6a31d6c28587770aaa1bc437e85d725951d86882876110254d3e2b8875b0eed4d36372890711154d2e3838776a693078410353478b92176427f534585ea3f729a1c6ab0ef14ca605493289e874d0c7a1838106fa3e5a9a1cf411f860e4c7ca5341a3e2105a99fc1dd0352081295ad2b50951488e0ee9222a67b1cfc3bc533b908224aa99cc2c908554c2e0cc930aa45b06b491653378222081a8cbc63f232d4cd62f185ed15914cc608882088cbb4cc432e93338b8e172440853318c3e187492e9104a31f19148c7532f8eba1dc296dc63f25b516fe32284c10b7d4cb60eb91dc9e873d0c1bd8f3aa4bf130492f532b9dfe0b9c81f53298e0e161427e53279892205c6225321a6424ca4993903505fa3b8a994c2dd05e60bc4773532785ca0b9c7795321a6423f9c76882eb1fad4c869908ecf05ee3f6a992c2dd05ea0bc4826532385ca0ba4832532185c20b7c76a531f85ba0bcc777531d82b206ca98dd0691dfe0bac81f531980ae4c5e35c8262a4bf020492f53158d9a1b2c2ee4acb8c6e16822f0c5df0bca178456553138d6a0c5413141138226080a988cc8d08ea2dca987c7931479) (ReplayFast.packedGroup 6 0xf42185c64b0ca2089a05cc30b0172092c11a80050006036c312862315d610cc1d0835b105a34f42458d36905b1894310864b0baa19442e18225044e06d40e7811f02860364427882c95d70b2405c4a27a1ce038a185c0b9000a1894311830b07460b24219430b8496192c5d185c30c9e2ea42e9830a8173092c05c8ba68617205c3f58ba48173001412580b9061610f44d5c4911b6d24160a1919505960362427c64b062f206c5de430b8c9e192c575881b15e102e6125864f0c962e6440d8b9c800b000c16d85d30c9e1754328845908ae0014125830506260e6c5d383d10172289c2328467168102e66dd8d9f1c160c2c05f87112795001605c8d6101723554248845908ae02e40028d550006036c5d383171aa20c749ef8d730ece0ca415b431785b6194418682cb06460c9c6b78d4d1ae61c3c363833d120a22a48a18269021311d42388b58800b000c05c89ab19e602ec22c82db06e2355418b8d6b0002001401e8d0709220eac1ce833b1aee356445488a50efa22d4427835106a604242378d609357116412583a927ee2e9c2e185d3103a1fac5e0482d8c9e17542e18a31152626ac8ca81ce862f02e422c800305b633cc6aa80bb1ad64f2205cc82d01720b6c0018459062e01ec1b893dd110219a432585d50ca2170c6ca8dbb19d64ffc69b482d81720dc416d800327ba22244208881109e0b4401f845708b20c5c4168dcf115635f459a832319f12cd6325865100c2048404381b5044a34da455c063122920b66dd864f064e0c9467c8d7d017601840908109166a11d4234848188de30da05cc37105b6000c9ee8883114e116432686511156120441680b9067e047c9f38d6a89031204620c64b0ca2047c1138c98905b000c06d823d105a1c9c22c82db063a22ac1658c409ad7192c328811f0246089c6774c4186e24f7444490e7007e1934325865101ce047c091822727ce33ba455c00308b200fc1b882db27ba2224873882d1ad622041688d951156002405d8cf9064e0c8c6208dce9ad71c9c11e8d2f81b60afc18e4d23882a0ef41a7482d80060c5c41680bf06e20b6c9ee888921ce00fc22c88ab9156039a675c37107560e746e98db3082a0ef43be834e9157192c328811f044e34da446c3c304d120b66e5830d1b29120644188a705b60cfa18bc37105b6000c9ee8883114e116488982db27ba220c4538d6a8617192c3288d2e80070b6c1b8848100061164691882d062e0c2c6758dbb1c160b6c18b88ab1106229c44589390616368c388888c9b47192c3288dbc99d70dc46d18cea9b7b0cfc08f82271a65368e1b88da3115708b412282410486010c34d86a51155368e44188a7222533ae6528dcb1b2a20dc350871119f2090c5bc8da2905b0b6c66b882d1106229c6754da381860b12691cd2319ae348c24082db00060c5c1858dcb1b2a1c44350837100724f441204d2386e2120416d80390482220c453800308b233ac6918d6b8c96194419f8d2f823e089c6a04d2386e200e41208883114e22041688d230c9a192c328811f024e089c67780c9023a017c0388d2f0786099a691c489067533ae16d833f0c96194408f822719953396031826c99b3193c3258819199320746454c91891e37b241bc64d0ca2032466c400385b6120441b8c9106e2000c6648ce491571a844554ce585b6120441b8c9106e2000c19e883708fa122c3258651044e34f2671c70f1119338638982c499b304f49f34cc9823e0cfa660c69b0d824d34121430f8d821b92001c22d05b622a4452872321ee09141208243000600e402186650d361a9435088ab061e0b142968da2915722ac70e4c91906e120416d8c90905b09044168242992333741b88cd9105a3304120482d8d4a33ac34d8ce50d4e338c01c8043192220b46644cd999ba0dc41218cc19106229c8904837906e36ea620c9151af92e5e0328914966f01ac0184a4580ca099a41bc83709020b6c1b88cd7061e372c350824311020b445228d7d07862cd613482670d8e01946e7832719f1291616d8371061e372c3508243111624e41928dcf05b61cc2513c64f0ca22cd45cb8b9c906f120451382db19ae36dc18d8d95081a291444082d121ee20dc6e782c3058219ac00480c304d633e41948d7c948b08b42e885d30baa170c122852d1b7922ae6608d231c4e3854416c5a7276912065138ccf090222ac5228d731aaa35443b38d6f0e220b6c327865106361164248833d115222948a190f705860b1400480c319e60ca46b0882d1a9a2d942378266949b450c1354a458e8619343288331065a03240388a45023924f689a8268922b1b1c13548ab9156289c5268cce9157289c3258651122a24f40da8d6b05b60dc423e88ab1aa924565138b37122930963898ea891571f844558406966f08646964a4d8c9619449f28d2c922b289c48a8cce927b089c69649158c9619449f58d2c91570cf445f88aa905b358424285d30baa194419e88a521ee24542398471166e486c5a84481944e333c16d830b061e35746b78d55127a12046a683251ae620246b04481949a33cc6b08481105a198c33590d6949b03343268651064e35846b984810d8e0cf4454914304d6017c031811d027a3272416c06504d60b444164a45827e34b249eca27199e3554187830b05b60b2449e864f0ca235746b0848109262d9249ecd551ade)) (q (ReplayFast.packedGroup 6 0x4b044794d378c06127c250870721392f4e31d8bd29a6711cc9484d158aea340e25184a125a533a624f84a12609332e31b939525a9316e0ec8956988317dc2d54c1d8c0a163c25087c7034e177260ac43f03b207ba609d205216a46920c8c19103f12f4e0b981d717a52f46486893a974311145d04ba9835e0f525d0c1730c763a225cec60523852d0e1e6827504ee22dc861842e968318f42d54b218dea49da4abc5e512ad1c6e364871b0d2129ee2fe87c3259d27760938b4093a32f445a18473179517462e889d11b360bc46a849d185be35322e8cdb71aaa0b946ca430b964236da114c493013d042668a810905e20bfc6e541099aaa0be46b7409f96a2000c5eb8a7b194a027c60a8d7d028a2b6a04fc00316a22f5c53d864b0ca2027c1138d7c813f000c5a88bd714f63294084809f0c962e8c3268ba10c9e2ea42e885c3045227742b08b9f19d2029c28088170e062e92114c00316a22f5c53d8ca5029235f2084c00316a22f5c53d8ca5045236dc6aa82e505fe36540848dca8453000c5a88bd714f632941148d5d05be0be46a881091add08a60018b5117ae29ec65282f105ba34546cd8109973a436204fc00316a22f5c53d8d7d00062d445eb8a7b0212027c1148c1d0baa170c18581d08453192c32882291af904260848c12813f2d440018bd714f6027c6658c4104760d6c077803118b60af438289d099d3192c3288ce8813f192c2ea86510b86014404f81cf19d308946be4ccb94f6024c9614c5b828a35f260aca7b00062d445eb830b1af9304e6b08ded05e236ea4eecd6b1acd2746327864b13a1274e3ac87530d2127464ee89d1102e274a53dcd9f14f6305460e8c129883000c5a88ce917ad30561d685d30b86310253dc00316a22f5c6658a7b074233a253dcd3700062d445eb8d3d05f2351c665852d1a86185c2e185ab14f60e8c6744a7b96a2170c2ea81cd14f6340c0018bd71a6e34f416f8d3319960be46a390d90c9e0ecc6a483550b36350462d8475182933a63128623085e174c2ea83d1021236ec6748dec9b3f000c5a88bd71b3e097c0298057009a304c665cd371a7a0bdc6654d9f8ba6170c35c8c4096af2d5c5e14d878e4a1a426becd371a7a0bc46964919845e24626b9c06b015935ae6e182f11be5353616e8d5c9a2b37fc6db82f51ab9341e02993a899d30be416f8ce899df1abc675c05304bd33a670590d91b3d337e66f8cd305d233a266fc2e7060236aa66ecccf1aa20bbc6b74cb196f24f72656c77d06a532966528cd719ba0bc46674ca5994a355417b8d5c994b0bcc17e8db6993b2f8c40d8be69863076c8ee4c1d8c96194411380a5044930363578c0c9827192c2ea86510b864ffa606c2b316cb013412f4b618562341a5a8c487092236ea59ac2e127992c86656829b1ab92c7e3698280904f00f44134adb95b6355414f8ca495b70a9414c8c9c939f13d405849aba64e311a4a0c81716e5000e4a0849300052416505881713f102e6311862127dd000e00180b91a81001658f8b21102e2c92001cc131282000c24689aa8007000c05c8adb05062cd4002828d054a3532002c0030ba617545a8823b06ae0f5414c82a504f23584658800507460e8448293b5139e383c68a859b1c092d462e985d50b860f4c11b827916c2073c0bc8b5096c317542e983d304f208dc31281c324522d464ed8904966b02e46dd4adb9b760a9c7034ac78d9e0a0255cc06b00ce0cba05cc9410c4a188c9818941017219445b18ab908e630d2482c6250c42192c2ea86510b8608941138905039e05fc01882cb021a03b406c49058c4a18844824ab98c9e3192482c1451209250600185d30c9e175430b85c308b2115c4a08109166a2d441e8839f073a459c0e68a7b15722c9462d8b65158d29ee3288adb16c22d9453d4ab988e62c4c6188ab916cb05b46814b51821218842e9864b0baa194430b85c316a12cd608486210ba6192c2ea86510c2e170c59a8b51844a0f441cd839f073a371c8b381cf276a40ec1134b35891234da240c10319dd04263278651166a2d44084848116c92d4659a864f0ca22d4460e8473181931063f58c40928317442e985d50b8633ac6b0830506260ea41888d9f1c16383c66f869d128133ae67580029a9b361c6588d078d9e33e6035828099e71c441624ceb853236ea66cc8d7239932665978b31102e2cb2648d30d14cd3106327864b18823364646881b190d3106327864b18ca317c40b8c62986f30b46148817185d304e325865104492e76312862322a52d7e6ae8db7050a360a5acc04b0161289e01e81e9144d2d5e5e08817177920b6069882c969f04845a0c061010d25864b0880a95d707a457740058c2e170c1d083a322cd000e0018005092520b6326865106460ad40a193e68007001400180b91059213e5bb8b96905b2bac00140b9890a11fc6db4003974e20b405c80050006036c16d83710c96194418c82c90596213c1858225047617542e180a5039e0ad40ae817f04de09c41b7868b0061213e32686511a5a34dc9ee8883114e0cec08f812d1ad64f9c620482d905a2e9c416864b18be20b43278c65105a205c63185d30b864a32416c0050c4a188c416842f109e2cd63288b3508da11ac2338b4e966b193c3288b35182611945ab4b358c9e1944231846916bd2bae002884f992236ea416c5d30baa) (q (ReplayFast.packedGroup 6 0x24ec260890b0c1223b485b54af8d721ecaa56c2fb1da952ae3e287ee945728ac0408baaa9531abca53c05704c5529613982baa9471ac43d95433a62e50cc13154a185920c7a795c70505793abe757812d1e55527e2c9859106d552763b2850aa36b15ec8da46758cea1e52a4dc2d301b1526659082bca92f1f1c38292c10fd952562fb9168a9271c0c27e5225821e053a2ddc8ed219e040c0fe81fb0b7648925f4c6ad0ee52a965f48aa507ba2abaa47c6fb291d09fe137810f056a0f3415d832b06c21abc13f5491915e0cfaa47c6ef0d214b862c792e0a91b1cfc29b548b83860aeaa44c565189546de2c887b08dbf1b7c04191b709d2315c981c4bf25a515be11d93028ab30acc3bc450b822a15bc2858558a90f142c2b68536a90b0cdc19c8b7aa907139c03d81ce8f6b1d7c3da52e58a164b928d0c64d2341520625c85aaa1e3142c87852e78a164b9aa3fd29d0e761dc2a3ec81715b151ee13982b6a8f3149c28e8554a8ef09ec199547591b62492933c1030ad3499c2dd854c8997142c2b484caa8e701ec8f1460990f6433c478890b0c1215228c2c69121864612305c60b0ca94e0643d90cf11e2242c9c0453d8a7a23f2969c50b0ada4b4aa38c5790a0151be285893ea8db15d4969546b82921de2a34c8e9239946062e781a5230145ae8b59150a4e7171c939546788822f5aa32c16d0b41518e00d802d030d5186263922096fb2df454383f315492df61fa83fd16f9517e01c86a1048d517602b818ea8b71a84121545985760ad437e8262a8af1aec25e54559212225aa29c05704b551461f783f907f62a020b0c17902c112d630181810969513e2c087748cb30d5432c544d851e22aa23fc47f090a3ed288cd0cf2231512e6cd8fc4a85b08ec11c842a922315eca1648e991d22442a24c73f0641511e0388280a88b1acc3589162a88701440c45441a3da2e9aa1fc0a502a910b638c842ca87b15ec2578532a3e347c420c543b80ce00c2a1cc197033a2ada0b0c1e302c14a2e94585328ceb19d44a254378b0214d2a1ac7a9286712dc2d854318b020542a17c69b049129be537824b14d94ce6435927d81c207c232cc457267112d625a912d26ae4de402e45738cb21d6c2b9861b0c3a49f42aa4095895e17d4468809509f550b607b8154a85712dc6b55179a2f2243aa14c6910e6a143416a8724a54f1ebc316861d254e12dc3588530a84f111458b4ea58b563a948b3542585920c722f1c5e30f26075c0b9844522012a8e1f183ef07f62a8aa11c3e307f62adaa10c3f907de2e1aa0fcc050f2631f2a0ec5732431506e2e6880ea833095c18d48d1894223425f4c3f507d22fa2428c851027147b613791ec907b20bc41e530984de0ad232cc75b0ae64c2432c865aa82f1f3c40754158eba0cbaa09c3b90d6236eaa08c2710571503e4188894a81b02a4280540b8cfe1a343d6540980a64e92955c6772555501e33e868b0f59501636b8280a8070f541e687cb06d928465458083142150061fa83e917d94ffe02b8260a7fb015c9d453afa75e0ec29fdc6a905794fde0ae836c8fa71dfc3d686770fa54fce38c82d8a7e308d411c8318a7df170c2d553ed84960c829f5c6b504c14f9e2e385c907a14f963c08802a7c7019c05644118822112a0d5c3cd07aa06ac1b653df832e4ada9dcd3b91ea20dd47bc53d98f9e20529eac5c30c654f36137832aa7971e0c98253c38d621acc2d844cf899e14029d4c6b504c54e9635c8260a4771d6c91d4b9980fe2e629d0c6c112394d3e3af81150ab14d36164832ca47724fc9a7862d0a221bec91d5265a4ca0af29a3cc7117ba30ea99ad19d15594c9e38392baa6470954190453b8b8e14ea932d265015d4c6612592c4a1e315c4878530d80d602c2982c6b90f594c0e11a83ae84ff0b54169827ea583171c2e4921aa53b1bc437e916ca5233fc4705903ca4ef2fd43c98c58a4df0b6433c826281e712842c785dc81db03b4079803082c30d6c0b05017a02e49bc17a82dd20a549be83982e9207d49b677f859b1d6948a633c86810e1505860d081609fd7417c7f582ff20d945962e085cf0399454e75f8eb105ea3ad289ac23b046e0f4a899d05f20d2166c7b44985899e01e24c1c067009202c2047c983130a00c2046c08d0002023a878c75f0995435e3e781a7243526461dc83af0f060dba4c7c98f132200c285dc99b133a00c285ac7cf0f920daa588c46708c62c4284ec1af0411330614e8cc0a10f0a44899503b8d5243c2738c2e12785389e02590869c3b116424943c586f20f1270ac63724d9383e1c893d89c170b749914e078c724a726cfc64f1b3d381631f93a09bff068c9d24df380d24f526f6c5f12669374e0d78204927f193c49f4245845a0912496c0411259246e11d891a91e705bc2f586370b4223cc86791dc9b9f177c31b926e9b7b068c6de4b418be62d0232ec2170cb9372e1d693189b8f0d1c20d82bf063e0e6c18e4b4386aa094c1288b429b87087489d4dbd841e42822ccc58d0b31151e2b084c10a8d36ee1dc83af0f061eaa6d5c20d034607448a091949b47276c40e8a029b3f163c25086050f8617726cdc47f22c935f62c085329ad717cc31e91629acf116424d4d4d8f864f6a6a4c49f0d1619f42fc85ab22c6060c3d64d47a7160dd47aa428b851639c26a1d3472175350638282ba9a7b) (ReplayFast.packedGroup 6 0x1c2630087c70e114dee02d937a9133374c3188898ab0b044484e55838346490aac0c63b02da119421e8958aaff02042b18136aafb13042b1854c90f74e9c43d557b8e0647926bdcdb1077e35eaabcc16d23a955de0f08632aaeb058cab954658c765192ab9c7a7292955c631d816d03d94986323863b0b1607648ba87f524c146a68d49166aadf433c95746618c0a042a10dc21b0cc1473e19a91ce814302840e7556d8f4e16b2ab5c07b21d54b3e30292ceaad302940e7534982224d22a1ec1a1229912d63c08632812b55a4317861f0af638eca1e84b502b653840778095235155a6317861f0af612cc07a8532aacf180428053ff8d724ffaab2c23b046e0f32a6dc69929b5558e0f087fd08615586336826caabf0b4487b90d10cd624c2876d0ed04d5557632084af0a61556e8d6876eaab3046c407862d0c6215742ec820aaaaf1f1c30291db0fd61aaca6650f581ae1c6487a82d8aaab04840dd4c0f88d21194607555386ea4212aa6d54d1699554611d82390869553e0d18202aa9b2dcc3c98b6eaa973b1c0908e56aa930694886554785de3f5a987ca67261e298293bd27718c5551611b8239065d46060d09180aa871f1c94755418f8e39927edc58b22ea23ae43988ea9c173f6c9928e0b20693f6e7f3900905c63f6aa9fc5e5032e538c1c58bd290cb4ac40708864aa7b4ac473c91c0aa7700641b74ff786f20e3c7fb5539a7b61aac5ce4091834e073c1ea8091014e53a288cc5b5223221a28e0c63b238154de22286391d1154d63b591ac8fb317b42b188d70fb247322dfc5f10fc216faa99c7c707a154c68a290ab0096063aa33c7c7034e0f44302917d23b61aac97f40d1841e068c6ff80d10411512e8648690a2571f1c89551ada1f61fe494051798b9e17040e750778e761a42806c5e7098215848bc86549fff1aa41674f7b84ae1d0418e8da381e203e40184d87835e314e10291ad0415240e24e890288ff11fca254ac9887a519a52cc7c3102928ae29685b09423163c2c886270c52361a42dc85b1456021403f8a5890b72844564484f8d5a12f2330c5ff0cc113ce2cd884510b61e5a1ccc73f0a690e5e007828100ea17721cacda313f10e4e27988d08707213c1234381989a158c629437f803e005c058437d9f6a0a147d1437b86fa0e041c1839506f63dea1bec37f06fa40341c28ff686fb0df41cb8ffe86ff3d247a5837f1ea90e0e1c08f7307063e1a1c0c39907260e0483b547da8fa2b5aa97c15702ed54b63be83508d4b1a941cc8043048d54ae00b82cb04bd54a634d824699cb0efc6725527850e091aa92c897114609ac00482c4aa4718c4105552188da2562468c6ad0e15026630188d10062026427d551f82c62b2aa8ec1dd040548e610e919a896b029c3018641095e38ec2bd84b509f605ec46880ef24714a960e692a503951e661888cee8827055c2cd877d02ee104c3cc44cd899a13faa8dc3a5212d546635587e30f59545e10c8498922308640538910aa2b08d44bfc237056925f64bf897d08de25eaa76c1d712854e660eb85e90c724e62935c5e90c7249ac70354eba9d653b2a89c1e1249642bc2ed832704153396168866919ca19b41a853c58d32138c04693c509515446160911104d1543e9f5831f04b55186262946081a320442e381d1039a019c02580d0aa1b0134130c6af04c1542e1078498aa134a0c05285290569541e2c9858d031d541640b8c0aaa071f7471055018f060da2a7fc75f06614ffe1d693fea95b018401a812101114e4634c89190952236c44751b9825a396269ed1b902e623e443981ea96874e44a5645ad8bf216b216bc5e50c761f7469e946484eb2d0c1aa842b079a0ebc1d8827704ea46a43d487a105ae1a42446c28d111953f639082d8a9f753ec7ff838720ed53ee1b98375201953e62af8190a9ef17e43208ea4a9eb1ecc62087aca9e70e6c182841d29ba0db4013926ea9e300f40f480e2a79f0a749e754ef80ca09aaa76cf93054e3e6a9c8d4ed27220bc41798f0ea72353b477e82fd272153b617f830105ea3bcaa56d4ed295a3b441819390a95b0be4a5654ed9fe23b6c17b9008a9d70a641508fbca9d31b5c95654e788fa2a8c55a54e593a61dc2a71c16b12b153860ad81868b6f16342c887b28a8716dc2a188fca9bf1d7c28541fd921607f2a6ec019002e107418282d90d0e0db2a6dc4e30951536618493a8a74707649d154d78b0e489a085c10b03ba36aa9c6c7c3251d4e060b68958a5af069c3e391348dff1bfc379916c8c17316440d8c8483fb07f40fd85b50c15499e47690cf24cd23c61cf87b290f70ce496b45b390f64e0447885b30a9915a608190cf11da20543a18568a20f1e8c2fb9106a077180481d4acb8bbe2b2a93dc7cb24f5260e09e898289d717bc27550c1808243025a1c23516854dbe2c6938ca22b158c9b74d338bca445243ad1b30eba02dc3fd87750e764632304c47303b6040c2b28d3310ea1822a6ac7770a3e1dc2a64c5e70ace040ca6454d38ea64562a68c50d0e49533e1d194cd8f061eca8f0c5c523c14fe62b294c327f1532e3fe9280a993130430454c78df21fb2a62d3b5009e12f435b87eca98715942dd54c18e7e52fe2bc8536a97b158463954bb82de3852a5ccc51103631c2a5bc3db183552d663194b390363232a58c73b0ef142de2b281030bce))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7a8c5cbe1135a26bc49287c30bee47d289dcbc9179e26b44d780d107b62a7a877cbcf17c226b44d790ef2276060c9ac513b97c22f3c87785f9135a26bc5e491f707ba2f92877d30717c62a7c57e863917c2484443b886b234a2f24868ce6f07d22f9283ac7c906d13f0610c927e9f771d3c3924fb98df652c27d9c5ab1f631e9c0c34fad8f86180437f87ee9f5716043bb4fa783ee242c2da8654978f1f0c8d693da95e71f0c967463d8bf6462c31e84b091b32f1c46c8af29f4b46cc05b863124b93e8643e9210840f082410385db0c6244127cfc02b005e079c9704f91a3b2076421f88c510e2470279ec6830e152f1e0b58bc69e3b15f490c4f1b97ce20645f24ec58c764e025e3c16d178d395623190749a8744ec8e892189253158c04085be924b2f8c40e8be491b305bc0b58af88f2f05aca9b46e180c2138c044933b0dd113ce1bc952c88271a6426e84a928ea1b82045d5a70f2e0b8c0458f9287971f8437441c78d860a54877408b838e1e5c171808b1f7105de029958f074e3952045cd430f2e0bbc17182db0d76016c870852904c6563c141837107363b1c7e08f3f1f66055c2908fbb07963ef415982af1cae3e840dc803719ca018c41d8857011605dc26b859528ad0f2e0ab877d0d3a0a0c3ef83cb1cae0ab47d086c3077e1b8c1a890f312490f2e3ef84e503721ba449189290cd222fc6568407081223620e3c79705c6569c7c981c70f2e0b8c7de83cb1a861e5c17782e30e4e562c16d86af0a5200ec34f8053258e563c1b8839b1e7e3f047d981b908250f2e0e3879705c60f2c72b82db181a3ef21e5d5a70f2e0b8c7c941c79a8612943cb82ef05c6569c16d83cb09ae138c26e84f31f26015c6e583a71d8e395c7dd814701f6149400f8027015e063c0e391629cab03ec2928027031e061c421c5f922c513ce3cb82e31e7e1e5c17195a71f260f2c2718d430d3e1e5c17782e30e4e13ccacb8fc11d8e395c46487df05060ab47d086c30a32238449586e289e7350c3cb82e307523f046a1839b0b36011434f879705c656a47d943cb9a861e5c17782e32b4e0b6c1e58f931d8e014c464958f06e20e9c7e08f3f0fbe13ca372c57909f10f2e6a187972b4e0f2c019803b05061a7c17782e305b63e4c72b958f055a39547e08fa10fbe1b0c9f490d08797350c3cb82ef05c6569c16d86e50cda1b0c7c98ec71f42014c156958f1cae3f04421837107220de49638f3f1f6619ec0ae90970796063c0c385f903a11b9634f86e5124a236c25446e585061b9272ac2db1f263b1c78e804d2b611b9634f86e49a871e5c17182ed1f6913ce022869f108a13cc470866d12561b82421c7df0d3e0aac3ca86930dd11e5e7cf8fab0d3e1e5c26b95a71f221c9c16d8fa51d8a3ec478d884304b6097402b804d0d5e3cf472a8d431f5a0e4415581b915013b1616d95970d72210c12f80531d893e9678d95a71f223e7c7d5869f0f2e135c42182830e4e0b6cac6958b00a6563c7d892c70d5e3eb43ef86e9124a236c4228f3d0fd2395405585a90315211602288449087210c1d380451e793e7e3cb84d72b4e3e4416d86bb00b64384131828306e24dec72a8c0d055a3eb47d28f9f0d2a1b0c17c86e51f52248cac7839b05a219a47d88fa70efa140a9bdd5a71f22016c16d937b1f62563c78d537bab4e3e4402d82db0d764384141879709ae1c9c9bd8f9f055e56347d28fad2b160be43ef8fa90dd214a44958f3d108200dc0dc959ea6f7569c7c8805b05b61aec131837121c20a0c3cb84d700c64dec79e80370372022c41d8ce51f4e0e6c78d4ce582ae33929bdd5a71f220b6c35d85291e373ea417c8fa495130b444a24843874e0ea479e8fb110862112430c64126f5210e1d48fb10b360e6c42e8fa68f2f3c6c72a95a71f221c9c16d958d1f4a562c17c80531f521e5c3cc90e104b63eb47d583a709c60aa479e81cb03722a223cbc2db2b4e3e44393958d2b16014c7d282f91f52563c7d88f1b1caa0a0c3cb85290d5e1aec7d68fab09c61fa4470892b10bd1fa601d94da8f2f0a0c16d95a71f221c9cac6958b00a63e9417c8fa92b1e3ec434e8f1b1caa3cf401b88431f56515c295859528660dc41cd8fa702ae1df40dc817710ae218467287e91f3e1e5c1579594908700dc14182db2b4e3e44393958d2b16014c7d282f91f52563c7d8869d0b3656bc471884303722174acf8fa709c60e6c7d686af258d56be01b82db2b4e3e44393958d2b16014c7d282f91f52563c7d8869d108a138c7d686af04c60dc41cd81b908263e9a78dd5a71f221c9c16d804d181a3eb434a958d1f4a562c17c8fa92b1e3ec4ad78283055a3e7c36187df0dc6248c16894ef1e3656c609e92a2ab5f0b6c026958f1f62438412d8fab07360e9c7d38f3d2b5b0114ad5c59b2b53217428c55a785ea0ba47d255a5815e568e00f80faab430eec1b74cad82ae32b2acfc08b011a018408f92a31e35565e16d86b9258e5634ac54ec5ab2e3b2476282ed1d9543b636190ecab3b166c020885d1259566eacd8f9105fa3ea2acdc2eb05ce3e5aaccc6870f654fa69f486e6ab2f565c7d782eb1f8d565e18182ef1f513f263ee87e11f9156563ef8facab2751d43745591928e2272ac7c3a9262d5636ac682fb05de3e92ac6cfaf05c23efaac5cec71d960b8c7625589a50e2542ac3c215223d) (ReplayFast.packedGroup 6 0x7f2342d2e70c0a102400e868b005e0094a858685034e1f1c89f917d07a202c41b683a5039d1a163428025133e0a044b58a9b137a27b400e802f0056009408e898f10a211cc8f789c490a3040c2b28f2529860a4c146885099d315e46745285a50a4aba973c9a52a2e276a85dc01d005e00ac01290baa5c32a6c4fc52dd8c0a4a3c2ed8fc0a59f27e431c8988a4ff076c0ec897a9f63085c24c49a5953626944fc4be184222f824d2cfb1133a269423281db103649f4967927f14154b3e0c881931b3e282a93fcd9f03261f0c232849f220a27c430e8c411312058c21e89ac934b26944bc4fb19036282c4d289791ad7068c6cf49a5953627e46b589a51312064c40d8fb122ea21ac48692d524fb27b42b0855f19d227927d8c65114161f0c07985f713e126964d28a9b13f2206c50583ed13e21f0c73289b4934b35ac54d85e51f6248bc3008989087a07644ab917502da18ec3c5886d10d6167c1fb8867121a0b3c0dd8705134a268c26f92d49f67127c00e802f0bee19047d991629ad706d44ce927d1ad62624ac089f0a4fb11940cb89f9131210f4ac08639135a27c4a7181632ae626d2937c58519d13ec61f089c29ad7127c00e802f16823ec46b5525d8bee1f1c079463d8f4e18f292cc5f90b5518f62fc863c9a8f4e2c1bb8d46a49f0acca86522f8f8e19440d780f2a163179c85850dd8e1e3bd6350872b21ba4f4a774cee905e60b9c81b4ee99dea0b747745217888249f23a6c1f1026e0754929474b8e9619ac3a64cc98c72304a644ccc9296a3222664ccc918c947de9bc826082eb1cf40ba51d18d621a428e4c057074e096a8dec6b9299d466e182839b083a49ba8bbc7111ce144ee0c18e3a9c5f048c717511787524e9276fcedf050e3b427d6d1c92379248611786c712413c6e39f877497cf398c1478fce97b71c143bc4bd987c20f8c54e4bcf82364b9a33ad4652af21a8c33a4aff8c5e14c257ec1af18a618c490f4a378f9e3eb488248e58f960d841e8463d830616ba2fdc1a3041a428224ac5fd2519087657e87d517ce3c6c5eb88e5092a2f6431e821d0bf5239657e87d517ce12544728aff146e06d478d8bdb283a12c257fd2db092917b604085ed032e1f8492c4aa18b0e086a51bcafd17ce125488b8aa10c7e20642be8bce91cb125478e8afd17ce125488b88e5146e2bfa88bd2b309292f8631f919a91cb2bf45f3849511ca2a8451bc81909624b6a472cbe111ca020488b84b1146d445e57e87d517ce3c6a472cafd0faa2f9c4728563146e3c6c25848e591ca2bf251bc495232e28da472c16d0c7617b447287e12399239647286eb242d23d631d85ef11ea55e2877c21529ad2f960d787c724352bf657e8be4a14f1f1c9464c9d8bde45da5f3c75d102a171c8bd849497c718fc91c4bcf892a4864258865e979308dc11a82b696b318ec8d54b49891a3b1257eca9b0929252e4a594e8935f075c4ab49ad83ae381c73c81f891871efc3fa91d91186202a3dbc7c12395153e8538434892b12545f144d98f06546a24ac7b7193a2f5c24a92dd0c0a2f9c5a48bc917b2407c877854f27b6476c2ed8bcf050201ac26c454f96b243bc302901f17b226b44d7854f179e0a045b081a509b3074410c8afd146e18e426c454f8ed61db437c8605203e069c3e3917d04f20f442498783073e1a442db845f2186107419880b90e4a153ca7450ef96b22f642c08a3709322bf431c84d9179e069c3e383d483fb040ca6494c303f92d665ac91d0a03f1f1437687ee97ab0ea49cf4b5997b22dec302856701062d64167917d17aa2dec6998b610fe12d664d689af16b24f6c7e8c7c50f822a7a5accb7b17b2020c2b3811f0df21f8c5ea87f11a662d8413c81a716b202c41e88493009e1e0c1cf87b30c8253d2699cd331fda0a347e84d33850e0a6480f4bd5981a001a5e4c9ad135e1edc96e913d0e061f143e082cf0af22a7a5a4c9ad135e1edc96e8495251e496c38287c50f822a7c2bc84950f6e4b743028c9d17ae4a3c2ed8fc1146e1f1c5e78be717b2126426c863915f91366107893b15fa2d2426c890a953f1de495f8776892b1edc5f18a9f193a2f5c96e90ef17ce2f2424a8bcf093212c43d3925b07ca2dea24ac5eb17ae1f1c89f8e6517b22f842588637092a34cc5a4913b17a934ce03d808516f6496c382922f093512563e38e6509622f5c0d78495222e47da5eac1971a6606ec3c5886322fa433c9648bdd17a945768ae81baa1df1edc54f92dd193a43bc1f88b7aa1df2a7c5eb870507b62f3c3e387ef0bee43ba8fbcbd70f8e393c8775123a2460cc28fac21309314696025924ea31711cca7150d18432126a492d0dd04891ede5f190d10f6e2f5c8f78924a27705b457e47b788fa165489d84b10f6e3e945a447b7a2762a7c8c58a37146a2f3c0cc91a50f6e1eec9258be517aa44f423781db17b2159c0c8518b8b2a462a89dca3522762f3c4d689af01a22e745a48be50f7646948e8d517146d4696983819d0bbe162c321846f03b648440c888790aca20d49818bdaa31711f424c9517096144ee2ca913b25d62f3c2ca913b135a26bc5ea918b0f4a1ac43558be5234a2d2406883e9153d46960ce846f03b61d74a7c876ea31716548f787ab0f0246ca89dd1ef0f5d43be2588498a1a328d48c58bd717c226b44d78bcf21de2d24068913b21a2)) (q (ReplayFast.packedGroup 6 0x3bca994c30305de40d2983cefd207a0bac8324edb9db60bcc17d82e11fc13b6e7678edb05ba3bb2767c2e305ea3b3a981c2f305f635b2973c38f2aa54b8635885b6a59f0fdc5c24c898faa322493e881718bd4a36631927d9912206c40c8c869c1f49f47078f4b071e3e1a942c819166149fe35587b0a4fb383c1c3838b1ea93ade1228eb72111444638988ab22220b12493c7cb124d49b60ae81889def49b477b527b8ffa1d822dcc63b2a7d150e2dc854290eb340c43a527180764e42937c03b2789226e023889a969f00d45a7498b8bde262a461c47111853eee3fd8fba83fb158c0fe525f8bca55e2917c7c32a71466e17993ce81870b8c0614cada3ca466a1c2c385195948ae2f29464908b1a8c42251e5873653728eec77f2a3110b6186842c9a0f0c5468351078c82441a681cd03011d345668a808e8ec71d8c9ec51ab81ee51228ccc0a926bd2df6a288b7ca2e30e9c02b8186a1771f1436793daa16f15e489c50218c724a1243dc87b12753fde13d83d49fbb01249514fd381fa0afc8b84fc18ffe49ea7d3cb431e4b0c8410e4ee9809203340a380fa91371a9c95a824485871c4c44d82c29d6f1a8484a40c3818633ca722c641290134fe69f8287051a0a547f74d3f9a7e0a6415090209a7f3f341538fd293db19e4acc49e79d820de475b49e58d424f4a4efc5cf0c6527161df8bec93470a9c3714997814a43aa482c7650346046caac820b0bae48aa10dc605041e49c20b8c63b01be05c40f6408f811e241410d89db25b234fa4c7c1a70bf23f0232cc453003a1a2c33e917306aa35243d583b123da196412f4905811e263c48292d9043526560b288289317158c92f49818bfe08824bdc5db249500be24f801d005e061ca0385ae92df075c0fd496188ea1efc4b092b0811f023c4fc8a9b1405246e15382a11cc1191648b8855026d151e22a8492811f280c2a3897513da280c10d85470ca600ac012808f0c8a04744b7910912f64b3c1138981131612043a18605093e33a44f390b7032606744e2953328ce45f42d983311236124a4c0c97b13da33a44c08481131126062b2880903fa27924bdc645217525be10d910909323a8a322c21b1ad636f4751408f92f2280c4ca8547043625ec2f589ed0aca194c345867d259e3ecc32a890f122e235c42a808f223e44bc8d3822b0f6603f423e8be512de04dc24982cf08aa1b6c25890b101c22602047c9ed1f66086c4e185eb0aca194c9678655121e219c48686eb1216191400e802f005600940cc8997011e26042c584c1221223ec3df898a932f17ac4cb816d13e1265e0cc83e5193a277c4d194650e0a47924cacce9140525ee2a3865313da4b3c7d98ce90bd6159432a890b219e007401781890ca6088c01280af12f6065c95b90b703ae26024bdc99512f6265c0408e448437086c4e64e4582da391276bc5db251d151e10d8547139916ce3208c408a8f442476b8ea32a2e27b4322926f1312282c93e899d12f227940eb81970bd64814260890b219e23b48ee8809100e16cc2a34ed7a692084c8848ea393b6206c505460d8e8655f22d9c60d11f5120631c81d70aca040c2d992671f4d086e240821b140535f610f9196982718e48d5421b9d46086c4fc497d893e128c6be421b92fa086c4f68989182625e431c849f1dae483c2b089e526520ff44d44ed78c72076424f84a3121a21ac249843703de07c40b680db13e235f63208d7c982725d44c4897d043627b431c856512f226346098999136925f64be9517043525f675189f9081227b44ba8ed71e4a3f747748a3512f93f7679285650bd218e432a890b1fba267423785690f9e270a7eec81714153c962b285e9131218e432a890b0b762672774c81713153b5ea85821a9d47086c4c7d2db043e263a6a3c20d03464cc259ac20d0346466210dc9db166a262410d898e8b0f0444aa7421b8b0e486410d897913e256044d2899c9a7f206450543998b0203dc1cc4d378c82352259ac481072926f62bc873f2ab9269631f9188931f127c00e84a3005618fc8bd85770afa17cc94585310e7e03ea4b7c08100fe268a4b3c5c925191a1648588ed2af912064b3848113da25bc9708685131e266670e821c931f15944bc8989131b076431c920501c211049ca4971a45e26f24b7ca9b13f227b454d848112ce15944da8979259e304c4c4496b83b64f7a4b3c96723de282a4b4cd4706f24e2a4b3c9a513b626644b88d37166a2a6c4f692cf12ce0074017802b004a47d493f897b131e1f1c89f8493132a10dc2b09205182624344c6886b1cca07bc0b6899692cf25ac4b48967035e44fc32881d9092649744b7843714c215840b68ea325a9266659a89711a6e25d44cc91f512f5266654d89ed0fea17ac3df8471259e066432281d924fa483c485890d12b6202c2a188fb2176084c69f49719a6e2a6c4b891f5133134de59a8a9b259e2f74867890b13f249f49074b3592f21206342950b09022a6c97389ed12ea4b3c85d819d13f242dc67489e49373127c345867d075e53d24dbc7030161267e7748fe91fba0b8476b4993825a2cd24b6c5d30fd52146a7d838b1fed1a164d289da89034b9c3028a9b134a27b401580250d0a25b44db8c1d245e264c08e822709011a1634292e7153627b400e802f00560094aa189bd12d615949c68d372a1627144dc898f08e6) (q (ReplayFast.packedGroup 6 0x9b66d3807b0086353c2e585c1228e368427f84e316fd091e36194ee8487051c18e41b78d9206da075cc892519011e27192708087010c6cc8d9305e20a640238883114e03aa0dbc5910b1e1aa495e40eb9b2644846cc40bd823e048c093812b19a232846d2804900d60ac44e740479b260a640218d9905e24f541208243008e1a846d44047808e00fc6d0852d19a1022618c821c808734c46c9829927aa09b46bc80bd011201ac9098049028a342c02180eb05ea36a4293852d1b4a368435382471112238425484d709ba02c41588da681d7484c685804305324f542c682411116241c07581b71b4e4ed444d8da0836f0a641e540eba426342c02193d50532090444388bf04da35e40358049028a135c05880af056206d45404089817a364c14c93d5194203ac0448da7036e0f0627184e51b4214846d241b780724f5414c8241111221041368d79198201846d6832919ed03ae01c82f51b5214b42938da11b4a1a9c26f92b5048d0226650803905324f541368d79046e163c2c982411112238442080eb00c233dc03880c9006201446858089037249fa044c58f0b2608dc03880c90062014468586cf0a4e36a435085210652368450884ab0d56166c6d7406180c2049c04440eb994200e49ea829904822224420826d1af2163426b80eb1a164e2c02881b5109e368426f8da50a4e36a486e8dad0652277467b40eb994200e49ea829904822224420826d1af210142e785c102c606e40e793d31b42137c6d280eb024e33dc1948dad0a4e43746d440eb89be36940a485c1141a11648bd822a817b364c14c840527aa09b46bc858d19a200fc179824111022224441866921ce210445384070d4a328409688d909ae02f46d0884f00b203ac68540bd807e4f5412088891082238487388810cd2101405e80eb83724f7205ec4df1b4a10dc64785891a1603ac1d5839d1b5e365c05e892d0eda36a205ec4db09c2165c0738009001a02f4043952d03de06dc1e088ea91b304b404680890372002c68583ab073a36bc6cb952d07c20cea352c6cf1b2633441798237047a16442c782b116f605d418e440799a200fc9ea8d9305320bcc1208887117e369c2038da71b260a64202823d0b1a164c2e585cd0b8206d43528ca1057a06e468583ab031236bc3f680590fbe368427f84e317591a960da8cd104da35e411b862b0c4e163c2c6859300d61a9446c8da1009e00c406c814324a2298427881311b49236634d8cd1007e4f5414c82f30482222447084ac8d4b484c685869b007e4f5414c82f30482220c453888b120e2224873826d1af205b43948cf7065236b436086e307f60cf2202d3d504da35e42c685cd0b82507468586a5194210146c98299152a369c46c8daf0fda1f7c600816d16092366a0e8d0b080a364c11e826d1af21a94650806b046e163c2c6859325c236a417a8aa9009200c407888d895534b84a1d4a958b1a0ac45c0816d15bd10163528ca1283a342c02193d504da35e42c8858d1b260a6454a82b1276a2d845c08da107761a9c2cd82471b5e221c35588bf080a1ec254ad41d1b260a64685804327aa369ca948887117e364c540cda7080f1f8424884068e4b369c2e685c11b5e1fb43ef8b848d4b507468593d504da35e411b85910b1e16342e785c100f60a7c0dc81cf15521c946d786a50b3622246d0884115021b3c3568d9327a61a44a248cd105e61ce454a54499b2608f46d482f5063a2a529e9c58d00aa213c29084d724ff3694099808c950336bc2e685c11b4e1fb43ef8aaa8e4b4f542e0941d0b9e01ec0e78d0b03720a7c540804304da35e411e92e11b52517c44488410e4a33dc03093d3010d1c9603d82370c52189c19487250b22163c2c682bd293249faa1dc31d043950762c68593280e063c02c943325c250746d754338c4e186429c541da7aa16340c581b50b26063c0258ca1053e01646d086a7280e334401f8247110e22fca1988891082439ca0e8460a86711f43ee8406a83b0b6c6c9812d27bb021c00480e6a7ab0dc41c6838f06ea342c6d78d9727aa369c150940719a2164c0e983a51b424f74650540780a2541a9eed2e11b524f546d384e30602226a9eac6ab0b6d4f4e0938d92874b16342c9804b074a063a9e7c189272b070c69853918096541a202c7d50809484e2c6859300964e42136c28704ca17342e783d527a609b4447888324261a9c3508da11b5214b466893dd05e6364a909c26d111e220c2e685cf04ca0f549e99527006600e40218ca11a16198e9ca8d3084db17342e7826507aa4f4c6ce83c3050e16349e7866911024f54909826d1b4e198ca938047007236849f4d3b519414f56143858d0002018ca93952919421a9c6d393b51b414f4e1b88375293e365a9e7cd9d07860a1c13493cf1b3236741e182870cda4f4c6cb83510016099a9e9c6c31b4e36741e185cd0b9e09941ea82870b22164c1b5839d073e342c6d786a511122384133858d00c632849da85191b414f3e6ce83c30b9a173c13283d5050e18ac31485910b2610dc1c3843106de365c205834d069e002cab053c58092163c2c980c928754e562c685932723070c0c4538b8b1a164ca2153819a2606e4657537b9a2206e46555379993e06e4684535f9a1a06e465153498b824f52998c2df1e1d4ca616d82f905c63b9c2948eb2a60f4c1c9948ee305da) (ReplayFast.packedGroup 6 0xc449e292c704be563c67b839b055a02a46d787ed025609b219bc58d0086353c87e803709e2369435d8da7009a02f46c986270b9a173c30c85c119a214dc0988313242a097cac7839b055a02a46d787ed04db365c1e98d790fbe0efc5204037994202f40218d4f0b9e170419b8d0b039e06e401b8da704da101c6688053062212ac1e0958f154e0e446d74407806e010c6a785c10b1a172c203947121f9101e6c98ca1025a00dc6d380431a9e02f419b8d0b03720a949378da084db00dc6d38ca10086353c05e83371a1606e42e085cf039e364c152858d0b9617341d48daf0fda1f7c5688a8f0b36092c6d08a9d21fa12ac2808cd10a3e0bec6d440379942010c6a780bd066e342c0dc85c10b9e073c6c982a5046a189c2c8858f0b1a1864357803719a209b415786cf15161a4420383a91b5e166c6d090fd21c213bc39c8536880f02f40218d4f0c4e18644739147080b0c4c29c43378b1a164c02b83a7031d09b66bc8063006a364c09682a50372021c41d826d066e365c1bb8ce4866f16442c985cd0b9e0f541b5426d9b260a9405e80431a9e0dc41cd8ce51b2d00de0218d4f0d5e32846c982a5017a17342e785c100a60c443cc82630a520abc1b8839b1a16073c6bc83d31b2e00dc0dc8ce500c60efc41d88b9152e021c19b83fe817b010c6a7862b0c52366413680bd074210cc2024101877e2f2a05ec407020209b46cc8d930086353c2c48da905f2122c5eb824b1b26010c6a782350b1e164c5d382a7051a0a946d38d79194201ac9e280ed19ee02f452a45898202010c6a78d07080e09b46cc8d930b9a173c24585890746365c2cb82ad1af20f4c1df8c1a8b2f342c2038d991b26122c2e785c11942073c0dc8ac48b1336646c9848b020216342968da10086353c6838315080e342c2e785c11b5e16242cd86a315821a940e744079a16010c6a7810104da16342e785c108fa101c1d18daf0b12165c6d0859b0d46198c18a8d070d4a073c56946a58506040413683710086353c11a93c5181a0ab467b8da71af21f7c1238a890f35198e68580431a9e09b420383a31b5e11f42c485971b42166c0808d991b2608d431385910b1e16342e585cf0b8236a417c8ad3043a073c8b2820f0432095c9e28b6f14c233dc0818c7313a615722cbc0431a9e09b41d18daf02020dc46cc8d930b2216342c9852d1b520be434e8733126624d445e88cd089a10241b783bb07fe0a9c15293e91b4d16266d781011b26010c6a782350b1a17342e081b9194234c49e2814519ee16246d090fd276a13c46d387ed1b4a1f7c0958a668b1334c408081b9194205140da8daf0086353c029826d1b32364c2c6859b0b1236a417c821d049602b45dc806b051a35e22c4cd930086353c11a8101037232849e28cf71a6205142c6859b14c204ac2938da488230ef420584110465101e314862b08663664202cd970b9a173c6ce83d1077a102c60843ad82da2af2080c3ad0086353c0808d931b32334417b82350b22163c202831f0b12165c14684068b2f04042c68589276a36841d68cd104da36640218d4f0c5618a42cb8d0b03d22ba42cd8daf0746365c2198ae3081636722cbc0431a9e040402686628b13010c6a78101009a16342c993cf1b26369c15383ad19a236642e685c11a1607a43f787e115d910166c980431a9e30345bd82a71b4d0eb60808d931b32334417b826d0086353c2e685c104960ab41598da7075a342c0f48405074636bc3f687df15f510166bc85cd0b9e365c1e983bf15e90eb66d38d790086353c2e685cf0b820eb41d08daf0fda365c1e987df077e2f32080cd931b32334417b826d0086353c08083cb84960872080ccd11942364c09683cb08fa366417b826d0086353c2c685930b9a17042c4831f04aa0a9420283ad1b5e04046d387ed0fbe34c45168219031104066c982a5020110166508d93054a366466882f704da010c6a785cf0b82342c0e781e9037229ba080cd930086353c11a8767080a36b46bc8101289910162c8858f080916266c984dd854a2dea1e5cd931b32334417b826d0086353c1e5825509162f5a1e5c58d0b260f2c0c484dc89ff050c9f144dd8796364c6cc8cd105ee09b40218d4f046a18ac313858f0b26342c0f4848b17ae29cc12581b915ca3284698828d1af201ac01880ad028603621e5cd9919a20f2c68581e91b260bdc13680431a9e08d42c8858f09162f5c18f824b15ca0a9c1468da7080f35e4202c6cf02e90f2e66893950086353c1368d931b320bdc2458bd7049632841528ba684db18a431584310b22164c1b6826d080a33446cb8d990086353c2e685cf06e60f4c1e58ca1009a0ab4a8744059b2e36640218d4f0b9a173c029840707a60dcc26e82af04c109b62c8859306da365c6cc83730b22164c1b68d97080a33442038ca10086353c0298d93054a13fc130826c89ff101c0218d4f09ba0abc4e28d7889bb32846d383c117f212ae2e585c109fe148428044079b2636640218d4f262636a417c8053249e369c1b9848b054e101c1568d790d860efc49e44079b26369c15380431a9e4e9439244058b22164c1b68d971b32010c6a780db080a3284026950f055a35e41df83731b324e4468581e9160110162c8859306da365c6cc8373079701ec6cc80431a9e173c2e083cb1a16073c0f481b914e10f2e2c6859328b9)))) (q (q (ReplayFast.packedGroup 6 0x54b4005815704ce3484447910f22ed19b6449889f080e19ac73843518ce202a420a837106a20ea46f54351877e349c712815722ee227445a914306a219b42034671877e08d41a382e106e216442c786b50ce219cc38b86910d7e101c44790f3221e39c4337835102ae34441d48d268ce738041d48e288ce308d43c583b3062619c40db8c0d1a4a45e466181b9152d19c63c585cd0b821fb45e687df2a05199e17085971b021c94170869d1099004617080bf0e26338444e88a3228624e400884f30b2e360435293e11b1913ce14683bf0d8e09a2203c28d077e09a2008c7430022095c20386cf0cce0ea418984f3017e0b8467088a312721c4c71093e11c3513ce05f82e119c243dc45284f28ccf02fc1708ce121ee22946fa84f389221372203c235057e16442c786910e722842008c011017e0b8467088a1113a1c4c15f8b7b21c20a9c1528407181a32ac65983a900863312203c0bf04620dc468e8df51c2600f40ab83a9080e3882008c283055e092c156917900220ea44c98caa80230b8405f8ce121ee2294333889d0e2608c42e685c10fda2f6400889931989004645a877d09e600440ab8d1d0d2e4e82333c58d096213746a244078efa22d424e86a31062247435f8954878b19c416243858c52506a1a9c257043908ce12a821c81b308dc31586270b1e164c36983290502036493440a985c202fc15f823101b60dc431586270b1e164c05484071102198c333803d02ae0f141c28353046619cc33783bb077e0ef4163889d1052017c2cb82370da60ca414080d9006209446af47259b1a1a96189821c8ccf0dc417080bf080e22043318d111a0a0ea41e28d270efa0dc46918d12880f43dc16040a981520b8405f83711a4a38040ab84071ae2198c44090f70cd20b1c3378352880f0b8405f83a91c520e141e2d10b113e0b02161c2a70fb502a617080bf057e036c1b886270b1a1864670889d0e4622d416180a91a22198c68283a91a4e02f41e28d171a1243f49da84ef055e101c29b4663807e0a6412040a9916a1c8c17080bf04620dc401e8157070a08cc1a983bb077e0ef43338673049220a402f80a905062b1c2cbcd811b220ea46a540a98152357a161c2e1017e338487b88a50922137444e88b50e461c4c1188371058634746fa8e21007a055c1d483531ad2199c14c909489bb0a9c19e42c38efa0e141a98d1d00220a9c36086970fbe48d2054c0a9055e092c1288d812b1e3642054cb7b158e09546c091171b2101f624585cf0b82073c03e8953192501f6170812d054a2a1416181b91a49010e35780370c5618a42e685cf008602f403e82af049602a42949209074236d42198db11af60bac2078bca815316342e685cf0b82073c26e8d0d26be0e6c2cd8d7b07a62ac203ec0bd008600dc05f86af046202a416d825f00ae17042e781cf0d46010424e83710b1a328c26e8d0d03720e6c2cd8a8b1b62055c42e952f108a215c03e8820815302f402180370d5e1014054825f00ae17042e781cf0b1a34349af90de815308d40db86a3093a02fc11885910b1e0c4c6da8dcd0e2613741d08db1081e1df405482c689bb36d42c685cf0b82073c686935f0b3607a453b440581b6186425286270a7102f625280db0c4e186405e853882030b8410e40bd806e0b8402186a3093a02fc11a858d0b9e17040db80bd05060abc125810102c6166c0e78a9903724de46618c970d8e3384258889d07c2450c1344101855e0a0c01b82e1017e04041d38d25192644446844101855e0a0c01b82e1017e04043898ce1114610146498c9f074224843be8ca6880b0b8405f812d0809040612582af006e18ac31485cd0b9e34947008d8f24120e842198de5081e0402202d111184a122c6c040bd808600dc1708235036e101420380bf09ba162409680bd07423444692848b184902f60218235036e00dc20282e1080e13742c4812d16f602fc31586290866165c24580bc8b2f1abc11a85910b1e17342e78c251c0237942078ea90e1a1a4436783d31b1e0efc5c44589806e0b8405f83711986324c67083a1113a329c45a877d1a4632ba26ec2350d5e16442c782a5051a324c64f80570d9e05d412f4407874e0c4c26e8c92880b0b842c685cf0b82058c2cd81cf080a0c4c54c8b7b054a0fdc2588c96880b17042e78163039e0dc42c6840503d222cc9c08a76880b17042e781cf0b1a32ac9bd82a51515010e02183c1894a036c31386190eda14ca19bc1c31a7102f611a81b705b61a8c24e82310b22163c6888e0107421c4c6ea82c50efa02a644e891d0d7e05d2021c043181a036c18f4043981a129406d86270c32101201bc58d0086353c05e80370152303492793b506220c4c1d483a7073636846688da91b5e342c6cb86a32b3909b635a85388153010c6a785910b1a17342e08337015236bc35c87ef0f6102a60548da1006e34c49098d0b0b361e2c19b8da70b1a17342e087ed04d90cde01b80bd066e334469892131a1602a46d080411b4e1a640218d4f07520e6c6d795ab1b2d0cde6d380a91b421a640218d4f006e013405e83112b1e36bc19b83a70736342cad68d96866f010c6a78037009a02f4188958f1b5e02a46d08da70b1a17342e094071a161fb42cd826d87221f7c60040a99b4e010c6a78037009a02f46c982350b1a17342e785c121fa1aec2788da5066e) (ReplayFast.packedGroup 6 0x12445c540a980020c9401b4043800200dc38f8239017e010c1da8325011202a407493028087107402140e98b22163c35889d2817f000401b871f04720ee41928089015202f617982f71ab502262c8858f2599010e2c88593002317342e7836f00170c941ea400181b6002c0008011057e010c080400b8002002c044801081530adc69f8b7a81130e6c17082bf0179010e3b4831e8003002c17082bf01b600041cd8043287500fe01f803d1a09010e0058001073e0e6c11d801105c202fc06d83710c4e16442c7858d0c321c5c0db8043007a022470b8d651c3202a414e942f0fbe222444590e711c2241c074812d196e146470886b3009e1a4494586bf09ae1b9a074c03d01cd022611d81b705c202fc09880891ad2198c071c6671111022615380a902620b8405f808901c6466c6af40e382620b8441940a98d361a5c6ba4089890a3aa43358665068a22a44a38e9f0fb635d2021cd1b1a0a3474098803f0d360a742488e9e8003002c11d801105c202fc06d86270b22163c30c80431a3604c40448717036e347429986b30d221afc3698d0905220cfc9e488a900022932044c0db05c20afc054404385c20afc06d80a9001608ec00882e1057e17342e081b7008637c470b81e901120e8c3f68e19054e1f7c57d824b15d9022606d80888087002c00880db05c20afc098804303d2022411d81b71bea1c5c2c8858f0d6a0c4c34886970fbe1afc15386e3120e5242021c131047606dc38b803d05c202fc1b885910b1e038c4248723128e010c6fa942f1ab61ad418986910d2e1f7c35f89a2808702fc01e813105c2038c87388ad01b6087411d81b70e2e0afc2c8858f0632095c34886d30086362c245828d0675010e153848f0689002e008800b05c202fc15f80db0b22163c68780431baa03a46ee813129e2439c45682310e2e087418c8257046a1a440db86d31bbe35fc148833e8463036c31386190a6d03a60058d0f0022010c17082bf01b61da4054404385c200f415f80bf0086355c118888921ce03a46ee813101cd08c61b8866281d30afc05f82e1008602f606d87692875010e2c685cd0b820ea46f380bd1bb6010c2cd87ed1bbe0a9c3ef8bb704962f7a05ec03d0b1a43f426b80bd01ce21244a3883f01d2329c15281b9011903a626b858d276a377c153885e817b04c40968ddd09e2329a008c00b05c202fc0088231017a0e6c6f28d7f19c21b1c44e9143111a375a05ec01100160b8405f80bd1bca37546bf8ce121ee2294245828d067902f60088231017a0dc40748d2511663832074c011046202f417080bf19c2228487382671a1200f40f480e884cf0b840088231017a122c05f8ce121ee229426e889d2286040412a824b07460afc1b885910b261b1c146944d04d2309448a83bb023e04c402f836f0812254c6938d1d0b12273c68d40bd87460b8405f82bf0b1a36047008e03051a0b0c8888df5195602f49da8dee84630044005837104620b8405f8de51afe355c6708285196108c617080bf06e208c46b88d4b19c21b1c44e9143111a357a118c2e104622204331423185c202fc2c8859305a243dc6708d8f053239c4160866b0812568413440118016004411882e1017e0dc41338313078a0e7c71483511ae90f1617080bf1c02356c1a8cce116f2198a189c3a30736380a133c00b002208c411b82bf0b22163c1338313073637d436782af0d5e02f450886911bde1ce4870431380160044133878b04620b8405f837107720c4c670889d0e4622f411b82e1057e036c1b885910b26198c6958d690d9e357c242821d063a115cad087dd0b22163c2c68403036a05d42584313846e0b8405f85910b1e35c470f86630d9e220487b82c50e1a1c4434886a91c45099e11882e1017e0dc4161839b04ce35c415386631102222c87b8907112219ac16242678d2e099a161c6971c02099e670959100f908c617080bf057e0dc46f28dd519c2227439189470cc6355c1d48de70462377c3608697058508c61d48de7046e1b3c15786af017a28446ed831321c101f636082c28023122c00881e906e222cc01e82e1017e383467088a121ce03a2008c43700fa00442068d1280fb0afc31586290861004605f82e11a4a338487b88a5113a1c8c0058d0f057e0dc42c6866309ba341468e83a3055e349c03e80bd276a345a005c2e1017e0afc1b8862b0c5216442c78347001610dc207843300220ebc1d9856f09161ae41188d2519c2227487b9143114a13cc26e8d091a3a1b3c1578a1100fa05d460642318016103c31580db086e18a415f8347086600442b783b305c202fc11886bf0d921b4c68e8d09054e0efca88423181b202a618f821c802310dc17082bf01b60dc40f48af70632092c57182e1017e0b044a988a10672289a005c00b047a02a420a834705c202fc1b88663076a220416890f719c2004467982371c1a382436980d98b22163c95f4011817e0b84162866b080e3612005c00b015210546af400b815210546f58011001602a420a83470b9a173c133835107a20b8405f82bf0462036c06c805f00d6344c6579381007a055c1528b4f107643dc1e2882086a3048c17080bf1a4a00f41a882c51142199e87380e686a31c443528e2284cf004400580a9082a099c1948e0c84cf105467f400b868e17342e783d300220dc4333828d077e19c41a8866d2216)) (q (ReplayFast.packedGroup 6 0x358a043c0a90d9e352c2c693b5193604b4a268063112a21040dc808680fb000401b803d26061c6400882f31a0a036411c85910b1e172c2e6807d036e1a4405e86d8836f00f439d9302817b06dc6b18d710e3208e431486270b22163c2c685cb0b9a0c8c2ae8cf1101e357c09180bd0d221ac46ba859b10122eea05ec5cf064618ac1058d5f19e209ec05e85411aca160451741b78e3235c411c862b0c52189c2c8858f0b9617342e786b30d221b64191855d19e209ec4078d5f041602f42a0851f1ac902f65c68bb508ea2ce203ec03d000200dc98180bd00fa1c6411c85910b1e51ec8e883b480fb16442c9841d258a0dba01ec011000200dc2e585cd036e01f401e822f04aa0992117c3cb007b004406c81b700fa08bc0008037007a2dec1848770807b172c2e682db05ee09948708d111bea1ad40808def007a097c36c804d064632ac67e812d0dc108be03e81b701b2000401b862b0c5216342e0823d045e0b6c17b826521c234446fa86b5020237bc12f8017009a4fcc65584cd09c610bc5d5859b062508be06c823d16f6095c3ea807d036e16442c687ab045e09a668e87df1a4d08be3ea858d0b221eac575822e847b01f4125823d04ca0872133c72921aa0cfa132c2f704930bec6fd423d849601f40db8011000200dc2e585cd0b9e170408086d924aa0ab40e7858d047a0bdc3f08df4847b1f541248bd70962126a117cdf50fbe380a03ec1b70022000401b80db0b9617341d4822f00fa08f4080935b04c908f611e8e1a84cb0c141d4862b0b9617342e785c10d6a040412f86d9002e013419193f3039e114c105930104423f2203ec5c1036e0ea42e687ed01b22f0411783a90b22000401b94f3036e0364008837104ca386c6908e231bc238943be869700fa248c49582d10cd221042818d8d06460ab46808cbf03722d3a132c1b70b9a000401b80110b9609569ad810084930fec5ec8a96847b1f7c712422f81b6189c2c686190e4e08bca5f90fc845f1c9c12441b781b6189c30c81b7000200dc06d86270c32040418486f10eda438429940e3861a087206cc28d01b20a0c00080370b223424071823d045e0b6c17b90e11b02165c6c494f3218235fa117c0e301b2036c313858d0c3208bc12a90fd02ae14dc6c584f10552327a12ac22f0493036ca19422f81c6000401b80e986120872071c0d90532352a06cc011000200dc06c80e3045e0a6407442478e1e4f42074c6cf01524c0c191858d1ae233c412389371ada1c3c1248d63276a03a2124c69f0e5902a611c85910b1e02a2123c123017600f411c85910b1e439c47082471ac614640738d7526061ac438c8690848f439c09180bb047216442c786ad0d221c6498180e6845f038c11742319ab60a746fa422f85320a9c6b440e9854a326a071c283000200dc11c80db0c4e1864071810101d208bc16590e10a7103a60748001006e038c0808283054a32ac18290e1080a32ca074c001006e038c06c828304720dc417b81e9054a03a41d186b92a5608bc653848b082232ba074c1e905ee08e42c8858f06a61a44a95822f198a0b34074422f8b1e164c0268b36836f14e40abc6270b1a186487e84ef0a6d040611c85910b1e1c6435a869081c70a9436780e3054e32f2074c58d21c22be42cd8cb281c70a0c00080370cee013412f858f0b2608e403582cb006103661b88001006e036414180e3054a324a071c23901b6189c2c785930c3201340358031059654ac870826c81b3163401f8d0505e60a7414d8d1d19260c8c9da8ced1a2e02ec09186a701c60922054c719237d010e14882468023000401b8239002216442c780430d72274a021c5cd0b9e000401b801100860bdc17d80d904ca0f5414685c109221fac0548e031bd6124c3ee83c3183102a6193859129e602a42e685c10fd6173c13283d5045e38246808d211c4a37841e18a450176019401e87dd02ae26fca0740a9847216442c780a881b308e42c8858f064a3634054c6b513a5010e0088001006e010c044c3050439010e0008037064a004400080370e3e08e42c8858f00861a4412982570d5e02245bd40438086087400082c9006d010e0008037064e1b2435f8677002208e431585910b1e164c2e685cf07aa082c1b78043049645440548d7f1b0236141de840b179502a62c8859306de02a41e189d08153375c6f58d13077e07a457a40438b22164c2e685cf07aa0dbc1d9878b0112000401b837116f609540548b7b0472163c2c98043059622c2054c5910b2617342e783d506de35fc6c08d85077a102c5c44089851a0a9c6c540438b9e18ac105858d04d6223c44982d1105e22fc4528043090a0f0c19d8ae1171e0ffc8988b32808737ac689882719fd004600080370e3e08e406d859300860b6c00883b90642022406c86bf0da60adc69f80a900162642054c3af06e210241aa80a90cc6356c6828d4b1abe07a41e18ae08153220444382d1119a03a44468deb0152344a074cd811a1202a624581e9089500460218001006e16442c98457015200441da400b8b9a173c00540bf89222e9a054c001006e010c193845905b61c7c11c8371073e022405482b71a7e02fc6788d4b1ad2048c84340bf8b9a173c1e9803704721c7c04483270cc6220416880e9017e04046bf82471bbd04061df83bd1b0903a62e685cf07a633ec67a83bf017f) (q (ReplayFast.packedGroup 6 0x49321b4d2d713750cee302901e84ef09dc1ea430582e605ac560426782de2c7205eca350179040e133917c817b02f41828a7902060c661ed8b0e860b02f44c48987060a040c51a8b2f07ba2c3a182c7f914b23534917871a817b18c418c83051bfe040c05e875d27b2306c52c83dd18c50c1618c875d020602f418283690676276c4eb8bc686770c1405e81030eba0c641b48c6307ba0cea1b4c61d27b248e418689f913ee2bca182c103060a0c643ae8a5916e60da41e1c3dd16a90f06a2287710d5a1aac8b1436994b22dcc2f487fd16ba076421f87f90c3a1f3c0d383d127ee03cc1e78b6e860b0c643ae810327b2296431c87fd0c5a0da4434886b219e24341e086550abe20542eb8555060a158431688150bae155404787fb0ffa1fcc1e280e313960f0c61d43c58c5a20542eb8555011e1fec4e08c1f07873ee49aa43c18b6a17a49578c4708de30b21b4ca590ff21ff430e8369087e311c1ee8c1086d3075c70391c102c603cc64083dd184d0d4e51a8c1a86331d74081831914b24f641fa83db18590d461f48c2886774f6460d43198eba040c51a8ab714b20f7456b40e388de038c8c34313871a3fe2186cc8707ba30a2160c48105810c1663c83dd18450b063b28c72836f55944e04103817a1ff4318864f17e226c45838bf5136a26cc0ec8103169a37fc32e8aad180a18e40db8a3d05821f3c0d7820b01fa0c143a1830d17f228dc604831317fa1594902890b121a23b443586eb0a9a152c25f84c50a0e166460181712456497c3c6879112050c4e58380bd17ea040c5a681b7058218c46ff8aad0cba301451e81af04160c141868bf90c5a24fa186c74301fa26cc4da87fd17e21874040826d0ace242c48b898d11da215410e957d026e2ff406d87630aa21d049014305a7b20b063188dff155a0b0452c940118110b0640680b6836f02f45fa863102064cdc5a64103817a2fd458387fd17e218b40db8bf902060b0455681970bde28d45f6846f1afa3014810856117fa51b43ad82c38bae2052160c103017a545c5fa4103836e2fe405e8bf5160e1ff45f8861d147a040c91c8c0504da159c48590cf24222fb43e792d10ad22ff214bc0190161040e0fa80bd17ea040c0fcc2230931040e0db8bf9155a17bc51e8081032e26cc4da87fd17e215cc5fe85630982040c4b5923d222a1f6453d8c08836f15dc3fe8bf1036e11bc51a8bec836f02f45fa8c0509262c1c31c87fd136626d405e8bf50ff2187421b845f03f228f4a8b8aad032e17ac76289592042300c0b1855f0bea3a9452c86ff036d07e63fe8bf103b218b4314861d052e30c4908896f03f22ab45f681030326180c3e791f917f90a5e31c8877219e21ac48581f11c0e036c0b18e3b18064b542af948c84db18e449d40bd817a09b4602881d23de3022136c0bd04da28f430e9189017a09b451e87fd17e22c1c21e847d169a11945a68b0715422ab46a18ec5180509b605e8b07023e1ff45f8843d08fa116c30e826d169a11947e28227044217fc2be865a84db02f48f78c0904da2074602426d817a47bc604861d23220fec556406580ca43b2133c6ab0fdd08168a79354836f1fe430e915127861de2079c5f91d4902f607981b7017a1ff4043847d08b6081423e8fc5044a0fb44bc897714f5081607987fd040a11941f68abc81e702f40db847d0ffa099c079820508ca11a474e8c1084cf18143e187f90ffa18b4314864f04760da49fb8c1d034e29ec8a281cf044e052c0a1923f012103ce3fe808708fa116c7e287fd017a0fac30287c3010e11f422d87ef0c0a1f0c3fc861d01e608d4357826723ee1ecc8e542678ff21fec3fe90d71642273472a89c281e718143e187f90ff61874327826721ae09b40e181bd01e625fc590426d90a226e41eb89c11641099e42886ab0ff226a44d39151178d099602b8260840b06dc3fe8b5d010e11f422d87f9146a0da472a8b54817b1ff405e8c4708fa116c04387f904ca08141b48e551859081686b820484cb0fb456b40bd817a06dc133861d103a178c1fd826d04ca2b52136c5e3103a1fe43fe861d256631f41ee85f91d4a30a49fb8e9c84cf0fbc5b9426595a617cc23e91d284ab0c64120d321043908f62f38c6e845f0c6c705821c840b0faca108bc0836f28d43fe87f906d20814043847d08b608bc11e87fd010e39540db423d8ffa1fe41b48e55042230a440e91ef185908be3fe822e840b1ff43188dd3040a08be1eb8c10840b1ff43fc86311ba60da4043847d08b63f0c1a48205034606de1f68ab6817b1ff4043847d08b61fe458b80bd06d2395458740e39f42231206cc16f1ef902f63e787fd0ff202f40d540bf9cfa0a5c83140bd84de0fac57740878872509a03ec60522f900fe4a583d4807b17342e783d0800301f41b880d9007a00fc00082410023220c453911a800301f40088001006e021c10e80bd061a1dc205ec07d007a00440438d05007e036400080371ab607a405f8cf1017a0c8c15b40bf8246099a043c03d00fa021c00880e301b235c46b6870f043a02fc6ba869d0e5624e445791131abd02fe22c85910b1a1aac3d58705017d038e06d8f24810f00f40088d0500fa0364000803701c6356c0f48087017b35c431485cd101e2bc44048d5e810f1bc4054407d807a00fc06c8011000200dc17993031a0a35c403e80870782) (ReplayFast.packedGroup 6 0x59406d80ff00264c0445d88e300f6473480684010dba12b24f4c4091806117c664873f0ac2198c639485b8ca627a48d980b715a627bc31887f9017a176c2eb87cd10ea4b4c2af85810af2023c9028a61040a2aac48b898d265e215410e86fd0d5e1164190885b092e036c09b9253044527a65698a97184e0f6c6018a891c3a47d410e8a61131a15942b3855f18d633a44af88d9227a44e44f487c115552a261ed8c030ca62dbc23785b503f2157c908887710d611bc54b8ae103b218e4a6f8a89043a11040f886ff01b60afc57587350e76023c54b89ef18e645bc2b0913d18d52bae5ed943721c20ba2574c22309352b8e1118d6695c31fd46424adf8aca1952568c88706391056382860108292a2622c8a8894df29bc59548f1834e18143e3953322fa124c081878311e12b0605e92809563160485f4a6f94de310a086c0ef0a1e0794086949a9553046c0478457155250b49434aab8e6a41da554c4570e7e2a5607c932294ef555c1e84a6f94ee29ba2aec55d011d29de53b8aa9152a32ec54b4aa9a8ce2a523a0c6910e82506254aca9525b22a5a54ad109152a3212553c73f216d2a566de8639184e2dbc0eb92b110ee21ac54a4aa18e0644f47e882ce952b124ca8b843708aa29840f880e1043929de5958c43152a29dc55088050c152a762bc8fb8952b2a5462147398e720b3418f4a9595a629dc54a92f3153a2a8665d8c84953b201454b8be518060fc45dc4a998e7e1dc254aca77152a2b4a4cac16913292a5665d8a9725d62a5254bcc85102e320254ac7c70ca62dbc601816b227a124c24c8c6b086e088c70394df10d631cc4869372951f03dca504a8b82224c04542c0ef23ad0b2622b82c92ac529de5428a7695130e6439f91ab216e43f2542cc43184e2b4c1ed92eb18052a0e8b785dc9503544cab14a7da2de44f253dc0e103d529de6218a6f94de29c6640881d18b129be884860a949b159c4c64a458aca2632520c0e1089207c251bc0e1146d152e48b88550a9528de19a8ef292f725ec8504a2d8e0a10522f6c5630bd9289e4e58987087a275a506c30517e92776328836b06ce527c3c3957693a3014c1304305960e10f45f84267860a099c53949c5859e03aa4d1c9a312fd26fe42b935302a5156e3af855a862f2e9c18b8bc2937326e41f683d7150526e65c583db150d26c640d8c0a93472df41f683eb151d264e38280ea92ff2df455592cf17e525ae4b5895505ea4b9a4b5c37506f24e4a38dceb10e363d1a4aaced31fca0bec7fe49538cf63cf249fc219250524f69c39384926f405c1bc8fd8926b123c1ba8379105d24b673e82e51ce524ae75a81b91c69215e251885692470abc36794469243226c196491585ba3ed22aac4a10946155404749078292126a481c21d11d7382c475890305be0be47f049039fe20bb47eb48eb9c164c9417f929090bb217410e442986b610a246cc7590dde1dda466c0cd05b122fe2e2915a917b1dc419282b691731bc434848b591361dd2459c239113522c63a78774915b1dd4364877891433f2c7e682df1f9d227e44f901b05ba407244fc2f105ca406242bc4a110ae023a44dc75f011e274a44ac01b005a06242b74891a456440c996488da636223478982e1209d223617b82df1ddd221e0a7885f864e1dd242ed30710ba217c170933090bf217482682f71dd9217617c82fb05c63b9a413c8271e8d215e2ba85568f33008400a818e8d4b1a943cc484da7ce45a2045c08b10ae21347df485781163eba426c2dd1f390ba676d82e8908b01346069317059d210617d9032907f20fc7b28377208d20fe1c883791eb520ee1bc8833a07e3bbc17d9052906320c417082ef1edd20c675a82e31d7d1c4e294867b27ed13be38991e504c50c062398ec485d313bc17483012a8d0ba676882e91dc51e663cc8fe8905f3b741708fe2904f19ac1718f5090432084667882705ea0dd46f1482786ea36ca410c8211ade0bec6aa482186ea0c046f1480d8fea076c239934117b91f6e302878b22f91f6614c82a51c611ec63d8838d06ea3d9a3d8cffb1e8d009e013801901f51e6683582e9206d1d8e00b938e8e53070c392c04b030d1c8e0d395328e370b847a247138cf219ec90682d88dff076c8f892108dc31abc29446a58d4a403c16e90508d4b0b8c9a246738d724b1a189c67306263dd2339c37506ee3d32338d1b12a6519b61748f6e8cd73d8c7ac82f51e89199e02a884e8cc71d7c974465d81c234f2322c133024e3aba2ffc677248117d622a821c8bc70b2410e45b5832e17ac8104599839a06844c841cb8f8602f4882409d843202740e5459786ba1e222c7c29f054a3fba2c4c2cf23620ecc1da86f921d611645b245739a9a47cc5ce45698c824aa22a8c219014a542415a86af0575152e07091ce8a83191496a4503839e072c0d1822689e71ff421a44ef9db63fc481e82e71df913764a583d288c7303c5a9846316b5133657083f91619123e247905b06ea3fd2247c38f06f23f92242cef106f23bfa232c6010f864802225c1af251110e62e6871d22dd105692d8fd10fdd10462088a8721962a3a208c41117160fa45d2441187c2432c5c9440d8c824682205c5f70bb9101e3d49166880b3a4473b84151d09100e1ee8a7c87ff08dc11c832c840b1fe43fd820487df21a42da956e879f34bc20c43c5802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ec1aa87c70e0a4f9c3f749fb8ca621ee56c865787c22de224ac7050b2a1254a4b92c5237a471224ac7051792028423e8a970bfa496c24a91d325da407c3e0808f153e195c58644c9974230a2243c567199504e64a5811b2145045e44d84a325ea023a050ca9b0992111c08b80a10272121c40d85df0c76302c624817322c221ac5e7890d15be31ea243c139103629ac5038a0b156104e657081a31916311460281d90fea119c7c891c1185221a43e388c121520d1c1e840a18142132440d8595090e04e46144487890e1ba61ef8bbc890f181480f89f713f21c14947925b0f821e948ac889b0e6a1dc2050c4c90b2a028409cc651183a4b5c3e381a30c0a121c0bf83d107aa43ac1ac827b014653140248651179e252c55594328143132408b844702723124617843d03b2281c3028a0b021629ac2ef863b179e31ec2b286551996243406d80e110d608748b0873f02c60284165c3df178502860d186050e0a0284125929b063a0adc1658323249104e62238c8a822f13242ca8117225e29da08bc6e90992111c08b81390baf206c614833987ae301209ccc8b14d6175c5e18339181605cc2ef863b2b062cd407e8c7b0aca19546e7887b122e129463888550e0615e496f81388baf1c14605844502e6177c302863b2b062cd407e8c7b0aca195470a8dcf121624343c584a511da21ac3f691c1213e184c9e08c70822f1ba42648447022e2cd40478b4910362ef41ef8c28822f2f3c0478161034618ecac18119022e2aa44fd85df1692023c5358a0718f652142b285d7274e19525a4c16103c2068c302870501422f2494449fb811e18144fd8c2b006202841ef8bbe8dd317ec264408d8dd24cec046491d87320872264ca9b099120a62e485db0fcd13262238b490992206c5a48aa715aa31140b685e503b244043c583f724b62ef2264cc4915b2076421e89570f16496c1fb8bc2833f20a448e819f099220d25a4c4471692078423e8d8716f12d262238b4916f52dfe1f08ad496f70f8456c4b79985e2dbe40d8c2896930f84549c81b15a913761f083df15250fbe3ed83ee8227068c3288605041a36ac26e81dd0225121e0d187c725ae30745a944839692120c31d848712b12d4e1e883d506ae09e4ac444eb8db613aa5a7c1a722552cd608d95828baf05840d181e12b064a2407e817f2ad604e226ec1a30c0a1f1c2eb91452a622cd42c9815d09b92c863df8647256206748664a778f8e069c53b47cd83c2314a223c589146a2c84959844688d310f462342118422477a223c7cd23de111c6168b7303ae067423481910df6299c4ff847d072a157c3ae949d18f21dd42b0873b0e6a31bc8c688d924c52cde2e385db2ad11bee2b285670df631e23e6d1ef190d1beea378c6e888f2c848f78c87088e0b24623843d059224140478d4713fe299c63c8c470eba02dc8d982050aca07643e6861d0c5a1cf459b8ccb0ee2036c37d88d10a71111e59089051a8e47bc10e844725b2299c63c8c4701c215940ec8cca966f092c3ae83ff120a023c0d185c70f921f340508175166e09c44a880fd250e0c8c0bc831d039e036c59cc07b0a812cde1ff82b7065a1bf44154b3385c207c2050c17f01412cae1f68c08964328d48f78ad723de2c761f08c2c961b12442438fb6960b08ac44c4b018f9e2ea257dc8151026176ca914af9a75a0ed257bc5170a4a18ca57ac31b13a20c7a559c2272549240e18d890285d30ba4a1d46c189223ed2209c6c108252a365468ab2952f2a5c56a4a8d87be2a32579c23b003600b411a818907692bae2b08b6887df075c8e083ef12b91d963b2808f22a12b8623e844514192b4e0eb863b03de44648804aa7887a311254bc3e118512a262bf914a94df111460249f18afa52324f7c9ef13e227d605b85c722f527c64f88c8093e709bc98c91c50de21bf41ac8691059a24824f8c9f1103232124f8c60f18b127be3078a7118f927a6223821c91e307846c341d1834a074204ec17f0139238e2ba934e917708646b3485b887e462a3fbc11501ae0cc2217c62d0c5e10ba36ec0bd243d183e30786dd17c631f236ec7f725b61b72408c2cf0f821eca3fbc6dd0aee087c10b8a6115361d846398ad316de31ac2f68c808ec345ec2e2857d0f691b763078c7c8d0b05ac64e46678ef214c43338536840b08143b0460f80262caa2ebc65125ae307433044c78c1e1fdc910819f098e23ea0b4c68504d9004e0b480130c1629c43e19105017a27c44f78bf682d3004c0b48a6e880303e46e342c18b021cfc1cc93b50ef105a620081690346083c40889ef0bae4b4c04780d082d3100436e8b6f02d24f64a8b8743058229820b4c63902d221dc435951714c203fc4cc46dd8802162605e91b28803542c54b863911e22b846138b6f01c648446018877219e21ac48584010432298407f826d043a2a9c6354401a42221dc8c9886b08de076431c849b1ace10dc10e86ff1c0e07c420b80ff05ce0b840b1834714c23e4c49f83a90b1105a6613921116dd059602480ae81ff076490b40138026182c3ae8a5914e1004e537885b146a2b4c54b913f092631ac4f483711c3a08740098a4d14c1004e51a8a97092610dc89f8c6b0faa0eec23e91f529be2dbca5e85eb03b218e490285b5121624344878473219e21ac46b89f513e631d491881ef03e203f405d810702d2) (ReplayFast.packedGroup 6 0x29a1a4cc09069230b2165c56118dd029e08694b28123141405383d701220b2a1ebc0a7021a028440d8a351905029e08680a718120f5c61640a793ba04342828d4713d218e46168beb219e242c05383df1781029e23e80eb0306029c59b8c6f220a179c31689b111c631e24eec0a1021a27723e7c58121d102462fc858d0c9e1f3c90f862d017a238c0c180909417036c98049f18a1e38ec257857902f602624f4c10d16e5277623e8a708d174b6407540a7814e060c2fc9279233119f6086847d0cfa2014075467d821a4b6464645058a0a0b2e08682ca822f19f434581168a0b28d428249b18caa15849ba8c6e8a0b043428249458eba044457d48b9aaa20aec37e88b890f706140be92868baf1284251855c8a9f1f0c3cb87a70f3a153a086ca9b0219153e3e180bd25c50fb6861854f0d210f8645b86c486d3206c535410d821a0da41f083ed0bae21ec40d9543177a0fac602487b90f60fb4aa1894513e226c24a2cc0707d62efa2ebc94507c2175a4a2c36907c2251443d89b107ae2de24b8c08f0aea15524a2c87b19151936047864d24b91e5e2fb87a3298d1ba644d912287db21ec1f684670dd2206c50586e9928a2b52233c5f7214d0fb623383ed103626c45bc879715b10fb656a83ed1809119e2338b7087c30da4aa0836927660f8226ec0a70e0649e437443e186d21e9c43d83e110362de492d84dc87c30da43d3925b07c22a3243dce6f0395167e0c08e4488cf206c5ba43698142004c63e4339a2b2496a086ca9b021906b64a5934c821b06b440d8369014204340d6887b0bee1634328846703460ce49d98b6f0f8e0f441ea807d227a04e609c90e286730ce49d98467954e17dc23e822b0b3e25c45b787c7035e2f9484e933f1c86452489a8119250e44b432b845b1f8a39642338a4717322aea32bc5f70f4e46a22cfc3bb0cae2b522c3c23f1da10da60d680a1021a206c43d859f13ba0da4614844b966a023c2fb87c703460f441af83d50b1a19442ee91a703c22cd422585871296028c93c49dda7660ce248ac1e12aa24a222cfc80508fa08ac88f8b7f16f106b648a85f7035a27742cf89e927662de44d890a713e30fac5e149e98b3e24540d693b307ae302a2cfc915035a17dc2cf8b7915b2429caa08c0b07e22f0a2cfc915035a2b641ed859f1815277648a8c8b035b04344ee847d160a39bc05e92810eb6023c0d649dda766072a48ac0a123de3212362c58d220e190433ad0c32895161e0bd8181250d105e3e2916f21864322086d0ef082e0284086887b0d8a201432886751526068c10691410b0e1ef45bc4587841a2b8423e845b0776161c30f862f03ba27747e1881b188a0d24602467590f619d454946c5903617ec56a410d8142105c08681b510f611f448a86c50cad25161f683f71705245643d95410caf201432b410d8142105c086887b900a11f43edc60b18f91ef696b8c1d19691b160d787c70bee04446c390a30c3e4d8487183d0835b17dc8e187a3035919d60d1820d030645322abc557011d125690a90da87c30f841fb8b90882f028487791ef082e43bc23e859f092a3a8c4d88a0707da2ac456c459fa766550443d410d8bee043224ad0ef1915111e7d48f97122a08720d6c0bd250217dc8e1879d22a226cc4bb83db138104363208111021a215c92190a3035a10f4018912d151510f611b82390655105e0098c7e87df1cfc10e40a187de4acc4f484470fb602820cac4a5092902860508c4715ae27f450083e124c2119c3fa81d9087a45d443488c108321c544ab84170efa21b447b895b0c7617942cf86a30c8e1e5433a89450f7a19a4405952d0d8a06547ed47db87de4acc3ed89e986e202845958ad68fb70fbc95980a118122b5c3ed91ed07ee2f02223c0a1088e3232448c63f13e11f6e0508505963a2b5a264c08f021d12562828530890708740708a66888b075c0ec8b5a87df111c05082cb88fa49f2050ca9b059602842418445092a206c2368a6f09920fbc60244c989923012374c0a70b0a559a222ca9b088a120c16580a10dd21f6c40d87c716a230740d392d70c0a165423e8aa7188a01f489e8ad327e91ba6165844711222de440d86e891231f6c050844709062de431d847d091a2aa23edc0a1092a0b2a222ca9b09062d3c16580a1090611143ed847d044e366a3edc48301420b2c22289e9086e2242222c4950c76206c23e8c291d12058c54b86e88597120c050844705962a6c2228a8e85972a6c22380a109061f6c5bd8b510c0a165423e8b4905961f1c96b81a7183a01f489e93f518922b4e3c58ad302c645140e78227028a531439a943696f710f462442cb88fa18ec5bc8e8902c62a5c1654b49888e02845ba4b0d883a0f42547cb0d16e91f6e2ca8a8f169229da222cb7503ae322c60585df088a1f6c4ae4b49969e2a3a586cc2f1742302a547ca9b151d2b7e8b793f4951f2dd423e8c8b185e2fac43b86eb05964a3c92d85db0f16547c5474aa99d12058c54bced7151f1814ab48227229927ee3e287c102e9224639f8a8e89072a6c24189fb152e2a4c236863b02da206cac083e12a42224460892fd154d2a5e4fd8483088e2b64ac08c4893f7111c0508b751536125640d8b708907028422384831036125454d8ad507ee2ef2241cb7515b205b42414495888e125440d89fb14172b641f689b093f7)) (q (ReplayFast.packedGroup 6 0x17142e386d925951d26166916e8003000466d474596461a9e596881b16610016248820500091a8681890270b363d5a003ce390262001a2c1c5831c72048c7204699863e21722c1c127025a3ab22aec7ef0b8a1b6228cc0b1016a1814aa444e185520a3c815406f80de047219fc33f1781132e0938e58895b299c40e8a62893b1c2c2c180ea88f70a9c1528e9687930abc3b8433f903a2ef2122ce771d32030c7204011802209147f3833f07920a1c80e433f867e09141238fa687930cfc0358fa7009209140088283045e033411c80b10aee132c047803106463ed48518493044d0cfe1228fe700220a7c73e430f85ea423a122c0111f4e09141878299051a3f3a187c77101761dd2122c011048a0a9473142458532004201ccbe705360a1473640118072004473e82450eea0b6c7d38ee9045d091e0a28fb4848b1dd47d3801120ca419c3878fe70d421484396892520bd00463ba8fa7048a402c44b8010848b3e9c01c822f048a0b6c1238ee91cc5091e16d8fa7045e0bd47748e98848b3e9c29082452012400c387869f0e5a24e445791132001091601c8fa70a420f2411787710afa15b42bc80bb08f60c3c19f86a119c6091c497824505a22e5c798447b811e08e44c187050dfa081427b43c99d323a4c4928ce280231484008908a8707398c17a8e98867f3cdc8448b9716ee0912187d02710b20912116c52101763a4c008c011048900e63ba8fa70a420cfc7f3906520ce417c350803920c6138c1874039867e3e9c8338fe720ca1c3c77a83c91e52148482f849d0d4200e4116847b203a1b1c5cb8383111e0dc446d8901095a1dec3c7859522aa41a223dc33f1f4e2b9c1178fa70a2e0cfc7f3906520ce1c3c77a82db0d9e0f2423d852120be03349238f6909c22224470851920d21aac3a5905d10262024578857d0e0a13de24980ea89c30e34a2f447b894215721e4d0650e1e08bc191882520390cfe7d38521067e0f242708f21024e160423d44e1843a29b47d3821d05ea2bec093847b843a41742498489142d0f2610e88970abe08bc1e4900906461c3c4128fce8793087444b822f00720bd46fe8df921121a9c191902d289a1d2444788db0952136c270944d1126234c07e821d1f4e0334412905d0e1a141c3a2848905b248dc20488ef08f611e40ce83c910690cfe7d3852105b60cfc848900b21162794440888b05a224e49e38883205e13dc34c8f389107018c135433f85b608bc441900920061c3c34f872d125e24e416888af289a0cfc7e783231e41220e16d822f00723adc440888b11060b4449c88a7289a0cfc45a8ce3064640b201dc4e30075242609981271e6522ae09f8fa2912f424417a900a904b1b1c455882520b91d2e11c90c329f91d2610e87492122513444b89090e96202482e474985ea402c387874891bb23747e74afb82923f1a573c1491f6929b679482f51e6d237680e82f5205922d67988f391e6e1a9c39848599106229c41ed11320491a661228883114e0cfa27bc323045d13b642c84a881cb1ae444d40ad80d602ec5b080b1015a13b427b81a70bba1f2c45a40bb80d60ac44e74035806a02eca56883d01c90c3e3f49475061d018646e87e8807700ec34c806126760c3a4e7c049028e273a3a4d44d28aa1d2219fc127067d285650a8a6d01022b9a55fc75d15f52a1e02493e288d72a1c5888b1908d62c22543cb13164a11c45854827941e2afc0418a8688db11cc2368c348cdb318c60d83fd288119ae413866b05ba19b20cac58b13d2065430a4b8585e63e5a5c1c0492b492e06024926496ff0b6c22f425ba73e125412d4b7ba33a2b5a5b7c15d03e5029e2cf80a696b739fc91843e18b3e0f825a8c0f728612d2620f83d0949f46e47644a29969228a40428a4e9693020403f8b9e966f058c0b694950c1d2cae3e5836123d103ce2fc81a701e6459c3e5878307a12c763c98c8c960b1f447fb42778fa209da4eec1a903ba314a048c9dd01210fee0a183328123024440c83fa95c339f483084df20bd2a5e12986fd0d790fee1fd8a97146a322a569c0a505752b460bc835724452aee73e81211e512a5e1fd8a9701212ac60f092889553018c3a3c6c704d651543a34aa7948e032497c82b4952f0f8c6144a8f8c824dba546c4a513d10fee048881907f52a2e139892094e31cfc16080f715a10fee4fa83fa93472aac29845bf8ac616fa1fdc3fb25662b621fdc3fb01211d2636387488f9f03bc3e7455b88fa268a182c11b0ab5021e04383048e270e843894a6f85f63b3a081c7c70205045e25081168b2f1ffc2cb4a47827a3f721d1c3a3279527a631d925e8b3f17e42cf49dd903a02424e9c67f1ef526c62aa955a90f717548c04177862205da37dce3d2a96049c717467d9c760eac2d44505913651dc3744469a186274ca14446383ca143c8c243d782c630521adc7c922090d263ae935910f62bea086c7a9285502861ad9222812302840868091190108f60c28e4481233c740868c87021a028423e8a71021a11f4a5a80910a0a0434482808f047a27fc9ac423d8a0a060c2c440a78af227c4aae40918cfa043462380a70a0a0d240c1847d021a19f404880a708c652d45b98c2d14ce067437d90211c7608f21a4c47d021a19f40488227296a11a422d80bd08fa52d41a4910520ea3f0a053c47d0122089c282919f0dba) (q (ReplayFast.packedGroup 6 0xada004c49300110196066830725f1018e94e880e8013018c0048fa7004a019415985810ef1019603180090d324c042c0885e80c700247d3869911de0014012828300c61de43b8855f0e3e0c9c0b4925b0f161ae42b6808f22de1fbc94785f704563ed403281c7049f048c78f41c7812229445078a6102da38520b4c7710d321de41938743000a02442bc856d038e12b403281231e6a1f8462e8c4f02d23152032cf0d1e1e019475641c7a0ca418c79480658d2a1f84032406380123e9c47780250dfa1c1415981c700c61dac2b6808f01d64a7440787392319018e0318fa6838f00940048fa705661c1437e88ef000a0a0c10e81c70ed615b404780eb095a201494e880f01c2463471c8f110e1a2aa20e3cfa705661c14031cb77000e12b2004c00900c61de40a3879a80c70024012870500c31604021c06d0ee90026002809111de009414183830ef21dc43a480530fd20b6c183824f00c200249be80c900ce20dc9e2808f006204742bc85250a2e226c4ee81dd0aa64cfc3198785039100260e3833d115222948a190f70086557c79b8f3519e61b0c004826a8087412c0218f2680c31de400280910e5614840308063067a22a4453914311fe246413593c7211d0186832903520c6417c34a871100c11fa61c1874900a61dc4477802501f600ac3cd87530eb201b419c88448f370aec0124749856e00921c1c8ef004a1bf4382838300a61a74183839501d64a743ae872d901e53448c644ed804a014c34e83070e0a13b2395ce7d1d3239dc19e88a9114a229c8a190f711fe33cc00486a1a78e09aa34ec705154e03ec06684eda82a03aa1c1c0250e0a08bc0668383009203ec03684cb804a1c141ca88ef01d64a7411786fd101e0b348c6449f920241821c1c2b500490cfe1538abf044d0a9e2658fb4852b0e0c73e428f89c6564c3f44025804a124c1474291809a4e920e3d065203a418c79490350d2a071a147c005050f02445d34247976615842da4179934246b418b40bf8fc61f948f5851881330b6c07d4045817e0a441478e96804b0094022809902f21de40a58fa282f30264012804502f2493c35782470d3216043ba871f067e50dc24f8b1111c1091e0a28fa282f33e9c7e7814506f90266022901d054a39b2036c75d01d501165928025051a0a1c7f3829520c6124c92786af11de0014048804513b6091c34c94370b022c443ba871f15bd0116123833f02963ed2012cb19013213b4736804d1b06360480e902d11de0a9c81586af181a493c16d8371008a1f5438180b5016214649d980250fc645bc9da90310e1a1a7439589331292237c3cd877d0d420e8481140459632026480e82a7205613b47368493008a3d5c9ff903101d628d442c4045981a0b6c357902d00da0c1c0bc901b115a1c441c9870b204e135c022406d8d5e01346c18d81067e13d405a80b123f63e8c03681c889db0264152901c8133124c04c40458d3e0114276872c81332c6404c892f051a1a6459288ef121236d46db804d0d5e303438180b10a3200943a4492f81322c64592828d11de24246da8db7009a33bc3578703060e260c0588519004a45bc3a9832e8e1f29540418c5081332c6404c828d164a0cfc4848db51b6e013435784f5016a02c48fd806d03923ed219fc8ad0ef20e4c29a409996320a3404c417999de1dac4e783071571026604c8b2520ca0a54831876b09ea0cfc8334099964a22b43ba877907261c3c146877919de0c1c16d84d713a20134477906520be40d434f87110e5a24bc49990f721ca24c42548f29008a03249f18f6902f20264681888896ef39f48308ef3025e12b2592c28d052639f257fc61f15fd2c6658c901d05323f3a58cc287051a3f9a144c03905123f9a589c6b9059d2c462fb860121f9114630e84509613187492b4afb8c3e4a52578c6af059d2b9e03190ec95770c5c52c885c950712b454185670ac631da541ca83189615946264a8398de20746364a6d8df2181454141c78fc2071a150c375071a3dca14fc29f200e0aac731429f853e0a8474b481396fa156c1f88ac2881716342054747a5b253f44094005800a1d743a38a9b142e124c5914a17a50a2cba4f2ca5514ce2064535474789261d1c0024981a97231b2144c2891cf9249655d8ef292130a54831490182523ca20e4c1c903821772477c235047208ba470c23515bd236e00f80170165234e3ce8e4e8e8f1d743a240078e8e001a45ad2db130245ea457cb23165e20745964897965e2cc440c8b229127224c1428291200d224e7e7829d2055039611a80e486d329541b48a62911f08d48ac940891133a8c4fc4883a45a082a256c4ad14a91d1e099812d1e151c3e36486af0e151b1e4848e9502563902265c4cb1e3d0fe65c082bc80e701346b9401183620f4a002c011046a1dd43b880050afa15b40478072867f1b1c19f40058926001219fc70f19de148416d830720be40d434f872d125e24e487b95251d420a4c79489831cf9001600287750afa00443b8906520ce1c3c19f857d05060acc1578e7d203a018c3a3433f96460cfc1fc8b2e8e8f1d14402874690bb0cfc5d348598fba318c5e083df185900163ba857d0ee2004411a856d011e0014039d1ad09261d12002c4930eea15f42b6808f00221dc43578235000901be08e806f00e52096139916c8f1f2dcc40b8b748ef7) (ReplayFast.packedGroup 6 0x48e3608a5481b3009c0f340a9a1ea4d943194047845a048c1fd40458926001439f802b0ebe023c3ac8047064e001438b8045015208d435a804d2752097c19c806c8153291c12a404580561d7c0478759008e00143b487670e2e011405482350d6a226c1c2916f06120c5c3ed8339251e4c4c90a94a7000e13f44c08ae101b20444112815481b3295451e8a13091203621c2c06d005502a6002802b0ece011415c8316808f001439f80eb000a02a435a823500561da414287170eb2011c02693a90672097a023c02b000a1d9c07580a9046a1c5c3b482850d6a45bc44d83090fb61d64022831706724a3c9899215294e071c9808a13147a05bc7ab8f831c9a011c7bf40a9800a00ac3b382b701510c262fb879d0fcd06a60d4951c850b12842518556845b0c2475640a9805600143b3822d062d00ae249832d000a00ac35a8285015100ae054832d000a00ac06982850e7a111a015c02b000a0cb405482390e32175c15b86a900c500ae002873f00550a161428a5907290a1611c937e8057001419680a90e3208e4223802b019a034c142838510ba46b47d5438580560e14327822d00721aa43b6918d02a2203c3fc916d291e1b340e488da888f4b649f9428581524b642eb821d000a0cb4054871904720b6486c8285235a08b43bb857906fe071c517428590ba12b41168335050a1db41fdcf29024a4182184cef302563c2a054c49308f602a4196800507f60c2435a8719047203ac444916f05760134223826288f7124c05483fb065a001418486b504be01340228316888f157419c43fb81520adc002873f043a02a43bb85271db215b404785790b0208b439d832d0e3208e45ab8a2f0faa45bc9ed80b515de038476a869b07f5093e1278fb487f73b845738e3881530cb405480050eda155427b822f86121aa438c82390e0a1bb48b78fdf04be1a448ac80170b2e4fca091c13102463cca054c49301d6111c002832d0e3208e437680a908f62d7c24f83fb045d127e38186a90eda15548b787050a32012439f876d0aaa08743a28a3700c10a167798ee1050a3b5224ecd5b1b6a0bcc66d4447888e00e4249847b8e0a0c5a223c2b500722d5a1c1c04d0d6a08d412f93d713f61fba1a2c705136d01160228345203900060008db4868b01141a2437d85c239da1a2c4e11cd90d062938776867f3ae4784859b1e250cf664882b381c23262003c0071cfa3bcc0979060852b0e54102428984aa03dc2234063a31a018a135c567175d09863588ffe848b566c764422f86fa3e5a116c893203a4eac83141dd8e7e001201cc289007240720bcc77f260902ee5278fb4815b1b54a23400988f6418c1558e7c800b124c05d875d015a1de42c0800902f202ec192822f055a1d7c0478753065202b40028091046e03ac52a925b054e1ae4115916f27b505e605d875d001202ec0bc800901760c9411780bb0ebe023c3a98009015a1b4c075888f059d02b600480bb015a0abc192822e815b02ec00480ad02f30c9434c40ad81761d7405d8009064a08bc6778179001202ec194876b046e226c07b859113a2027c02980050122002411b8a55015a049e363849f1cf902ee3b887750176160409341418d5e0abc12f801500ae478c563412780121a647d38323000a024409381c714a9049e15784f5009a4c3205dc7750b02050409380090ee21dd405d82370646175ca9a833f095905063b88993028105e637c80ea8283049c004800501221dc43ba82b300ca02ec73e82951cc60a64116412780121dc43ba80bb0d9e00140488237045e0abc0298cef0d5e098416d8a11013e049c08f89710b0a05240a0870b235a05e44c08245158a02140ee4245a1561814939839683bb39f41a08244824f1dc4004822f055e014c13086af0eea02ec11b833d04d63a640ee81271246045c9438ad113b9049e832800501223cdc0938a54867b0cf425092d3011d0cf6367823722da1cb2135c771001208bc157805304c208dc36786af0eea09ac49180710192198c24e8889023a1f1c0d88b5284d71dc4004822f055e33bc16d877501761484002809104d60ace52a8579062e020c4c0426b9cfa091474d8e9311461a7c49c873083bb089c7e340c3817e01f2033c0152b45018625691ad06d1009610280ea801301843ea8009205a4074012828300ce3b8417d82b3205620f434a826a80cf0cf402482b300c200248168d831b02001404888ef004a0a0c3bc8771028e1d2403280c3059e4df406480670d72023c018811d0a2e149444d81dd09690cf63cd82b380c21c14012426b9152229c4a388ff278e1b8a061d01d20360b8c7919137018501862498009203a0014048802504d6018434c8fa71dc20acc81587790ee20c9c3f08f2302461604529406184d60024816901d000a0244012833d20561de40a3874900c2406c3f082e3043a092c7d18bf30456522c7ab839106ee40c41d19022867b09ac00480250566237410e80f70012009413582b311ba087438388ef09960e54075876b26a22a0c814426b804a09ac15d406180c20192135c0091cda40b480e800501220094141833d1dc204b417d8345114e23fc135433d804a1bf40048e6d203a23bc15a8053067a0e0c814876b0282019434e856d0496023c07580bd0e590e0e09988ab09590cf603084ec84d71cbc3328732838f160c49241698e0a)))) (q (q (ReplayFast.packedGroup 6 0x1f7c915429f8c1e0a7c1fa8bf8853f05b423e843708a6116425880e103d621a4867934716d1088653c8b2f0aee45ec2be85c70b9208845934295a20a205431687f9017a1d5433381951555088650e8b290102158c1f48b0f07a2208c90d80b482371304040856311e900f64fa803d0c7e38142b5865f0442171408d8dbe807b0a24632828925b6088459189e50afa48644f7858b011e15dc5628c6318ae31440b687b90ac602042df8199183600f493b87af03163e2a144c091142d0a1603580b284c31fd420c424f99aa0b9c6a942318cfa4c32116c5e502da45740f541e78bca2d640b6915c83bb311c56b830116e5071e5528ab4836306d448f83e51831065633f868d0f562bca0b2cb73185a4bbc62341558372395a0a0ca1b14d2288c1808a48825f395c7de82a31f25030e0618c6481e32d8c23a8c1a818711b45b140bb957a11cc53f40ad873a0f42038c39d2389018628780f1112101161b28434807b06bc591863b02da17c44eb863f0afa192c21b804503c2115cac3835517ae295407081eb10da23dc1fe85a113d22e9c3c584a504ee00f47e0867515562a5a022cb230c7605b4323843708ba30d439f87f503b207bc436887311ee0652015c081164d009609581311c55007e0978eaa801f247c2084009812229e2002c0090056003c0128071046e0c8c249800504aa20dc09e93c5150e260c301801f01d628d405b85db2809007e09e8a87046e4f140248837003e069c06191da803f04f454390bb288d0016015800f004a00242498005003e28d405680b6803f1ad45b28737009a4fac038823701d622249eb8ade8013124c015800f004a0ca411b80050646002468380bb27b203ac55d8889053e1c0c4c0804503ba087400f808300c1011609f8288801302ec249802b001e009419493d90646095407587c7157600140aa913f1cca00244c0876d21fa2b8424881dd043a01140428ac50c0a05020aac00f005600941918255000a1cfc9c140bb801e00ac2498025065201c45638009157501161be8e7c804b003c015800506460ca401282b1055a06c2012c00f00560ca42498045046e001405d82bd0d521db42aa8024817700ac11b80050d6a01ce14a80ea808b3cac007802b0652001415787770a4e124c0228073017611fc52a40738056001415782cf0e7e372c115928f0bb643aa022c02b001e0c8c0398115011e08dc0028045040a1ad49fd4045808a13da039c13d055a0952022c02b001e0ca43828faa801f0114007802b000a01cc0aa8493038e341c42e829f02ca079c035804923fe4c3430180eb25b22afc51a9405277a37cc0d089910179071e0158237001e01cc24984ad02aa071c035839501d628d414086770409079e1188db482ab01cc0228005092601b43bb8527005601cc249806d01d62afc0aa82ad072a08dc00282550e321cec9aa4155801e12b411382a68153171c1e04073808a003c01580a902aa01ac0e491ff00e5072603591db0c0a407c1404073800a00ac0aa806b0152003c02280730bae0e0c12a8719046e048c05a41659bee36dc14e8d5c8247098453e407380d60c9458f91db23fe01cc12a40a9808a003c015800502aa05943bb8527000a00ac11b800f008a05540b285d704e61ddc24982cf04c20ab412a87190d2245bc2c88781251e1fbc2e1873f0a2a148c0548ec9049e048a0b2c2cf055a09c411b8769064a0a147e88255251e44f40b241b18eee149c12a4155808a05540d88341000906c600781550926071c52c836882ab124c00780050ed21d740938368808b003c01580050ece1db42498045095a049c5b093d901d5011600287670bae0114354802b0d9e003c11b870302aa01ac05a8b61068a01f4026804904aa1c6434887830e450556002876d024e00ac11b87670bae46b4249800f06d10116007802b000a0ac4249876d0e0a049c256401f83ce39f2007c155000a011400f8d07001e06c43bb814702920a7c24b885c8363055442b802b046e001436786a9036245b440787c9155506c627b800fa3de003a03ac28715dd003e0aa8005008a007c683800f0eee051c14f8317003e05544838776801f0014022801f0056124c00782790d9e08dc39a87c70d52215c34880ef01ea2a140d8836307a1003e42b8d07062e2d8418586cf050201d400786a9046e1d140488735155645bc2c8840b0bba29b49d687e50772383c5fa4155800a1d9c022801f1a0e1d740aa806d03922d5a0aac02b064a1d7400287670da61c5c42b8045003e341c11b8493062e0a7c0358049028a2c7c9eb95850f8e476c91987e70d221e2c8ac87830f3a10ac3ed818b1e8605520e4c497028a0a7a00fc22d0bae01140158237000a072451a8385040a19dc35a828104aa007c2234385845a00ac002873d0bae08dc10281c886fb0df471c41c9845a3eac0ee821d092608b42eb8045005608dc00286cf0d521db40a7815100d630345b08255093a329438c892701d61c0c97284d50392236c9f988f1044908b6022802b000a215c3b38769029e01ac3ae832504aa0e0c27b406381221a9a022c0451f56011442b802b046e001424987050d521cd403180ea83cf39dc16e8e6282ab2c1c55689af12ae07645a54045800a1da43b3802b0da61c5c42b8237064a124c0368339008a0af412a8145051101161569313029d00ae015875d0089) (ReplayFast.packedGroup 6 0x37401e8c5e81bb1f5406883ff17ae0b2421b86430bd22c8c4ed89d7186a18e40ec84cd034624146a3837d14aa159432a890b121a243c43586eb11ae07bc0f8816301b6138462c80df183603742ce84a523661cfc58440dd9646059c2c5859b0f1a1e4406e40df8346487c5808ad10c621fe43fd827b04f2082c348832313a5037659180df01ba036c46b88ed03b227544eb89d913b62f5c21b87bb033e18443f984c7220a1afc26287c902ea152407e81210416139c2228afa833f230446a8507033e2274162841b08320f1ca30883489c317e43208e3b0b56314425284c1290513363ea80d1007a2b1457e83e91835132e2c08f1a896b024459644458af231421ffc0d105b64b6422e42c3a36608143ae947e842b00f4457420783321eec494419583061112068c459043a05940ca89ff1406081c0688b72840f065451a8c2d165e114c623803d190e18e40b2921110ee21ac07f951714cd06560b28453040e2c5c0ca9517143906564c3898901a22b7451a8b0f08de00f45969211219e242c4c48987032a183c31b93f912762ca491d8b26840f05942298215146a545c31c84372a16081c52589cd139630445ae80e1033a075c0f8886910d6433c48692b7127630fc91d8c3a840f542c2f48639040e289407f886b121a24ec32a8b690aca51bc5b64207886e07640ca860f05860674237820703210b0e52180e1040e332a10ac16508a600f44fb89f901a22dc410a951714c5085601e89f913ee311451a8c29242221dc43580ff0c7602a43074195a36602dc30e8d4882cb059453c8b2f146a0fa45874165832a114c0b28ad7042a47d453f4215957a00f456a81d90bd218e43218979146a46cc05b949d156e50e43f9860f159e11bc908858b204221dc29e8214840f157c1034165832a114c21b82c31a2a18e44a28a35016e183c0b68165054e0fa45aa439d87520e9c1cd884c86a307540ec933716b90b0e01e8c87007a28d41a841e78c82079a05bc75d07fe02a63ae91b3016e081430e80a8840f21d43ae83fe83cf12dc3d491630b620e749f3419588b208740ca8a13032a2b5c22981e70c7217a455e80ff10d6243432a826d0aca2b34a378ace83cf00f456a419583ce114c21b82c3011e06541038a4b0bd618e4161808f03b225cc52f8a5b040a158432a890d10d607bc60981630c1e11163209434840f00f453141e788a610dc07081e70c7212d410384cb099a30e4136890d10d607c47d28444899b26342af856713c221d2265c63901c210dc33e946f002605b40f5886b121a483c2b28c78840f18e40708453086e1334265856704da02044c6890d122e21ac42a81f1026e075c07e820716b9132e26589e30ada21d2266c0e1086e19f4009816d03d621b447b87dd245512d60708453007a10dc11182c3011e065426684e10ace09b44c68917187a215425a957e89c3319c5228c38899b0b0c31c80e10996159c1368081131a243448b886b10aa1d341f481af1821132e61d8a4518d10b0e3ad82c325a5065633e8a9d032a08120f3c03d190e132c229803d188a27dc4fc81d9099a31b404081e7040a19049db87a9096e31dc8b185ed26662dc20f3c03d086e183c14f81e716e2066444c8c28899b00f44fb857910e9132e01e8c87007a088c2298c4513ee27e41028a9d18da132c31d83490c1d132e04080ff10de214c1f484cb0abe1d74681877527b2205439d873513764632265c0e1026e12d607e8abe8963075c8e08e7912dd1286884830a87c713341ef83e315d9127e90c860e8923075c5ad447f836a28540418a7488f703fc73c92b088db02441b480f11d89111e23a8ec487f72e9c1c2c3e5183506d60da807f1429087e3fa8b16842b19240ce87bb219a484201ed2b3042a00f48cb821f070729e41a0c0911589085601e8a890bfa465c10f821506172cbc0488c62842b00f48cb821f042a2a242fe84370afe48644f7830b0b8e15dc925834086fb2ca40488c5686d32d8c0488adc868311741cc90fd14e10c2e44b809116c60a9e3ee89ae854720943bd429595b2206456b403d953600f2110d267101216ea0a0c9af0c1d046e07085f4807b1d8408d8ad7007a046c509403d9e3a050401e860f0236088414a85771bda0a8c55e8aad266a4e8a151c43708aa087432e8aac852b088401e860f0c76046c2bb843708a611647d88ad9157a2b34567821d14fe02ec0ec856301c216ec852411b9e3a046c0a0c08f0c7e15dc8bd857d0b8e0a5208dcf1d0442046c0a08a5d0aee319c040803d086e183c14f8fb116d50a7e0eb819703cd050678e811b044200f414f8fb10c1e10dc5118141135e114c987429f844200f4307811b02da15dc21b92db22f6085c2e385c9053e0a8c47c887316b207ac0eb844501c211545a342a382da48acaa6898b18dd0a7e0b6847d086e114c22c844509622d64070886910da21bc867886710a64f7c5b38563193a473c985921b1679046e110811b14be088408d803d1e3a15dc96d860f08fa10dc10b829f01020a8c07084b108b20fd45fe42a3845a065c5b6411b9e3a00f408d92db0c1e10dc10b8a6b0546114c98783f5135e2d32151ca250602292a08dc11b00790a7e10b829e823711f42bb843725b645ec2be82170be6183c0b6829f023602042b184a5054621b40f580db01c214d439f84b0854717c446b88f7239a)) (q (ReplayFast.packedGroup 6 0x292c4328c10833f18dc2ef901f0fea11cc0cf819d08f6258437f902112ea25cc3a182bf0abe0cb41988a2d288d067e0eb86370bbe290c07086091996308c2b390f1183d03465ae8a2503b2038466585650ace2db48788b6880bb545c009404f8026007401e805d08ae114c0f085fb02c22cd4ac1821d164629541be80fd01c2159407589db0346275c944817f009e43ac59c8c5880bb007401e805d01d60174591863901a2295422e89d713b6004c9d984b518b21b6c38287030bbe2e9c628870f0ace24ec5e7890f19b20df2068c9d713b6004c00e803d0cc203aa02ed50b0027206c00e803d00ba03ac02e8ac50026306c0cc8b23086e03440788b6308da067c4d640d180ba004c60d8ac5007a034461a87cd03be07be2ed896683bf0f945d340d180ba2b140098b23086e034409dd25b07f503463c587a70591017600e803d01a232640688453036a004c22c813b01a2017431c85eb043a114c21b87f503aa0664238881716e60774810896108f6183c3a18a670a1619f41658c7883ab205c616405d88b20874229801d007a47d402e81b5902e311a02ec817192201744c640d18276114c00981b5161e2c5c2388989130e116410e83e515de496c38280d10f3e0ea415b889b04e61ddc3b891590a4e1c644cf41b58276114c0098437036a07545ae8c112872111c23a89ad2aea183a0eac1b50c7204ec22c821d002610dc0b2925b03aa11c40ef83e5167e11ec51741df886e11640b282cf24b6114c38183cf07ca2cfc1238bae83ab18e45aa8473166e25620dac13b08b208742298013086e47d40da8c111496066407083e51736496c38287a70752183c15e807b045906d622c821d086e059492d82cf0e0606d40ea898d07ca09aa0eac3e5145d06d65218a4d183d04ee22c821d08a6004c21b8abd156e29e43fa84710c72076440b8ad7027629fca1c909b135a11ec4b0887702c6284c3a1850b2ae62b3c30785430b16177c590413b88a62af40098ab708e2116453c8639102e2b5c0ec87bf0fea25e44bb821d086e47d450980ff10d221ac460895b121a0984405893b057e1d0c5668331065a44f43818119098e15e47e84015807a3262009c01d007a004c075801d007a114c4d5801d007a326409d803d03f2114c09d80150bd6116421b83cf102e2dcc0ee8c79032e11cc30790210cfa0b2a09dc453003a00f44d5801d007a005464c801d08b247d401e813b0c1e087433e881719222934637413b807a10dc162886b121a481440b8c9100bb15945e78c78802b205c56b4013886e1f1c00989db13ae2b14591801516c6017461a835523464f9c0f7886b121a48142af913f27ea491405dcc510ac20df202ec301047900560098b23158a275c4ed87c7007a10dc0d7912f1b0e2d4c1ea83d108ba30d430f81d503be005413d83590fea195c0ba8c59058a21a44608400802700f421b845308b244fc24c95410c1e18dc0098223079e017458b8b5d157a30ec09d8c3f03ae0a7c2488561199601ec07e8a0a80bb114c22c803d0932004c11183cf011e55043079565227e1fd405d805d164e2ca456e856103b611cc0cb81908177114c22c803d0932004c11183cf011e550430785df2aca44fc05d8a7f14f22b345678561204216040c98487073e54ca009d5410c1e18dc2ef956508b20874229843703ea47d40d781172a660e7c243855f0caa24344358013162e0d4455e4013aa82183c89f83ad059e1b6cab2811717ca550430786370bbe44fc5e784870abe1954486890f10d6235c0098b27143a2ca40da91cc875b29e45668a1303b20ffa11ed54118b104ee1d68b16826b1cfc07b858115f501fe03f8335027614fc09a4185830a08f425c93e7073e16c225ad3db13f612d2270c0fd057e53fa266c03d0e89131e92d8ac7059d131647b8a8d0731130e302901f23960b3c3e086f908d10d4e2958bc4809f068c3d381830c7a43ac1a9804f251112d6302901f059e534c3b8441b898614221d3c03d19210e6e1d483a7059e46c460690ea86af1b4c3bb410f8b021dd43bb86ed155502b62b090b111d2483a02ed5410c1e1f1c24c843703b2059460991b1059e19c4434886d015a1be41a3835707360d6446088f70836226c4f482bf0662129409f810f02860172243c2cf0ce21bb437c835911362aac3ba4445931a05942b3925b059e1c0c61083e517610ffe0708486879f1d7c3fb88e286a305b460981eb06a20384525421580fa0e7c39141658f161e9c62d860e81a31e94380401da3de0074036c09108fa085200ec01d23de034200ec06d02ca4e3401e86050f8644f48e583ab079e00745598d1513ae2fda00ec01b003a2fda1e7c7c3227a4e3430281a31ad607340e78bf7041a008c00d80b0878f3dbc836859b20e50ed6591836918b2075c0c842a3a5aa242c46081d9079e332a0b2c165146a2b1415183fa86a708ec11a83b480270b1400942a3854605968f78164854701b43e183530e0a496c8f3879f0f4a2f243b292a12502271c151435380da2b14737925b0f162c8c21b82c983b2255c62c406d80da318a162c1d9182507be0eb8e071826067e0b1957318b1037e193831c80db1f54068803d00da037625a8c5e80db20742f487d501ba03441ff821d06d2115c01e8b23186a0d4c0ce846f2042157c0368f1a81bb00f406e8091165a207406ec7d501a2) (q (ReplayFast.packedGroup 6 0x121d9c091054600145068385887e30d20f7d505181104ee03881ef0766194c1158385113225ec09d83b706160fa41a0413b870a04ec73783ce8277004c32980050682289c1c2816d0e7e04ec3c587a50f3e38543b2855f136104ee1a0816d012211941dc813b14a90e1632980eb0ca602445628a5507c60fdc30587a724b60e1418b43f78e7e0f8c329809102da04ec85b89808277159c70a878b02750f8e31c86532a8244fc3ed898102da0ed62b3808112763854487878b11ae219c27582ce876725141da439380261cfc07b83990b021de4456831f07660e4c44343b5876a01c432980ea876b47bc1da43cf812231621dcc09118a10ed60f780710ca2024475189d7076a079c30543b78122306a0f3c5f70b1a04d426591070c82079c38e93f4876b004c2ca873f01ee16041608887063d0ece00993ec83df004c0f78a81076507be038865301d6194c1d9809100e244bc1da87cd183607bc1f28316876b02440388ac4876702440388bd70026194c00283b18122110461a405d80ba31c206cc0cb01b10ebe1418812806b048401a43ad8b2a2dea103c4a3040d0eae96b844a83bf0bec0ef43a980264eba1cfc0131f5906c61fb81b0870f2a8c55241c7a9ce071a150c38705410e760098b7e80770aa401d439b80262252184c7c106110d463e088d2868f004c1db434380260eca198c01307710b2e00983b08593004c1d742bf8026117a153c01308c10a8e009845a822f1a3c08b427580264b82139c013280d09ae009856e84c3004c4644229802608a204fc013013d091e21e8504847b10f437442318b9a105a116c02908c5085684c8598840f167c4f841fb834e1ef2089d2d70225079e2e9843883bf4ca453741cd8f8a471a0dac01304e9067e00994128333004c8634185802636ea0b2c89f1141041e98f882e820b02441f140ff90024ae2068d32127e62d0a038c0130925013e2208004803b17bc5ac886910da219c47b858b02da27a447d84db0375004e01e801301ba00f400e8013191610dc2298459188a087459687f5009e298c24c8071041e2dc423980d1185211ec37f89610c6a18ec15f87430c1e0cc42d6859f25460ea44cf40d1807a004c24c8071041e2dc422c804f165a087453180e108a631140ec801d191610dc10a8c870f7201fc43480ff03d618d431d81630c1e17e42d6859f23c60e7c8e28231079901fe23987f5219e23044ad81fb04c23f4c4054071807a004c03f860f0cfa31b401e801315aa013c53180810bde01fc30780711852066400e8c8b0f7e12641118bcf18ee0344303918f10c6081c0dd9575190d034601e801315aa013c53180810bde01fc3078071185206645968453188a076421b8b4502c655cc1f48c8680ff00f40098ad508a631140388c2907ca2ef4596843718b60fa43c5925b190d01c603f860f0cfa01fc307804f007a12641119541035e00f400989f913ee19040f3818516a6171c3e887cb0d222aac44d877124524714038839f22d101fe027803d0932088c0098ad508b2298c5968453188a076400e8c8b0fea087421b8c5b086e2d6443788530c8e18ec2c5886911aa038401e8bcf18ee01fc3ee8bbd17ca321a027c03d00262cb42298c4503b2116410e801d191610dc8fa8b7108e6013c10c83cf15aa31dc1808bdd101a183c43b834710d6464c130867d18da17bc26080d118522c843038b331b710346aa091c5190e0ff45de404f802600f402780bbaa2e2b52027c013007a114c622801d191611648fa8b7108e62cb40ec821d086e0c045ee860f10ee21ac8c9826129be19f463b8c6d098217bc0278c291642181c5998d34809f0e747db82dd1f31004e00e801301760074009804f16ea3194229845918920874598863901a229ac07f886910d6433c4869211127630bc638913f191a17a432a856521e231ea068c01d0026319406880f1aa2e2b62068c01d002631940688c8d023e013c5ba8b3108a611645048a05086e065c153860f01e20f3c63d867d18e215849359399020a041c4ca83fd11520d0a078c437003a004c59880d1191a013c5ba82a70c1e065c2f4863908a611641e78c7b0b0219f46388561241e370448587d7231d034600e8013166218e422c8453189210dca8b8ad902ca496c1678bc30db61c0c6388085015a0f3c63d404f803a004c02780c398ca02ee0488b3080bb257c63d404f80260074229845918920874598863923ea29ac07f886b121a013c64685e90caa15945e78c7a809f00740098b3123ea29ac31c84531892116410e80ff10d6243449d8c71086e44fc3818601227a111416785db15b20eac10781cc8027206c009801d007a10dc027805d0186115c10e80eb16462d8c0eb8639169e306c078819d213626b443b816310d607c40708a552766537c26e80bb0769030e02e8b23009e2d8c4eb89db0026007401e843708ba30d406187f501d64ecc25a860518b21be456f87370ea61dd42af83b5054606741d4807d18350176027801d007a114c22c821d00ba034464c8941036a075c31c803d086e11cc40b8c9101fe21a486788c1298625bc13084e118f10346027805d08b2087400984530c8610dc302821527660e6c307858b0bbe18dc068821f162e287456e8b0f08e618240ed87bf033a426c37f8b2910f20afc3af8835133e1a9425f947881a318dc06881d7033e) (ReplayFast.packedGroup 6 0x21b415f90cf11ee48448ea8167148505c6a8b8a3c82c3183c2ef807d00861e2c9d18a3c808301c40e5807101ce183c0208a3d142610fc1808a6a8083183c07380710ca60584002843f08822ab40208c0a82c307642ef8639086e0afc0b08173238221b447b91d502cf12941cc4161955a0c04605411b8ca6013c4cc410b8abe15843ba875114bd03fe11181d481cf183c03891ef01ce00fc2ef80ff16ea28945a68b5521a2230c15f8743099503fe24c807d04321e2c9d18a2081cf076401f8653169a289453f843f2382001443684c5057d0306224821c813b004c04e8219117624fc12f8214808311cc3fa81d90bbe162c31c864302da2f740cb85b510ee21e443586eb11fa219cab889e9018206ec02084df01ce2124872922b0d4612a2021c219034e54c48a2815d2a6500fe02192d9007d010e0218277012230d201fc2770122275c01f40c582e6105a058d13b040d00fe329827701d609dc75180b1007e18140d18651012203fc52a810b0b1a031408d83f6822f1dc43d1889a818b02c413b809101fe29540858653076600fc59a8c572b0603f45fa898104da242c48688ed10d61834062410b812209dc32983b3007e2cd462b85652b06046407e8bf50c0a182c53b817325aa38546e7890b121a1e2c25288ed10d6496c8d78417050208749a687432afa15344c084bf0e061b9207fc0b104ee194c1d985fb007d031613b803f166a024462b858d2b0603f40f081170c0a068c328863918a24f043098a410c82441c5eb8231035902c601f8605203e09dc75180130086068c0488c3502c2078455880ff02fe2b7c8ac82590661010e021840904ee194c1d98013144e0012021c65304ee10241d980b10086194c13b803f27660e541a440b1807e010c329827708120ecc9d980ea8087194c13b8409076602c43ea8277018a0ee4329827700260014564873f0af2010a062c0b10faa194c13b8013000a2b241c984ad012217a42b3826d121e235c3ea80eb072a1b7c161885c8163042c13b865300260014564803f01220c2c4ed80b10e0612d2058c09104ee316413b8653002600141dc826d121618e40ec86430b16024401f81a3060a31943fa88d5121a21ac0b8890f11ae1bac4ad856715921cfc0628c1b0f7e11c440581670162058c5658dcf03da1e2c25280db24b60b3c29a8ba70db615b404190b118ad02c608f865300260014204803f0346194487580b100f61e2c2a081e91c29059e3a180fd0a8a4b9462b40b1a4b602c2062c26d121e235c2b385df007e181413b809113b227544ed87c700fa476c85393f50f161b6c5d3870d1c2a020c0b381e90a8213a485880c50835042e13b86530026001401f809102162952103c6030af2190425785a9040e14cc95389bd151d0fee0c1826a87ef15e432084af0b52081c3ce89a287c7004c54a43059b3e2fda0fdc23b046a0b2a058c60521d60cc41a1804d016200841b785910f825522089c1a3041a450432881fb183a044a085c40901220c2c513843f0c0a2fd44ed810a858b18e42b3854b127509dea85803e83ab004c6b38005043a1104525413b8ca626aa08dc7c5240d00fe01f813b02360fec048803f1589046e32983e3007e08ac09d911f076500fe09d8589007d01762e387c91d49013e1ce804e807f0c1408d803f00ba0f6c09bc1d5185d017601f8305023605ac16281e10ca2017408b83db04ee270492d85470f16087420b886d11ee04da13bc3db07e22e5202ec03f060a046c1f183db148500fe182811b02d60b141f1813b007e09dc9df805d121a21ac206405d8c72483c136856500ba0ed640b8c7884ef0c140b5913f17ca151c10e841710d624341f8826d175d00fe0d7865319222cac01f865319221f1ca99897512e6062c1fb827724b6124c55591bd08aa2c34335821c82370b140f0830507c604ec3288a3d03de26d44d9811b17da10f490283e5121a2e1c375925b0f1604de91583ff0c1d046e31c91a7227e03f45fc80810ace24ec48b88550926046c09b403f8b1a17dc01f42c5860a0f8c09d82c5088a10e41da841507b63042222c65319220f6c5218be507ed0b1618283e3027628f40f78bf118161fd41628bed08e21efc21e9205131a0f94485821d170e256c382880b0e862a6221ec5670aca2fe44af8bfc858b2fc431c82c5227e21ac5e88bf8882b33241ed855f0ace270c4e083f1183e10545ca443987ea194c6238cc9087e157c2b3800507e231bc15f8b570e0e4cf21dac16b0c7204e489f860f08720ed461d44398bd633249d1856707e21e2c92d8bae858b04e4249860f086e0b121fbc3f1145d0c1609d858907ee51f41828977022e078432883fe807f19440d787c7227e4efc01f430587c6284c09d8aad07ee183c0b98305081b103420bc44914f50c16435890d060a4b52206c547043910062c6840c860b157c2b28305159d0ffe2fb8351203e1b121fbc3f7027616221fbcabd07ee10041ff8ad907c618e45098ab723b22314489887104da305456681631c7510061ff813b28fa04e60d7858d0ca217dc3e39533227e0f5409c8e4e87ff2af4a3e83f70c1e0f8c329843f000a05cc31c8a13057e3054435873f121a42dc1368acc87ef04ec55643e387c647d409d83f687f70244a5b8bf487ef02445628bf5012252da1f1d1f50ca606bc3e691f50276194c1d943cf8892))))) (q (q (q (ReplayFast.packedGroup 6 0x521c8ec84a516da2d54a39900c809f010408f801d007e194c027811b139a0642027c641015255b45714041803a010402780df12e625d451e807f017a487c2b98a4307ba299a03fc0df008200744ba8653009e010c39f8973014e296c2f38a4b147a10fc01f8a2503ae17e431c8c9114d6441c80f847306a21a4408590210caa16f403f890a81ff069c3e3917d214e1c8c0d58cb9261a073a06fc653009e010c020809d843203dc39f85810732132c5a8943f228e037a027c01d008217e432993b3032a060c69b809d016e3242020c6390082013c07f8a4b142628f442d83db14d61b7452140239f6602f43e1921f2532008a07fc65300861cfc00e86410b0203dc1cc8135099625f422894870a6e12dc25786210a1a03fc0cd81930275066e07b897d016d064e0b081ef28fa066c2b08cc881ff22b42fb8bdb228e0c7411c88b31d4e45bc9b1878880870afc02181dc809f00fc32980ff003a194c001821d009e27340548191816e04ea054d1072a821e9cab9925b073e0d440be836e8007160400980f700064fc48d5873f073225f40f3824b0ef222b425788d080830074320803f0ca629fc5ae899b144a26740208b4d087e332400282bf01ee1cfc1cc9487095e2bac5b64041803a00fc020800303ce02a43c740f387ae03ca011cac10eaa1f0c883864f0c820644011802d28c606cc71d84d50815064656085f70a9e4d8c8b540e786420c7c12b882a8183008414b40438182001200ec01d0c1e177c01f804306e205cc0c980e703d24b640f68137033a064470a8bd30ace159423a819b21e231c20c8c19d0bbe075c2c5803f0f262c749888b2127f2064425f8207033507b60f681930c1e177c0218173003a00fc1b880e703d2075c3d7811f1f82069c582956525e2151c9c484831406250c2348aab0ace159454e866318d107a6aa68e150f1e1594857875b16d9039e0c98043003a047c30785df007e194c88481e903ae039c2498547086e08744ae957b03ae05cc2ef80e1018a250c4348567219e307c9588c7083d3064c307804302e6007408f803f0ca626744cd80e716aa07a42a3821d018a21b447b8acb0f16130a0c9c04306e21624307801d0086064c2ef803f0c72194c09d878f274610fc58e80050c120afc0cd873f0cc5064e02183710396183c2ef8043003a064c0eb83710b1607b453b81f91892304423a8b21033a4fe40c884bf187e081e2af87b483f305cc2ef8639274630543c5886910d60b3c867890d0e06484449d8c1e83db00740bfc11f02fd064e307804302e6007401f86390ca62d7460a843f10d6001448682bf0e7e24ec85b8b688087007401f86390086064c0f68b4d03ae07e45f692d918164ac4249854710ee10dc99c821c83f332eca3381ee83db4bac0c941ad80261d020c9c043003a183c01f863900e22fc45a681d90b1226d44d985df03de302c239860917fa07b45fc85670322064c0ce81ad17d907b62b88aa0835b555ca99419b876a31ea0b0cc6f102e31c2021c01d023e183c2ef803f0c72194c111816100862ab40cd9205035a05b414f81290921077610e804f17e1066e4878867121a21ac48590cf03ae05b40cb92312aaa55c20b0c03f169a010e00e80130ca600fc08f8ae8808300fc329821d009e2d7200ec043003a010432980f1a5b23242021c0430082442400e81610c1e177c51e817314d605fca3380f1148505fe329803f03f1039ea3381f88087007401f8a24803b0104307819b0086039c00e817f04324b640eb85df163a25740d6c437092d05fe30780410336010c073801d03ae05fc65d81ad185a0fd455b417f991a0fd4a3e401d900a0074a8b947c81e311d40ce8bd3071626b200ed2f1100a205c01f81d70b724c4409b8653100e065c321829f003a0fc403d8c6f264e2d5a073d517033600fc02180410f1e32ec0bf83db0805010e0cd80412212039c0218c2f07b603c2021c09103ba183c0cd87d501ce207c4b288cf008244240b084090776010c56c84790b71039e0ee81d70c1e066c02081610bbe07b4a8b817325e250e470389ad10da21ac23a886711ee24344e080e725a907b6307817300861f1c0c58493086e11544ae821d0f16496c8d882cf161a239c1c7866b1e9a1d9c4048f5283bb066c01f81dd16aa545c0f4c03f07b629fa0eec19b02c2010401f804314fe16040dd81d587e22cfa0ddd0a724b62f6c9f386b125fd06b630792f10bbe25741ed83ac8337010496c819b02c2302a0cdc1610c1e066ca8b8aac833720140f7803f169a190c0cd8bed25e2111a0cdc19703ae44fc5fc8493086e3b14403801c82ff00fc5aa4171802610a20b3c04d00960cc20b0d2eb0081039e2af85df13862adc550816d13d2307c26f81ba80830104063c0710b110106020813b00e201040638a4b0c1e190c5f88c4901ce545c55e40e783ae065c2dc8475100e3044249913f086e007461d40c7807e2d72020c0e700e20104307858903b2177c2c5803f0c72194c32181ef192205cc21f93a323824e240028b1d10d221b44358873140227f415f87f508e6077446088f7121a185448890a9083226b425891d525aa31bc1a58715018e066c29f84a70a11039e0388041007e039c05e921f02c20f0c5a64161807e2dca073c03f0f1d0106020807101ce076430785df0c72194c0b0817102e610fc8e0800510d2) (ReplayFast.packedGroup 6 0x32609f80c9248e4be41a341418b0a524a09ac22b041102b63e883d4813b337c66e408585be3acc2cd8eea80870bdc1758f590b3640e2017c09d004632ec329802f010a010ca8b8c9080870274011801d005600bc0218cbb010a07bc01f878f03ae559431c821d148221ac486893b015a05840559326815b047c0f785f900560874329825b16ae08fc19a8d5501620fcc6374085813a008c01781a711ca00742fc95650f8e1e5c326901f08d2008a017c09d0046559465d8639007e0074015821d092610dc009802f026a1f1c89f85f70f2e0d443f7901f0db602144bc8a9114fe2b3434885e7058a284c056886b121a19542b08acf0ea2043a056c1d70c7207c406d86410b022aac2868536810b008c31c803f010a05040ea4085a27e18e4015821d170e26d45fc8691058a021451e80ad17fa1444471414182d612441f880fd1352091a09ac65303de51f4063c3f116ad00be329809d007e008c2498013086e32ec31c801d0056126411184670f1e07bca3e816b09220fd407e8a03005e031c9e6409d8056194c04e819b0926126400982bf0dba32643e3928f028204d4111419b8ca6066c53c8493034e2bbc4c3802b043a004c15f86dd160e23945988c99047e181453b810304b6126410c8a1d066a226c7f988091fd1027624c820f14f202740cdcaef07e201c4583409d8ca612641098a1d013a44fc5938567041e29e424990a724b6004c2fb878b160e52ec307414382860bc417f8fbe82873e4c17c8f9c8283429c92d85f7237a4f9a09ac499214e1c142fb82bd029606ea097cec71d920bc4761402f931e4b048e292c5261200bc1b086fd0de2050c11e40e3a42a1604a1b87790dfa4b1a063d56525824714169835f07464d4c24a827e817b2d0c44288ea8177566c9ce8244805701c4015409d946a3262015c0c7035e301406381af0056066c5b8402b818e06bc596809d01c600ac92d8135214e151c3c58ad50bee02f40a0402b818e06bc0158c8707ea02ea071c0c7035e0274614812f01c604d696e802a825f031c0d783dd190d031e09780c7160d04be0d9809d0a8e008c58b812f166204d40cd8a7915ba076c2398817165e496c853878b0bee23cc30741358a8e008c0d9831914f102760d78135180a04d40d78bbd013a04d40d783f115a9027604e802a826b151c01181b315de04d458341b3aa2e00aa0d7cd7d005506ae3c98bc0833747d40154195846a502c4b441938c82210a08ac115099105fe1fa83f1172504e6150838906e63d2206fca1f003a2992020d41f190d00ae038811b0082064c2a3817f032a00ac5968c0514c631146458ad502721c2463680df17ca2dc206fcbdd215a037a09cc02b180a05fc56a83f5190d00ae0ca817f0a8e064c0208023143a2cc45838b1714f2087c0cd87c7005604e456e402b8bd611cc0ed8bdd032e21dc43c919310ce44fc01591288337151c0118195193105fe2a381930082069c0ca819b03561f1c03e860502fd06ae59680bd188a076460281a7190e4e24307826f238a500c0ae836329ed066e01195431931065636e81938326151c0718023161e2c1c1ed8a78832706542a38193004630146148c4519164764462887d2562542c5b841938326151c0ca8041161e2cc458b821f2a1611c43df8989130e2b74908887f251e1c144b189fb22bd064e2a381951932008c0c98c04832b01049c6819483270c340118192832b064c063830d1809064e5878b2f07ba2c1a0c8c6f5295504ee40887ee8137026c2674097812e074209cc1af07a21c2438281390276496a0bfd1db0e460f5465c82b123c504ee87191bd0032499209bc33102ba0b2a020c11b00822bbc5de80c78a8e008a020c11b018e1264020822304ee387456a83f11809010609b8547027601c4020413b818e151c0388023190e0fcc6024137825e151c24c820f018e008c6228c2919162dc490888772326476470e8c04825f38742c440c7818e124c0098455160e04bc020813587e229e2097cb0707b22c3a063c0c71932046e01e84928217004c2c440418c0a069c391807d227e010207fcbbd00462bba079c23504721cfc18d40e3985230141ed8ad4817b311421f8c0480ff04bc03f8e5305523e6a05bc7790a421af203fc12f053a0a6c72d404f86d62142021d3b3030609ac2fc835522e619648f182c9080e06d45b240419972438c06081ce8047013c2c48023016e04ea011c0b700fe013c020801d007e010c05e92810e861204320864f017a3e7c3e18023253227242b94043816e01fc02780410c72194c62480430e7e42dc61d893b0ace198c4858221187d037e0cb8684816f013c2c480b700fe013c020801d0c82194c02181ef0e7e10e4a3e80f302c2037c071813681e734dc053940b0b51038e0f7801d0c7224ec486886b01e502de03f804f00820074320803f016e193c05e802315821f0c5ce8f9f25321d0c2a7848113d502de329804f00861cfc85b801d0bee01fc020811f02fe167c1a880b701fe037c6178c1f08e607f43318c2281bf18e490880e3219e1fd4485893b18e102de6058bf908e607f43318bfc81530ddc7ca407f807e2d7400e803f133a01fc05b878e80ff194c0278043007e2d3421f899d13360764020801d0c8218e42fb873f216e2da449d85671216243466488c110d629fc60a81f10ae6058c06d8b750b66)) (q (ReplayFast.packedGroup 6 0xa8a18dc75d06350d8e048834180262c1a177c01316990b061a08a7284072c0c0488bee8353113c048844c8243191475781211df1054e38f82d8822330cc0488b1481df0ec421d4069906641cc1778efe80071604088806907de03dc0a7855900d224748a380ef000643f20a8c349081503be03480f7123a04442c0814f095e0b02034c1110b0208d41018213035205440a9806901dd080e4d284dd09a903be2c0811109ce08d40778203087a136c57f406980d20d8a077c58102a203bc27044e780a601340a744e1835226fa26ec58109ba1d743ba44dd846a1ad410244db8d6a097c1f744d580c6133e3a2803f18bd011601582a30112011221dc43b1645132e316861d00a6016c299443b88762c5a264d32f01d50b6e01e8063002610dc3a28c5f17ea00fc0b98b63159642e470340cf85b6033a263c2db1199061e16d818683db0b6c0f6419b85b6066a064c2db0191131616d939a835f0b6c0d740d185b60342071c2db01c502f616d80bc843b530410e40f381e608721fbc3f704390f8e1f1821c835b06b410e400380060872015c02b0439130e16d8b828983132c10e44bf85b646ea1ebc3d704390186030821c89730b6c735406785b6019a25bc2db16c912d616d8cea81b30b6c06c44b185b61d1a256c2db28a512a616d924687870b6c1e144a785b62a3a252ca990439128ea12821c892f2bd410e42c18582087224ac2db272d124616d86e0891f0b6c339448785b64be2241c2db0e25120616d8a46804f0b6c013447b85b643d2121c243043911e616d93f282eb05d410e447385b64722236c2db11cd11a616d958e88cb0b6c5ea446385b64852230c2db273d117e16d92c688bb0b6ca7e445ba356087222cc2db28b1115e16d93a888ab0b6c9fe40ed81da0872229c2db1819112e16d8cee888f0b6c951444585b64e0a221c2db1b95110616d8528887b0b6c87040d785b6035a21cc2db224d10a616d90d2862b0c5410e424d849a0872131c2db04c50c46188821c860f0c1c10e40f981f20872166c2cd0439097616d825c84bf0b6c12f42d985b60b62153c2db054d03de07b821c811f023c10e40cfa48e09cc3b18641019d106e1a487ec85cb00dc17282df05ba356a172cdb505ca354a1e3cec705f23b2a19fc3c7067e0bdc16f8e32878f106c17b82eb078d106e49582df03723aca1e3c1b91eb10cfe71a82eb1ce5021620d808505ee0be478a8f170b363afa021c88d008644cc19f82e11eba166c8244085878e0c0c77b40438086021477b441ba2660cfc17d8f852112166c8494419a11a401417a90608287050c7e38f9705ea3ed20b7c60f02de05cc53c441780262fb220acb87152205ac577440d8f3a1e8c11e4407993205ac201d47d15a90ffe38f827e84ef47d46be8b7081cf441ca4a879d1136043a038c27700e1023e04780e687ef023c6d141ad811e06b21f6c08f15410f8604783fe821f023c08743d7811e27ca117c08f045d048e04781228787023c3a54011811e00421dfc08f11050eee0478ade8673023c19c43b5811e0f82053c08f014d0ece0478674875b023c4d1423d811e08f2116c08f04590e7e04783ec8733023c45c4395811e11a21c9c08f2b110e26047891486e7023c3624363811e2a121a5c08f15550d26047916e8643023c944431f811e2ac2102c08f040905d60478174863b023c54f431b811e2f1a04ac08f01290c66047922c861f023c43d430d811e49ea182c08f29c90c0604792248593023c8c242c5811e48ea161c08f253903b604780ec857f023c45b42b1811e4562154c08f23290a9604791828543023c87d429f811e463214ec08f22d90a6e04790c2852f023c4a8427f811e1a42018c08f006101c60388d7d2a2e2b541fa8c0484ef205c6be8c8b2a2e2b6401783e9185d09ae71882931d99096e12d9007061e418a12dc25b05e20bfc838425ba02a0be47f7425985be397a12bc5d90b9247f2125c4431645091e4dc83d907d60fc455740a9848e0e3405442479e820dd479d423b96fa156c5d2422185320a9472e41fd8476333a020c013007a01020c3c107030e0e441c79097044207f47a3424586ea0e3c78342418b9a174c41c423b85c23552103c93d0f620dd41bb820684634d243f54221a12e0dac7b28019071e4ea47a2421f8b8625b210cc76d057907be0f78c04842b334c6a882f31b290826083838f07221c6a103cf4503fb0b8475841e783f20b8c177848483bf079c0fc837703be3d620fcc8411dc9079e41882e305de0ddc77841dd83ce0ddc0ee41ed802613ba0edc1db07220ddc84241e983ce0de48398f1705c2414a0f3d0591e0a0b8482241dd90623d8a0edcf8f06f23de20ecc95520b20bcc78241d58cd60e4480b41d19aa235bc1718d54836f00ac15f419592d6123a0c3c9351279041e083932b1fe905860b089d6805b058401689d682c302444c340fb847208d49f88240805b26cc0e881b702c200ac11a802d003600a411b823b056e075407d8551030e1c140ca41d5846a08dc15b802b043a1a3411c867f047624f41ba83bf06f21c143d68fd483a306dc1ec89a682c326cc0b0802b043a0014224898682c300ac10e8239046a006c0148161264106ee2d38532836b023c11c92f683672fd40488b06835f0aeca5482b483370ea41cf953b04bd05866be80fa811f023c2b6875f0aa9) (q (ReplayFast.packedGroup 6 0xa9408f8017064e3c7454d84870952067c0cc8770854b046c0ff83271536046c7d88be10356006c00b857d007a1ddc3ba86f10dfa11e415281c6858f0b1c1258b06858f02442248bf4852b4acc4fa8a9b052a2b1208dc11b023e22d215dc3b9164d0a264fa8288851f2a6c31f920b06150a2654d8288835706ac583828f153615f415792190f5d06ae09d828f153615f401e921903161ebc4f782bb089205cc7a58f87047e06aa15dcb87155a0ff4604413b953600ac09d42af807a383c428818b02ba4da2147c57d228e0a3c1f7853513a21de2147d147098a111429a424d8d9e0d5a11dca29104d077e0ef8d531ada0be46ad41df83be0bc417f8dc883bf37ec17a8db483bb015404c41b985620b3a097c091143904961588596804b0934792401f803e1fc409280251c7d0486097906e803f048400f413b847625fa096c13b037204b473041b985ea0be4731413b9d0639a41788e98825f0bfc7f6412d85fe39f2046c08d025e0bdc5c2408d825e3ed417e8f9280ef11e4074403b807e2b92006d0f70cd20d341a7800d0cde0b1a01ac6f1294900ce22186b9002611a4232848f08c601340ef81790b6e00cc04694af0f0200ec09680771ca2325401a8406825b1f54141870507a101de0bc84650e0a00ec3ea81df0506004c231844300ee3e241478f8c80ef05e423287050076004c04694af0f0200cc35c85b70faa0a0c231848f088601dc1478d191d760b8401a8f5e80ef00ec009808d295e1e0401986b90b6e123c22183ff1a3e00d201dc46508d201340bc87050576004c23181df011a46f4a5780e706ee01dc096878100661f54141848f0d72119c170844f073a108c192832300760d7c9a4813a825b1f5414190550e0a0a3c82b4077811a46f4234804d00ee39ea046c1790026118c2218c410c3e0d7c2fb81df08d20134247846501ce1c1415d90a708720abc0ee40778066004c35c85b703be11a4026848f237a52bc7468ca91c6e1e041708e75006b10b41af8632806705e43ea8465050611a402680330026118c24780e708861ae430d840b18820e8c3828515057611341bb803500ee39ec7458e871c6e104c1708e8f064a39d201ac377037200d482b828f20a900d623382e1025a113c191930114c205cc046907b20fe3cb426f8034811b0a3c04684e520f1119e781828f1e01113e821828f208111362328469009a05e4221801308c60e8c38282bb0a2a1f54141848f0eee0c941e883ff080e0a3c7af82e11d75101e72482e11c590ffe7b082e11d790f467b68e4b051e3daa1d1c61b0d72110c0098463081605e40ef8469009a123c23280e70746077201dd0811d1a41f482c908300763cba1d1c2af1a8105e6009846908860e8c3d78179073a167c722924b27ce0f26073803d07a1077e1e486b90e4e110c0738013091e077c21c84650746119ca6643c988d2013423283ff1a821c9c19283c908c90ffe2348017002632b423291c502f21ebc133859f01ce00f488283d184f6100a1d7c59f0f5d0abe15783250ee10e96073803d080d0096322802486bf0e74009861d08d2013423286410a4646f43d784350e0a11dc6a042db8d920ffa14ccc17007e2c2a0e6c1cd06e509ee1ed8c3684770dc41d7823a84cf109422e4245848a0e3c1ba8de8848b35dc1bc8d5881db091414c40a99ac20dd46ec406d80560a8c0d387c700da02a41e8406d87de069c3e38b0d002601143028243005600f411381d301da2b6c03640ed834e0fbc58681d3039e50ec13980ed0bba05748d14243a7fe0a440e740ed834e0f5458683ef002600b4a1d827901d9074e0a2943a815310841af87830f8e069c5a483d5161a1814009802d253e4514a98806b009616941d287a3006202a413d878307de004c016844c815318cc36b851304fd025e9dd84d92879011602286b900560fbc04b87050ee21de42af878b002600b40e5889b0f3a039c01e80630fb6099c70a8c5e808b025c382804501521c141f787790af2074a054c2bd0026039c39280a9258a4eea0e9c705012e006493282b7057a0fbc5ed8771064a090a04bc0450f1600f4015938d012e06848a6817b05b61f6a052cd2d06ea34ea04bc0450c0a025c009802d07ee01141f7801300560a8c251824d252e00b430280970062074c2b4818e808b00ac01e82251dae004c015803d044a089c0528705057a093487586b907de00b4022818f0f3a0c12226c0b904fd011601582a30026029438282bd21d61ae40f1817b0f661e0402243eb8f0e200a1b1c0e707d60fc456242999da60de476e428da7621d5c886428785323a02094c2b906c5049609581251c6904860948120803f3abc099801e80db0a1c0364221851a088221dc0e7007a089c054406d80da2b9220bc0a901cd0d9e291915682bf004c20f815f06cd102e3c194f486c70a2c18b4341853610d2177d4eb062d07de0f082a283e30a7c950406d80da024423e84cc83df1c1456940fd82f600c2036c06d08fa442415140e7807a039c0098c0481cf004c1b18bf507624b64017801317da004c605840b05de0d0431c801d002600f407e9517155a00b421b847503de25640b180e681fb004c5838417002628f420582ef03ae18e40ce802b002610dc07081f110d221ac867890d256207dc95b826d01fa2ffc8598bfa882f00bc20b440b802600fc58343b1836e) (ReplayFast.packedGroup 6 0x2c8c61a843f081e28346ee83430266062419b8ca6815700c401585cd1c0637541bc80d71196026e1e58104806300340d9805b046a164c2e0843d015602840f6809b05f200c466d40ab8366118c1a1843d00b616342c985cb0b8214b428f81c7006e040437b85010156062204dc1b3087a016c11a85930b8202840f6803119cd00360d9809b001a10f4141846306e2135c6e88db11b921df429681c7006e040435f86f71b8a1f7c34b86e70d261e52006c62b0c5200ac6e88db51b6237241c580e9006e10cc2078bf1186a06a41e588c717360f7c006409b83f606cc21e872700b608d42c985c1014207b466a80318a4203340188707013507ee39381fd005618a40d9862b1b6a36c40ff8157060e00dc21981fa83ff37442e685c10fda37143ef8c6283fb12346da41fb881e30d2082c10506162e9c1f38c1a83db07b41248db483db0bdc1818dc88003004c00041c7838e336c16f8cd4838f0bac1708db4836715e431385cb0c321704298853309f613e42298314830b061424e41b1842a07f417382dd19ad06ae92d87051e56052c18e419f888a00cc92d419b965e2c3c1f48a7883331f642c340d3aa2611e40698abe830b33541788ccc826f049409b815d10a2035a0b3c0050892326207cc0f905e2059a0bfc03d177905c61a3837b01ad059e12c8e6082773dc416e8f648273060c92c41278556246a092c3311c1e035a08fc3a127ed046e16c86790d0e066a08cc6b500ae097a06bc0d703650436358852d0815035e073849280bb1f2484b805c81a3161488e40c98d1a0492061c047083501763e1805c815f1124125408987b605fa040c23905b501ae0f6808880c30e6c016405f87f600b2023c1fb005900963ae84b080134c545194007800e2a6c0238a67008e00941448009000e15f450e8a5522f6127c7d88a2507d20b5c1fa8a4314964b2451e4047804a0a24004863f1536482c147804716460fa478e89ef05ae0fd461a866d17e9011e31f920b051246245b14025800e27d431f8a6b2416030a004c295000e18fc6be92391425001e96d857702363ec45f0857d000e2f3c1be82bb0ac61fc406480810011001e02f804700be046c5f08577004a047c0578021016a04ec01e80d701e60fbc003863f0afa0f5c2f180610c5e14c4035867b021a1adc1b78af880d7001c08d8577004a035c01e80f300c20fbc2be863f0c5e0464298406180c20efa02fc11b027600f406b80f300c20fbc01280070afa0c1c57d83be808f046c7d880470276035c02f85e31419017e54d811b17c215dc08f91a5004a02d4023803d24ca04e415786fd2249011e09d80d70aee001c08d8be1023e15f401e8047060e049c02f8371234a01ac068812b1fce0e347b440d1a00a0e347c0406b9e420e3478c405f82363ec45f08577004a047c01e857d000e049c057805f00d6034414180d70276011c18383ef02e206147918f2102ce3cda0c2c12b211a4014814945b1102222c1688939278e53ba0b8c05f00d60fbc01e8fe720ca40740b3d45b1102222c16889390d41034608f80b501a21b1c73e413b81ae00f408d80f300c200940038a9b1f622f8418c8297065609c413c800e8233486425e402582362f8406b802481f324b47304025807a0fbc1f180250275035e2bb800702363ec45f0857d007a035c07792430b9245ea06bc11f008e130c09340a1806e028416f82ed1b9102866da82e31bf5001e54d811b1f622f8401e800707de02842be917b0eea0ca41938903079614ec0e3402581f20092064c2c101020ee458d40a19536046c5f081ab000e0fbc0ff863f0afa00f432580f30cb615dc3ba88ad0ef2170438e832712a606b200dc48b00360b041fe830a8037122c5d34007823607fc1008fb117c2047c31f857d007a3c7400d8447000e13fc0d580a10aee047c223928b0c5a034406480ef285a05c419040d1823e08ec048847e819338e473182f31cf9028621e84db0a69001e08f811b0036111c1008f1d007a03ec00380bd2642034c193847902320e4c01e80fb0c7e15f42bb877725161bc421783650695001e01e811f0236006c22380fb04023c745f0863f0afa001c2bb928b21fa10bc29a926d08ae04640508392800f047c08d801b088e3ec45f0857d007a03bc003857724a1006e08d81ff1f6215f401e80d70036132c0cf843101dd006e08d820103fe035c0b3801b007a047c00b80d103320d2c2c887350e762a6c4fa8fb117c218fc3259321090212a428e883905920fac3c080ef06f6032415e82030ece1c1c202832d147609bc1c340d1823608040ff80d702ce006c00b89f51f622f8408f857d007a192c0d5818501de066439a834b0b22067c068883907d61e04064419f80a6013400341998d32121c4814185803610ac218835d09960d2c481400f8822041400781b11585059e08f801b1e3a2a6c08d8be10c7e15f401e8199035606145828166830b19dc00b8487095206120ccc6830cee2a2a0b3c5ff0d0619dc0b3819b086218b422884cb0a6601640cf416784a24c8206bc2a51e3a2a6c06b84b321fa016425d818481af0664152811b03fe0c8c78e8a9b13ea3ec431f857d007a14cc29a862d0a1a035c217873b06ba1eac0b3839905fe015c44b809101c227bc77b8335174d0bfe08d8fb105fe046c54d89f51f62225a17fc09101c22e9c19a8ede8333)))) (q (q (ReplayFast.packedGroup 6 0xec302901f004600c40098723001a0a04a2381a5039e10343cc400d80360ec43918013004600c401584610076086c0fb8605203e00b402581a5039e00343ce87a31242017e16a827e8097006c1d887230026008c018802b08c200ec10d81f701ce00f421b804b0f620884577805f0c1e007459d8bbf035a2e4202fc3b1002600b4302901f0076073c2ea80230f3a0ed2025c013004600c401584610436181480f802d001a1e743d1817b030208f40da8920801b00ac07380130ec612a4006805f15de0cd411f81f51cc10036307802b01ce00f400e800d018a03844348199219e2cec5df92b11721006e1d88723004600c401e86050076140c9ff81f7203e004c01682a707de178ca1d805100360a040e386f90251006e01687990f3a006a01dc3b1002600b4025803b014615e41f640a3806200ac00980230522039c3d881f70c0a407c016803d06fe12fc0ec834b0f3a003419a8aef003a2ef2006c00d01bd00ee009802300620a4402584170382039c3d881f70c0a407c016803d020210ec9118b35063e1c8c18980a3009233e42448103007634cc69f83350eda128a025c013004600c414881f701ce00f40df81c300961264a8380a5017e0bba0fbc013005a0c6a0c8c0e1047e09aa011c013059e472c3e0802d0df2008c1d84111868a073a022c46b012200fc14c8c6108e20442018d25b008a18140738013251e1c1485385db0f82265c0c8802b00660ec401894a3117a0ba4335802706ee0dac7ec4191808a4a3c2ed89970f82174c38292970322004c016803d044e0a9c1f78771076207dc12483490d720adc19495828493004c016837313d901161d882490386496c24c82a723be0112124d25b251e0ec43e085db0322004c01687e3057a015ca5784430d7205ec022829b071108ee1538044843b00fc5914217862e1de46838d3e842b08547e38fbf05ee3b2a10ac21506060f1a10acfb505f63b22101caef007e2ef20fac2931f9907a631886250c56187c213847a83b74c44616418f83ea076a035c03301ce06cc035818e83cf107423c41c7857e0d02034c1e903ce071c1bc82fb00d107d60fa82e3107d01ae20e806a8403004c5b78843129d02760738821083a02720ffc58d236d07f6015803d021603aa07ec18101f907b602986af04c5033e073801303aa033c17441b383b606cc17d81f4831f00cc073818f03d907660ec87b0836706cc4f341fbaa2e062a0ecc1d92772255417d837722a5076617a837503b107e64b480e683eb07d41c8837720b507d67b883791ecd07b6034839110623d62020c0e70c1e01043c9801d165d071e0f4848505c620ec0fc41b387220ddc783418f8066039c0c781b310620b8c1c88f16836700cc0c780e710660e44759418f81ce0b8417d837120a60e447b18379208a057402b846322e2064c0c74037806e093c16e82e1199906463028190835b075ca9e41518f4e00b43ce87a302a2134c13f41a9846a08e448141218832048417c82f12025066e80f827e832f42bc8828717053d0626057800480f3261403c86cd11a106163578b12809f04dc02780d682eb18b4268829c82db001c002416b8ffa03aa0abc0cd0952049208fc6050775041600b825e8077089c01d8ba282070e042b39488801f003c5184101801e295c0488a1e8157061424e82f705fa354a050c71f0e2e240a02fc00f143d008e19d8394801f001c007809110362862007ca55100a008c00780071921008e0068a12801f001c00780e7001a2874531803f15d1003e0078023001e00f451282170935008e50e8a25007e298a007c02b032e003c8628a1d089205ac0118a4308ea26b45314023805e298a007c00d03ea001c111400d801a003c9d9805f005e035c50e80230142290a02fc00f001a0d4401593b300be17e46e18a1914720f3c1ce833b0156040c1ca40ab801a370c015800f276628e450c83cf073a28fc050c03107b228ba018c33b06a2017c92d801b8f460e52007c00d1b862014648400d801a2f8c531400d803a2872005c00701d500060d980010026118c18880aa800316340d986bb0b22000400587030f55002e000858d03661aec2c885cd0b821fbc3d540018c4e1864000800b001a003c255821c801f000400581b309e21de2006c1b3087a05b405086270c320194a5f400b8002003c0d985cb0b9a170428f850107de10f408282ad0202002c36c4001801e00342c681b3046a16442c985c1276a00c408f836d23c6055c2968001031200ac1e5817503361bcc00d4189836610f408286f70201055e00781b30b9a173c0ab8189060e486c21e41898b9a232c0c4419ba6be0e0a0c4c0a10b2600342c8800f00620db4377802b046a189c2c881ad000e3eec075403183660d543839146801f0034a4f83a1006206242c681b30b9e4ed485e83cb0b9a232c015800e831306cc01887070879041601b80a10a5a071a018c00d293e0e840d985cd0b9e17043f68031087a49d4082416d8b9617042bd940c820b16340cd89ef020a0c2c00e8577190d04162c6942301360074134816d0aee2b5204dcc1b07d22b12018c5cd0b821fb4006949f0056026a006c031046a189c30c800d043a17342e783d30b2609e41fb40ab8c4e186410e400d8062189c30c821d0b1a06cc31480310056003402d862b0b26148418380f7006e10cc055848b14aa) (q (ReplayFast.packedGroup 6 0x4d9c020402f854e003c174873b00e21cd40738013007a062c00f840307ea0f6c61b802f190d01c6009802d040901b60c9804080cb051424c404d80264db400f94cc801f01b400782a680232b145498ad8801f039c00980110e3210b400780cd21b24c4c28e852f03ce099c1209349220a013435882750c6619442ea806526ae026403880a9003e2c340ed40658022003c21680cd04ce079c02680130f5e00d4058404d8a3a14bc9a4852d00264c4c8b181f9006b07ec254400f801e004405c809d002600b41d8841d0e7602c4032803304ba536402691c5006a0d2c3c485c70bb6073c1e44065801e02c41d8841d002202e4073803d0f6201945ab833507e23244a8b840280cb0044009800f01620ec420e80e712d21ebc320873b03fe1ec424c80b9013a10b401e80bf0eda3ddc032951724b232444258131025620b4663406581ce0ec420e803d00ca100a05fc641056e0c943bb94d527de0d9a058c3b100221cec20e809d085a1c64009802d01ce00f4006819f02460d244b487b10f1609d400f860f0bc200740378705056e1fbc2e1836708ed0076307800d01ce10dc1f8833514f2284c00e895d03ae09da037caef003a05fa00fc013005a007a007c0110e32004c016800f0e7600340c5801f86a217dc0cd400f8022004c22a80b9013a10b4073803d0762107439d8499017e16340078651041e084c1b383c5074e007c713806f056603b2037c3b101ce004c01e87ad25562cac1408c9903222d5a00fc4990426083c008801308aa007c39491a521460c9c9a5401f856a0c8c00f400f802202fc32083b1083a004c22a80e7001e1604037862103760912037c0110026003ca8b83c5085a027405f84010c82163439d83b1083a02e438c802d109602c48e280c122c64aac3e9806e818317142e385a30f1209fc44d935c8163004404e80bf0b1a10b442580130762107400795170b02030405c80b127ce0222058c6410e76004c8b180b10f5903061e28159263a1c941e68323029d02c61d888e5011101be2c691c526ea4c74956400f802202fc32083b109321cec20e801308aa02e404e842d01ce00f411181c3038a06f406087ad2556169c3bf800f0c422b6c299821916ad003e24c803d04460044216809d080219042c6873b01721c64009802d01620d9c4a5822d00de0ccc15a801f0ece0a2c00740c18c8216344218245109502fe1d8841d0022004c22a80b901ce00f40c587af2a2e0cf407640b9813a004c01683b10e76065a04ec4250761004605f8033017200440068013005a039c1d8841d084602740ec818b0b1a0d442d285f70f46407c1cf40bf802202fc1d840b9802206dc05f8011036e108c0068013005a00f424c80b90d561bb438180c10c2e194431082230292199c1a88394818300440db8499001a108c05c870500661e2c20e8013005a039c21b80c1028a05241f087750c1e062c19287b104422bbc548801d135e09da060c013002206dc0068423093202e438291dd0066107406680e7007a12a403384bf04461ec48f48ac70442080a05cc0cd04ce00f4a3587710ef2088c19385170a4a19444ef820a804b1e3c5b84011876200940bc8011007a004c24c87af083a039c0ec858919320b4c423802d286e02e407080c10446070c07e819925862d5a060c0e7007a083c20183f116ae01968e2827a80230334012817900261ebc2128423083a00b424c92d900ca03d40a2814928d61dd48ee832500221164044d517007a100c61b83e516ad01962c680e7007a026425484bf1c8a167c9dc87b10b860bd464883a515ee391c0998f4e804b019420e80e7032a019420e80e712d2033400984a92a2e062c320805104e601942128423083a039c01e8499048a05140a48353004a1dd48b1832508064f9c22c8088817300f40784065802602e4015841d01ce126403281b3092212b43b88779064e030406283252915031601e91712146088a060c02b02960c940d740658042019205fc0b9017e0304015841d01ce0b3c24881b2818300ac00981ed059d02fe0068423083a004c01680e7043e25a41f0818a80070894001822a81730a9c03640a591360d249ad827e8147004c04bc1cb003101b62f183b080972de460d401981ce10dc00c803d00c6012c01e84ce809708ec92d4019800e012c1238005076232ec00c404b801a05b201dc385164500c615883590595008e2cb827e8043004c98981ed28d5006601e8363062d003600680130032555c30280310046069c12191db0d561f1c01d8783005a0ec403683d50842107415386cf2a2e09fc1a582e90172129a00cc0230062004c00693bb00324e94a80841d0042545c15383ef2776068426c8605012e074c0e740218046004c00693bb0342006401084d90c0a04440118031002600349dd8019274a540420e8783005a012c01593db004e1f141a582e88097008c009800d007600f411380968077008c009800d009654046de81a30c0a00c4328949f2776136400c803b007a140c05f80c123c2028ca6686b70dc9028e0d1803b0062008c3288013001a012ca4f93bb003200f430284d92a0236f428180bf054e0fbc3c1802d022d012e00680132aae0eac1d8403b801a008c0098113041a025a00dc06316c50036006951705460034a8b82a7001a006c0098031228e247200dc00d07de03dc251400d8762) (ReplayFast.packedGroup 6 0x340ef4097801a05c2047c00d01410236006808c811700340964043801a010a044c00d024102160068084810f003422d4081801a03ca03ec00d04b501c600680fa80df003405e406d801a023a035c00d092d01a60068fea80cf00346524065801a042202fc00d20b90176006825480a31fe41ad4039801a00e2027c00d120501362258306808f07c416c4041801a089c020834b042901060068235047202ea01ec00d02d900a601b800d088600a412a87190d6200160068007000a02bc06b80ef01f60c3426a80eb006a0ac43cf8759021d00d60068227011900a601a84430052001c254800d0472001411b816502c2126c0a2951501f20a4c4d34035806a1cd400684430ba21ac401e804104fe1e043bf804d008e1e8415880071072056ca21951701d60c2c40787e10ece3bea026c52f0929011e00680d70d6200f413f8781088617440208051000e20e400294e12a2e02ba020c00d0b220b9411c871904fd00f60068443006a174417280070a4e00141268165007a4aac2ff81830b4601043b386ef0d961bc414680f9052621745ab90af01fd01061268777056e34fc3aa8b56807b003429386ed0eee1d54221824d000e0adc2498216806b1ac438c8527001a08e4263830d000e033402884a9007a0e5402080470562035c01a8188808f003418684f68083001c3ce87a101ae00340b3403d84721a0c3ac824d021e1eac955817d022a0cca01dc1551e7d00de006849280672834043803a805f2bc412f402b801a089c0a14027801a0492012c00d1f4e0034481800d02ad008662f8a550ace314200fc00f059d0076006814280330034002400f801a003c382844b008e1bb437c821f003217dc72783510f8e0d2402783a90536129c00680a1021d0066006800f0e0a112c092813700320034382800f0896240c37686f9019a0f0c0ef821f024a014400e811b0596109c1ae808115ee1dd200ec00d026e049402787b70319006603e9442802f0164427400f8df21c1400a825f08da003c02b8342802b00347d3400f8df2011c376870504be11b402b8013001e0d7402f4013801a1a62007c00d0d5e1c1412f80170d32054c22e846d0236505c21e80852ae6124c97d87da801b042c006801d07de00cc009844508ae1154989800f01ce006492d8861002a010430781731eca3b041708f708033042c01e801901d5007600e8013003e00ac04b401d8042007c00e4021803e00ac01e80eb001a1abc038401f801a00cc00780e7003e0094035818f0026003422f867b00a609840078021088e009c9e6836a804300840064025803e004c0068463092211cc3bc802501c605da012c00d00661244220867b08e6004c00780e700d2057484b84990e524aea00fc01f001a00cc01e802509222712012c01f001a00cc01e806b04c2496c075401f854e0034019800f01ce004c00f84410cf6009403484831976425a012c00d003e12443bc801308c605dc010c0210931007e0068033001e039c009806b031e07b43bc86dd002600343278429293e057c3fe8af6803b00ac01e84c8801b00340fe800d0056028a006c3b1003a00340078013005a039c01e8437003e00bc9b587af0f5a0ba42fc94f70302190435580db02c60a9ca8b8dbd00ce029c9db83c10ef20afc3a1855f006e32640128c91011607ac0e1886910de0af4933885316ae473c1f98c66806f003c009924b19760174279402f803a003c07382a72a2e00bc49b901708420e3c0e880ce805f0074006801f001e039c009803d0e7601c464c802f030e004c016801f003a0d2c0d38b04805f0a9ca8b800d001e039c009852d004e14bc421860f008207cc0b9813b1ea9007e15387ff0d0e164433d801d001a003c01e951700e2007c30f8625083e079424c804d006e00bc0de88e5186d013600680e70026125404c83af12d100be49e83bd133d007e33d801d001a01c46de87ff0b22003c01e801f0f060d8461b802f05d206c4083884b00d900be006803d1932545c073802f0c2e013429688430402183c02081731a51013600780e70d4a0f74988402f801e20e4067401f8ffe003c21a401d801e004c016801f003a01444a783c5005e19ec34181c6805f0a9c00e801f0026253c0c5894d004e09cc02894e102b200bc2c0804d0cee093403880ad00ca06bc044404d803e004c00e894d004e16044a7818b04e60144a708159005e0134320800f005a039c1a583b3268624da026c641002600b40738621048a4aac2d38581075900be007802f0c4610d2017c3510bee004c01681cc803b0a9c00f8013005a00bc39d85270a5a1cd402685b307da0d24037860f007a178400e87051e5601941fc406f8a5e14740098421021a107c118401d81ce1ec44b4878b003a01ba026c73b00e200f41d28403007a3264297852d01b6039c009843703d621b447b804d145616ac08693e704f501363078041245500be153801f001e039c00981d50cd612641bb8fd90f0600bc3d683a50d56492ca358027216900be15380e702de004c153800f01ce0ddc7ec841f0842126400f802d007a17dc80f802f044601940d583e115b61052017c6510426129a00fc00f05d2039c009803d0e6a1cec038802f006e062c00f80c7080500de00782e901ce081c0268208805f0a9c00782e90e761cd40d8803701ce00bc1038421083e0134425810724b6))) (q (ReplayFast.packedGroup 6 0x1b3c87f832f0c3a04fc32f8019016e0fba007c00901b9002e3bb875d01b9002600e801500ba013c00d8009015640ec38188d901a218043ae800b0562106a005c00b028a489c0134009803a005402e804f09ae002435487050ece00b40078025046e551401c813f00be489c96c802780c60162012c04f0ece1bb438286a9003608a400a82b10692047c13f859100620cb41408027072d003e00d8049027a2ae4aa2811f0165002602e84d70036007400a87770eb2003c0248009046e0ce40e48284803b017402781470eda003a00ac6870d021a241a5804e801f0af401681270b1e0a1c7334009856e0312000c015009e000404580cd003a12fa000c01500120154000806e8013002401280c7001201ec01e8069001e050404340098056012c3d087a900f600f403480b70132028411486410272019c2d1807d0156025412b857b00120eca03ec4df0b020222033c4091682019c04d808c8097013c00a80cd09521904025402b80f600f4034802b00fa15e427e407d807a02dc35587030f561dfc0038092805700f405b8099009e005406682290156138c26f807d0112025c57b81e1000e160401540978d5600f405b87ff07861bb43d540878156138c03e401d828a0072034c06905f2021a049d24b0181021e03482f120210006000808680972d0492c803500390116022814d0df6007e097801e806f00dc0254021806e0082015c0370055000e01b8002811f00dc081408d806e135203cc037026901d601b83b680e700dc1be4071806e22ba035c0370e89019601b87da80bf00dc5134011806e004202cc03713ad011601b8224806b00dc115401f806e2952006c03718ad002e11b823505160ae40164005806e0da2000c037000e000430f862b0c4a18c4020800d0a5a147c35987350016017406a80ad03d211ec0f18035011a0aa41808059000a025a005c00d0e6a0104231843d00161c14032400b806e007c005400d806e007c0008007008a2bec00a857908c61aec02d84bd01d600dc00a93b300060032022c001000e1484035804500be1dd2033c03700cd017e01b804f0196054c0f08066808b00040388045005a01ac027804100be0c9c30f863100aa0c3c02780cb0c4a023c0a9832503c60afc154828b00f226140078151109d0116000807100d6013c0658521003e001c039813f008a1dd4003832503de030202fc5210ee9011601b804f044a078402f8153243a0112039c06b003901c600080cb03b901ae01b843d0a42007c0038bdb01d5009e2fb93ad004d019658880a2808300dc0b0401f80020194020843d00d6005402785211162007c3ae8be880d70194020843d000214b43598735003e0172032c0a10a5a01c2020c0650e9e1cd4000806b0d0e1a04003944f006e02c406c804080d7019434386810cf20e52033c2250039019600082050e761aec35b86ad097601ac01282bf01265042023c037000e030a00fc0d50eba011a000c01f00e6019401b84630002027c425406580e60194033407380ca01d400f86b3013a43f401b82350e6a001c0918072813b118c00f86b30a3e027411a80a70f424dc41a540c381de0062053c037000e496c11a8072803f00dc0538463019e15e487e8007003e030c00c40cf813a2f6c063c007003200dc00380c381de00dc34540a780ca005204ec43d00ca029c033c067002a027442540b7806e03ba053c065087a01d601b805d000e00f4053807501dd0196003852b0a4214b403280cf0f9e030c21e80b7009e11741e180750eb2031a05bc43d0a5a1adc35680b6818701942968521000e030c33c86bb0d5a01ac027877300ea0c940b440c3819e14ac29687cf00ca1484061804f115a0f0a061c52d019e14ac0328521000e118c0618b1101a5030e31186290186034e3bc80a101a5030e05087050ee61c7406187a705624a4c3689198819f019429685210a56001c06782350d7610f406b80db05360a7401b86230c521dd438e93e501d61c1406140db819e035c06d87550d021aec23182350776037601b800a81b7033c21e86f10a4214b43b740d7819e2c4421e823500ca14b429080070ef2034e01b82c301d5033e296805500dd031e376877280cb14b403280990003163400090fc80cb00dc296851b0a5618cc04f846300c9031669f802c818300dc07540bf806e0c2a05dc03716c502c600380370176024405887d5115d02f601b80dc81374b6404d8091162d026e05c809b042202ee01b821d18bd026e01b80bb1976026a05dc037094102e601b8c34816347bc0488b2e815b187c0f0847a811b00dc04640a7806e029c00a873b0e4208e400380ad09aa047c046c225011902be01b84d50069029e01b80150e7608e400387f90eca043c069803480eb00dc0b5406b802a131c027403389a609f436c401b806e006c00380ad009e029c019402d806e01d200dc037015a029c003806b015e004c06d87790abe00b40e580d700c61d143ed817318be00fc2ef94ed003502be01b803280d700dc00380ad014e1c1403580338bc600ca016c0ad014e00b42fb80af0e0a1be4376806b228e099416685af0f3a09fa057c0ad0ee20c2407282ce815b029c1f740ab806e0aea053c007014d02a601b8316814f006401b82c6806700cc00c401f8f4e007a051c2cf0fde1f14158400d801a0852050c00d0351027600680aa8133) (q (ReplayFast.packedGroup 5 0xfc0008a35003e000c00c80bf00e2017c05e85e9012201d405c80bb08de067481080210aca0b14039400580024b64000800b128a000c0388091017e006402f80bd016e01d402880090bd2001403980b9033a11bc81085610156130407b83ef236a1d92005ca35000100263ad937722fe15d43ba86a902e9000e00080030012072c7378019016e018400582cf0f3e1e943b284a4801701441504009839639bc03094cb0eaa1f0c0e5874f01920a840dc40038002010418d40018182000c1678001000602f400480c100361e943cf889b0949002602c881b140d000e060870501521c0c05586db00020fbc3318003002603dc00f806b00c6020c04780bd04da00342f39468800700041f780a101821c1405486ed0df2006c2f182cd002e047c13f8011006200d2000c0c100360064004823900021c640018015016d000e00480010e3208e4060801b0372000c0048001047203043418759021e1ddc29380ae8007002400087190472030400d8017045e1ad4001802700160d2408f8829117e12dc341875900661b640878023064601e2000c0090182006c0008025002e1c7c3ac800f00390026060801b00120284027802904a61c1492d879f060900a6027801300a6030401684b480130304004800324b610f4683811921f2010c03240038052000a004c0090181000e060801b0f3e08d400186ed0695000e39a80c1003647843cf80e50eee08d400187a50032047c09180a50022043c29380b5067d000e060801b0f3e1e9411c889b004a1c64158811f021e1bb4008801f004e1ddc05485270af20cd40578003016a00ea012c0c1003600043b8801705aa003a00bc2350182006c00c802f004a1c14376822f009a005c3cf80b700d9005e017802501821c14026822f0036005c119805700b600aa00bc02f004a0304382804d0e0608bc37682350036097c166806d069200dc1d087891c9e187431680170a7100de017802501821c1405482350036097c166811f00221bb4117804d00da0d0c1ac803587ca00da017c185018100b635c802e805743e40428064804b08d4060801b004e009401587710eb206e2015c077020a03a2012c6870049009e00d925b23c21e7c05280258e320c12007c2350d5e003a011c2d30bc60b5411a801b003a19dc3ac84b5023e1ddc2b68581023a011200ec23503710056354800f8dda002a004c04f00ba002439d800f002a006c012801d003601740078015023e0d2400580350dda1d64019947b00450096027804707dd008e01691ff00fd00762fe83ba801f12e4040400b85620d240114009803a005402e804f0012002c3548767001e4b64028804104fe) (ReplayFast.packedGroup 0 0x3800125b202f40018071000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36904 : (runProg 6 (evenMask 217) (s36904,get4 s36904 0) p36904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h78 h87 h88 h92 h95 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3151 109),(R Z7453 u95 95),(R u1 Z3 1)⟩,⟨Z755,(R (R Z4723 u62 62) u126 126),Z755,Z755⟩,⟨(R u28 Z1435 28),Z5640,(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u107 Z2276 107),Z6590,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z159,Z3488,Z7723,Z159⟩,⟨Z986,Z4939,Z986,Z986⟩,⟨Z1627,(R (R Z5860 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z6824 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z305,Z3724,Z305,Z305⟩,⟨Z1114,(R Z5115 u78 78),Z1114,Z1114⟩,⟨Z1888,Z6154,Z1888,Z1888⟩,⟨Z2669,Z6985,Z2669,Z2669⟩⟩,⟨⟨Z500,(R Z4156 u78 78),Z500,Z500⟩,⟨Z1315,Z5346,Z1315,Z1315⟩,⟨(R u120 (R u102 Z2091 102) 120),Z6366,(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨(R u113 Z2924 113),Z7259,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3317,(R Z7507 u88 88),(R u65 Z25 65)⟩,⟨(R Z824 u78 78),Z4771,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1499,Z5679,Z1499,Z1499⟩,⟨(R u109 Z2319 109),Z6682,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z181,Z3524,Z181,Z181⟩,⟨(R u28 Z1004 28),Z4965,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5978,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z6869,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3774,Z354,Z354⟩,⟨(R Z1147 u88 88),(R Z5154 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1982 102),Z6218,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2725 113),Z7073,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4276,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1341,Z5375,Z1341,Z1341⟩,⟨Z2178,Z6422,Z2178,Z2178⟩,⟨Z2982,(R (R Z7308 u16 16) u88 88),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7581,(R u1 Z42 1)⟩,⟨Z904,Z4846,Z904,Z904⟩,⟨Z1527,Z5737,Z1527,Z1527⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6739,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1063 u23 23),Z5015,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z1789 43),Z6016,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z6915,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z383,Z3825,Z383,Z383⟩,⟨(R (R Z1225 u23 23) u56 56),Z5207,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2006,(R (R Z6264 u16 16) u95 95),Z2006,Z2006⟩,⟨(R u102 Z2779 102),(R Z7177 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z596,(R (R Z4506 u62 62) u126 126),Z596,Z596⟩,⟨(R u28 Z1364 28),(R (R Z5415 u62 62) u126 126),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u107 Z2226 107),(R Z6469 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),(R (R Z7341 u16 16) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,(R Z7654 u88 88),(R u1 Z89 1)⟩,⟨Z933,(R (R Z4892 u62 62) u126 126),Z933,Z933⟩,⟨(R (R Z1571 u78 78) u126 126),Z5782,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R Z2486 u128 128),(R Z6781 u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z261,Z3639,Z261,Z261⟩,⟨Z1098,(R Z5076 u78 78),Z1098,Z1098⟩,⟨Z1852,(R Z6072 u95 95),Z1852,Z1852⟩,⟨(R Z2649 u56 56),Z6950,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1293,Z5271,Z1293,Z1293⟩,⟨Z2054,(R Z6320 u95 95),Z2054,Z2054⟩,⟨(R u87 Z2828 87),Z7222,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4610,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u28 Z1419 28),(R (R Z5497 u62 62) u126 126),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2244 43),Z6518,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 (R u28 Z3070 28) 64),Z7419,(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3220 64),Z7457,(R u1 Z8 1)⟩,⟨(R Z775 u95 95),(R (R Z4731 u62 62) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1466,(R (R Z5650 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2299 45),(R Z6614 u95 95),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z164,Z3495,Z7778,Z164⟩,⟨Z992,Z4943,Z992,Z992⟩,⟨(R u64 Z1634 64),Z5867,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2517 113),Z6833,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3756,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1128,(R Z5127 u78 78),Z1128,Z1128⟩,⟨(R Z1913 u38 38),Z6178,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2674,Z7002,Z2674,Z2674⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 Z1319 28),Z5352,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2102,Z6374,Z2102,Z2102⟩,⟨Z2942,Z7274,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3321,Z7533,(R u65 Z29 65)⟩,⟨Z828,Z4789,Z828,Z828⟩,⟨Z1510,(R (R Z5700 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z6702,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3547,Z186,Z186⟩,⟨Z1008,Z4985,Z1008,Z1008⟩,⟨(R Z1754 u38 38),Z5988,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2549 113),(R Z6885 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z360,Z3797,Z360,Z360⟩,⟨(R u87 Z1193 87),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u102 Z1986 102),Z6228,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z7109 u88 88),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4308 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1351,Z5381,Z1351,Z1351⟩,⟨Z2202,Z6434,Z2202,Z2202⟩,⟨Z2992,(R Z7323 u16 16),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7598,(R u65 Z62 65)⟩,⟨Z908,Z4856,Z908,Z908⟩,⟨Z1536,(R (R Z5752 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6751,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3599,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1070 87),Z5023,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1804 43),Z6036,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2602 113),(R Z6923 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z394,Z3845,Z394,Z394⟩,⟨Z1255,(R (R Z5220 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2018,(R Z6288 u16 16),Z2018,Z2018⟩,⟨(R (R Z2810 u23 23) u56 56),Z7191,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z609,Z4526,Z609,Z609⟩,⟨Z1378,(R (R Z5441 u62 62) u126 126),Z1378,Z1378⟩,⟨(R u107 Z2230 107),(R Z6478 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R Z7390 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R Z7658 u88 88),(R u65 Z116 65)⟩,⟨(R Z958 u23 23),Z4902,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1578,(R (R Z5800 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u49 Z2494 49),Z6789,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3656,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1102,(R Z5082 u78 78),Z1102,Z1102⟩,⟨Z1862,Z6088,Z1862,Z1862⟩,⟨(R Z2653 u56 56),(R Z6963 u95 95),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z470,Z3984,Z470,Z470⟩,⟨Z1302,(R (R Z5283 u62 62) u126 126),Z1302,Z1302⟩,⟨(R u102 Z2076 102),Z6330,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u120 Z2869 120),(R Z7229 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z688,Z4650,Z688,Z688⟩,⟨(R u28 Z1423 28),Z5588,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u43 Z2248 43),Z6528,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7426 u88 88) u95 95),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u95 95) u128 128),Z7470,(R u1 Z16 1)⟩,⟨Z810,Z4745,Z810,Z810⟩,⟨Z1474,(R (R Z5661 u62 62) u126 126),Z1474,Z1474⟩,⟨(R u45 Z2309 45),Z6630,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z172,Z3501,Z7791,Z172⟩,⟨Z996,(R (R Z4950 u62 62) u126 126),Z996,Z996⟩,⟨(R u64 (R u28 Z1643 28) 64),Z5956,(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨(R u113 Z2521 113),(R Z6848 u95 95),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3761,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1138,(R Z5137 u78 78),Z1138,Z1138⟩,⟨(R u109 Z1930 109),Z6198,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z7006,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z511 u78 78),Z4208,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1323 28),Z5358,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6394,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2960,(R Z7294 u16 16),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z7537,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4798,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1516 u95 95),Z5711,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u109 Z2327 109),Z6716,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z190,Z3553,Z190,Z190⟩,⟨Z1025,Z4996,Z1025,Z1025⟩,⟨(R u102 Z1769 102),(R Z6000 u95 95),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2553 113),Z6902,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z369,Z3811,Z369,Z369⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R Z5192 u62 62) u78 78) u126 126),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u102 Z1990 102),(R Z6242 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R (R Z2759 u38 38) u62 62),Z7138,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4461 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1355 u92 92),Z5389,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2206,(R Z6450 u88 88),Z2206,Z2206⟩,⟨Z2996,(R Z7330 u16 16),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,(R Z7608 u95 95),(R u65 Z66 65)⟩,⟨Z923,Z4863,Z923,Z923⟩,⟨(R Z1545 u62 62),(R (R Z5759 u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6760,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3608,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1077,Z5044,Z1077,Z1077⟩,⟨(R u107 Z1827 107),Z6050,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z6934 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3854,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1278,Z5248,Z1278,Z1278⟩,⟨Z2032,Z6300,Z2032,Z2032⟩,⟨(R u120 Z2816 120),Z7198,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z616 u92 92),Z4572,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5453,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u107 Z2235 107),(R Z6486 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7405,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R Z7678 u88 88),(R u65 Z126 65)⟩,⟨(R u87 Z968 87),(R Z4908 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1585,(R (R Z5816 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u49 Z2500 49),Z6801,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3684,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1106,(R Z5087 u78 78),Z1106,Z1106⟩,⟨Z1876,Z6110,Z1876,Z1876⟩,⟨(R u120 Z2661 120),(R Z6971 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z477,Z4032,Z477,Z477⟩,⟨Z1307,(R (R Z5305 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u120 Z2081 120),Z6338,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7236 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4688 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u28 Z1427 28),(R (R Z5606 u62 62) u126 126),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u43 Z2252 43),Z6578,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7430 u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3271 64),(R Z7489 u88 88),(R u65 Z21 65)⟩,⟨Z820,(R Z4763 u78 78),Z820,Z820⟩,⟨Z1490,Z5669,Z1490,Z1490⟩,⟨(R u109 Z2314 109),Z6666,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z176,Z3517,Z176,Z176⟩,⟨(R u28 Z1000 28),Z4960,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128),(R Z5968 u16 16),(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2525 49),Z6852,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3765,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1142 u88 88),(R Z5147 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1975 102),Z6208,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2714 113),Z7044,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4236,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1327,Z5368,Z1327,Z1327⟩,⟨Z2174,Z6414,Z2174,Z2174⟩,⟨(R Z2971 u62 62),(R (R Z7299 u16 16) u95 95),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R Z7571 u88 88),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4833,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1520,Z5722,Z1520,Z1520⟩,⟨(R u45 Z2333 45),Z6722,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z194,Z3581,Z194,Z194⟩,⟨(R Z1038 u88 88),Z5002,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1775 102),Z6007,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2557 113),Z6908,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3817,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1218,Z5201,Z1218,Z1218⟩,⟨(R u102 Z1994 102),(R Z6250 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2770 102),Z7142,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u28 Z579 28),Z4480,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1359 u92 92),(R (R Z5406 u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2219 43),(R (R Z6461 u88 88) u95 95),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u43 Z3005 43),(R (R Z7336 u16 16) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R Z7639 u88 88),(R u65 Z70 65)⟩,⟨Z929,Z4870,Z929,Z929⟩,⟨Z1556,(R (R Z5777 u62 62) u126 126),Z1556,Z1556⟩,⟨Z2479,(R Z6770 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z244,Z3632,Z244,Z244⟩,⟨Z1093,(R (R Z5056 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1838,Z6060,Z1838,Z1838⟩,⟨Z2626,Z6941,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1284,Z5258,Z1284,Z1284⟩,⟨Z2046,Z6308,Z2046,Z2046⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7215 u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4583 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u28 Z1415 28),(R (R Z5479 u62 62) u126 126),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u107 Z2239 107),(R Z6504 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u28 Z3061 28),Z7412,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩⟩,⟨⟨⟨Z139,Z3463,Z7712,Z139⟩,⟨(R u87 Z979 87),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1594 u23 23),(R (R Z5850 u62 62) u126 126),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3715,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1110,(R Z5096 u78 78),Z1110,Z1110⟩,⟨Z1884,(R Z6124 u88 88),Z1884,Z1884⟩,⟨(R u120 Z2665 120),(R Z6976 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z488,(R (R Z4116 u62 62) u126 126),Z488,Z488⟩,⟨(R u28 Z1311 28),Z5324,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u120 (R u102 Z2087 102) 120),Z6350,(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7244,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4704 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u28 Z1431 28),(R (R Z5623 u62 62) u126 126),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u107 Z2272 107),Z6585,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),(R Z7436 u95 95),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3153 u126 126),Z7454,(R u1 Z4 1)⟩,⟨Z772,(R (R Z4724 u62 62) u126 126),Z772,Z772⟩,⟨(R u28 Z1436 28),(R (R Z5641 u62 62) u126 126),(R u28 Z1436 28),(R u28 Z1436 28)⟩,⟨(R u107 Z2277 107),Z6594,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z160,Z3489,Z7727,Z160⟩,⟨Z989,Z4940,Z989,Z989⟩,⟨(R u64 Z1629 64),Z5861,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2512 113),(R Z6825 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z3733,Z309,Z309⟩,⟨Z1115,(R Z5116 u78 78),Z1115,Z1115⟩,⟨Z1889,(R Z6172 u16 16),Z1889,Z1889⟩,⟨(R u120 Z2671 120),Z6987,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z501,(R Z4166 u78 78),Z501,Z501⟩,⟨Z1316,Z5347,Z1316,Z1316⟩,⟨(R u120 Z2092 120),Z6368,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2928 113),Z7260,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3318,Z7513,(R u65 Z26 65)⟩,⟨(R Z825 u78 78),Z4781,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1500,(R (R Z5691 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6690,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z182,Z3525,Z182,Z182⟩,⟨Z1005,Z4979,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5982 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z6870,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z356,Z3793,Z356,Z356⟩,⟨(R u87 Z1186 87),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z1983 102),Z6220,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2726 113),Z7086,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4280,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1342,Z5377,Z1342,Z1342⟩,⟨Z2197,Z6424,Z2197,Z2197⟩,⟨Z2986,(R Z7311 u16 16),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z7583,(R u1 Z43 1)⟩,⟨Z905,(R (R Z4847 u62 62) u126 126),Z905,Z905⟩,⟨Z1530,(R (R Z5741 u62 62) u126 126),Z1530,Z1530⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6742,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3591,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1064 u23 23),Z5018,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z1793 43),Z6018,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),(R Z6917 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z384,Z3830,Z384,Z384⟩,⟨(R (R Z1226 u23 23) u56 56),Z5210,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2008,(R Z6268 u16 16),Z2008,Z2008⟩,⟨Z2787,(R Z7179 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z602,(R (R Z4508 u62 62) u126 126),Z602,Z602⟩,⟨(R u28 Z1365 28),(R (R Z5417 u62 62) u126 126),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2227 107),(R Z6472 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3031 107),(R Z7344 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,(R Z7655 u88 88),(R u1 Z91 1)⟩,⟨Z934,(R (R Z4896 u62 62) u126 126),Z934,Z934⟩,⟨Z1573,(R (R Z5786 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u49 Z2490 49),Z6784,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z268,Z3641,Z268,Z268⟩,⟨Z1099,(R Z5077 u78 78),Z1099,Z1099⟩,⟨Z1853,Z6076,Z1853,Z1853⟩,⟨(R Z2650 u56 56),(R Z6959 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨Z1296,(R (R Z5275 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2056,Z6322,Z2056,Z2056⟩,⟨Z2830,Z7223,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4614 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u28 Z1420 28),(R (R Z5501 u62 62) u126 126),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2245 43),Z6520,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3080,Z7421,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3237,Z7458,(R u1 Z9 1)⟩,⟨(R Z776 u95 95),(R (R Z4732 u62 62) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1467,(R (R Z5652 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u45 Z2301 45),(R Z6616 u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z165,Z3496,Z7779,Z165⟩,⟨Z993,Z4946,Z993,Z993⟩,⟨(R u28 Z1636 28),(R (R Z5868 u62 62) u126 126),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2518 113),Z6834,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z3758,Z328,Z328⟩,⟨Z1129,(R Z5128 u78 78),Z1129,Z1129⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6182,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2678,Z7003,Z2678,Z2678⟩⟩,⟨⟨(R Z508 u78 78),(R Z4188 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u28 Z1320 28),Z5353,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6382,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,Z7281,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3322,Z7534,(R u65 Z30 65)⟩,⟨(R Z829 u78 78),Z4793,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1513 u95 95),Z5701,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 Z2324 109),Z6713,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z187,Z3548,Z187,Z187⟩,⟨(R u28 Z1009 28),Z4988,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1755,Z5994,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z6889 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z363,Z3799,Z363,Z363⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R Z5181 u62 62) u78 78) u126 126),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨(R u102 Z1987 102),(R Z6234 u16 16),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7112 u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4312,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1352,Z5384,Z1352,Z1352⟩,⟨Z2203,Z6436,Z2203,Z2203⟩,⟨(R Z2993 u126 126),(R Z7325 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,Z7600,(R u65 Z63 65)⟩,⟨Z920,(R (R Z4857 u62 62) u126 126),Z920,Z920⟩,⟨Z1540,Z5754,Z1540,Z1540⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6752 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3601,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1071 87),Z5024,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1815 107),(R Z6040 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z6928 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z397,Z3847,Z397,Z397⟩,⟨Z1260,Z5236,Z1260,Z1260⟩,⟨Z2020,Z6294,Z2020,Z2020⟩,⟨(R (R Z2811 u23 23) u56 56),Z7193,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4546 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1400,Z5443,Z1400,Z1400⟩,⟨(R u107 Z2232 107),(R Z6480 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7398,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R (R Z7663 u88 88) u95 95),(R u65 Z117 65)⟩,⟨(R Z959 u23 23),(R (R Z4903 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1579,(R (R Z5805 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u49 Z2495 49),(R Z6794 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3670,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1103,(R Z5083 u78 78),Z1103,Z1103⟩,⟨Z1863,Z6096,Z1863,Z1863⟩,⟨(R Z2654 u56 56),Z6964,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z471,Z4004,Z471,Z471⟩,⟨Z1304,Z5295,Z1304,Z1304⟩,⟨(R u102 Z2077 102),Z6332,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u120 Z2872 120),(R Z7231 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4666 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u28 Z1424 28),Z5595,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u43 Z2249 43),(R Z6570 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7427 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3261 u95 95) u128 128),Z7475,(R u1 Z18 1)⟩,⟨Z811,(R (R Z4749 u62 62) u126 126),Z811,Z811⟩,⟨Z1475,Z5662,Z1475,Z1475⟩,⟨(R u45 Z2310 45),Z6634,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z173,Z3503,Z7792,Z173⟩,⟨(R u28 Z997 28),Z4951,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128),Z5962,(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128)⟩,⟨Z2522,Z6849,Z2522,Z2522⟩⟩,⟨⟨Z335,Z3762,Z335,Z335⟩,⟨Z1139,(R Z5138 u78 78),Z1139,Z1139⟩,⟨(R u109 Z1936 109),(R Z6202 u95 95),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2694 49),Z7007,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨Z1324,Z5360,Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6402 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2962,(R (R Z7295 u16 16) u88 88),Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z35,Z3326,(R Z7567 u88 88),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4800,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1517,Z5712,Z1517,Z1517⟩,⟨(R u109 Z2328 109),Z6718,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z191,Z3555,Z191,Z191⟩,⟨Z1031,Z4997,Z1031,Z1031⟩,⟨(R u102 Z1770 102),Z6002,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2554 113),Z6904,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z372,Z3813,Z372,Z372⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),Z5196,(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨(R u102 Z1991 102),(R Z6244 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z7139,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z559,(R (R Z4462 u62 62) u126 126),Z559,Z559⟩,⟨(R Z1356 u92 92),(R (R Z5401 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2212 43),(R Z6452 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2997 u126 126),(R (R Z7332 u16 16) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,Z7628,(R u65 Z67 65)⟩,⟨Z924,Z4865,Z924,Z924⟩,⟨Z1546,Z5769,Z1546,Z1546⟩,⟨Z2435,(R Z6764 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3610,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1082 87),(R (R Z5045 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1830 107),Z6052,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),Z6935,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3861,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1279,Z5255,Z1279,Z1279⟩,⟨Z2041,(R Z6302 u88 88),Z2041,Z2041⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7199,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z617 u92 92),Z4580,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1410 u92 92),Z5457,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2236 107),(R Z6488 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3047,Z7406,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R Z7683 u88 88),(R u65 Z127 65)⟩,⟨(R u87 Z969 87),(R Z4911 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1588,(R (R Z5841 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u49 Z2502 49),(R Z6806 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z285,Z3707,Z285,Z285⟩,⟨Z1107,(R Z5089 u78 78),Z1107,Z1107⟩,⟨Z1879,Z6112,Z1879,Z1879⟩,⟨Z2662,(R Z6973 u88 88),Z2662,Z2662⟩⟩,⟨⟨Z478,(R (R Z4042 u62 62) u126 126),Z478,Z478⟩,⟨(R u28 Z1308 28),(R (R Z5310 u62 62) u126 126),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u120 Z2083 120),Z6340,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7239,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z697 u16 16),Z4689,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u28 Z1428 28),Z5614,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u107 Z2269 107),Z6580,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,(R Z7431 u88 88),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3274 64),Z7492,(R u65 Z22 65)⟩,⟨Z821,(R Z4765 u78 78),Z821,Z821⟩,⟨Z1491,(R (R Z5670 u62 62) u126 126),Z1491,Z1491⟩,⟨(R u109 Z2315 109),Z6674,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z177,Z3519,Z177,Z177⟩,⟨Z1001,Z4961,Z1001,Z1001⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5970,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2526 49),Z6853,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3767,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1143 u88 88),(R Z5148 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1976 102),Z6210,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2718 113),(R Z7055 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4246 u62 62) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1338,(R (R Z5371 u62 62) u126 126),Z1338,Z1338⟩,⟨Z2175,Z6416,Z2175,Z2175⟩,⟨(R Z2972 u62 62),(R Z7302 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z7573 u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4835,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1521,(R (R Z5723 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u45 Z2336 45),Z6725,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3582,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5007,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z1776 102),Z6008,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2558 113),Z6910,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3818,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1222 u23 23),Z5203,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u102 Z1995 102),(R Z6252 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u120 (R u102 Z2772 102) 120),(R Z7173 u16 16),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4494,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1360,Z5407,Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R (R Z6464 u88 88) u95 95),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),(R (R Z7337 u16 16) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,(R Z7641 u88 88),(R u65 Z71 65)⟩,⟨Z930,(R (R Z4874 u62 62) u126 126),Z930,Z930⟩,⟨(R (R Z1568 u78 78) u126 126),Z5778,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R Z2482 u128 128),(R Z6774 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z247,Z3633,Z247,Z247⟩,⟨Z1095,(R Z5063 u78 78),Z1095,Z1095⟩,⟨Z1841,Z6066,Z1841,Z1841⟩,⟨Z2628,Z6942,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1286,Z5265,Z1286,Z1286⟩,⟨Z2047,Z6314,Z2047,Z2047⟩,⟨(R u120 Z2821 120),Z7216,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4584 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1416 28),(R (R Z5492 u62 62) u126 126),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2240 107),Z6506,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3063 64),Z7414,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z141,Z3464,Z7713,Z141⟩,⟨(R u87 Z980 87),Z4927,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1596 u23 23),(R (R Z5852 u62 62) u126 126),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u113 Z2508 113),(R Z6818 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3716,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1111,(R Z5099 u78 78),Z1111,Z1111⟩,⟨Z1885,Z6126,Z1885,Z1885⟩,⟨(R u120 Z2666 120),(R Z6977 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z489,(R Z4124 u78 78),Z489,Z489⟩,⟨Z1312,(R (R Z5325 u62 62) u126 126),Z1312,Z1312⟩,⟨(R u102 Z2088 102),(R Z6354 u88 88),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2893,Z7246,Z2893,Z2893⟩⟩,⟨⟨(R Z748 u16 16),Z4706,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u28 Z1432 28),Z5624,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2273 107),Z6586,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3145 109),Z7438,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,Z7455,(R u1 Z5 1)⟩,⟨(R Z773 u95 95),(R (R Z4729 u62 62) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u28 Z1437 28),(R (R Z5645 u62 62) u126 126),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u107 Z2278 107),(R Z6604 u95 95),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z161,Z3491,Z7728,Z161⟩,⟨Z990,Z4941,Z990,Z990⟩,⟨(R u28 Z1630 28),(R (R Z5862 u62 62) u126 126),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2513 113),Z6830,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z315,Z3735,Z315,Z315⟩,⟨Z1126,(R Z5124 u78 78),Z1126,Z1126⟩,⟨Z1890,Z6174,Z1890,Z1890⟩,⟨(R u120 Z2672 120),Z6988,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z505,(R Z4168 u78 78),Z505,Z505⟩,⟨Z1317,Z5349,Z1317,Z1317⟩,⟨(R u120 Z2094 120),(R Z6370 u95 95),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2930 113),Z7261,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,(R Z7531 u95 95),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),(R (R Z4782 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1501,Z5692,Z1501,Z1501⟩,⟨(R u109 Z2321 109),Z6694,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z184,Z3545,Z184,Z184⟩,⟨(R u28 Z1006 28),Z4981,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1731,(R Z5984 u88 88),Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z6871,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z357,Z3794,Z357,Z357⟩,⟨(R u87 Z1187 87),(R Z5156 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z1984 102),Z6222,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2731,(R Z7087 u95 95),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),Z4296,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1343,Z5379,Z1343,Z1343⟩,⟨Z2200,Z6426,Z2200,Z2200⟩,⟨Z2987,(R (R Z7320 u16 16) u88 88),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,Z7584,(R u1 Z44 1)⟩,⟨Z906,Z4848,Z906,Z906⟩,⟨Z1531,(R (R Z5745 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6748 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1065 u23 23),(R (R Z5019 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z1801 43),Z6022,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2587 49),(R Z6919 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z390,Z3842,Z390,Z390⟩,⟨(R Z1227 u56 56),Z5211,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2012,(R Z6274 u16 16),Z2012,Z2012⟩,⟨Z2801,Z7189,Z2801,Z2801⟩⟩,⟨⟨Z604,Z4512,Z604,Z604⟩,⟨Z1371,Z5431,Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R Z6474 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),(R (R Z7362 u16 16) u95 95),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R Z7656 u88 88),(R u1 Z100 1)⟩,⟨Z936,Z4897,Z936,Z936⟩,⟨Z1575,(R (R Z5788 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u49 Z2491 49),Z6787,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3653,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1100,(R Z5078 u78 78),Z1100,Z1100⟩,⟨Z1856,Z6084,Z1856,Z1856⟩,⟨(R Z2651 u56 56),Z6960,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z460,Z3887,Z460,Z460⟩,⟨Z1299,Z5276,Z1299,Z1299⟩,⟨Z2058,Z6326,Z2058,Z2058⟩,⟨(R u87 Z2833 87),Z7225,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4616 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u28 Z1421 28),(R (R Z5506 u62 62) u126 126),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2246 43),Z6522,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3092,(R Z7423 u88 88),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3248,Z7459,(R u1 Z12 1)⟩,⟨Z808,Z4736,Z808,Z808⟩,⟨Z1468,Z5653,Z1468,Z1468⟩,⟨(R u45 Z2306 45),(R Z6618 u95 95),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z166,Z3498,Z7783,Z166⟩,⟨(R u28 Z994 28),Z4947,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u64 (R u28 Z1638 28) 64),(R (R Z5872 u62 62) u126 126),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R u113 Z2519 113),Z6835,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3759,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1130,(R Z5135 u78 78),Z1130,Z1130⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6186 u88 88),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2681,Z7004,Z2681,Z2681⟩⟩,⟨⟨Z509,Z4204,Z509,Z509⟩,⟨(R u28 Z1321 28),Z5356,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6386,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2949,Z7283,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3323,Z7535,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4796,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1514 u95 95),(R (R Z5705 u62 62) u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 Z2325 109),Z6714,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3550,Z188,Z188⟩,⟨Z1018,(R (R Z4989 u62 62) u126 126),Z1018,Z1018⟩,⟨(R Z1756 u38 38),Z5996,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2551 113),Z6892,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z365,Z3800,Z365,Z365⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R Z5185 u62 62) u78 78) u126 126),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨(R u102 Z1988 102),(R Z6236 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R (R Z2757 u38 38) u56 56),Z7123,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4362 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,Z5387,Z1353,Z1353⟩,⟨Z2204,Z6438,Z2204,Z2204⟩,⟨(R Z2994 u126 126),(R Z7327 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z7601,(R u65 Z64 65)⟩,⟨Z921,Z4858,Z921,Z921⟩,⟨(R Z1541 u62 62),Z5756,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6755,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3602,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1072 87),(R (R Z5027 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1818 107),Z6042,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z6932,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3848,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1275,(R (R Z5245 u62 62) u126 126),Z1275,Z1275⟩,⟨Z2021,Z6296,Z2021,Z2021⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7194 u95 95),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4548 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5451,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u107 Z2233 107),(R Z6482 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R Z7399 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R Z7669 u88 88),(R u65 Z118 65)⟩,⟨Z960,(R Z4905 u78 78),Z960,Z960⟩,⟨Z1582,(R (R Z5809 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u49 Z2496 49),Z6797,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3680,Z276,Z276⟩,⟨Z1104,(R Z5085 u78 78),Z1104,Z1104⟩,⟨Z1873,Z6102,Z1873,Z1873⟩,⟨(R u120 Z2659 120),Z6967,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z472,Z4012,Z472,Z472⟩,⟨Z1305,(R (R Z5296 u62 62) u126 126),Z1305,Z1305⟩,⟨(R u120 (R u102 Z2078 102) 120),Z6334,(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨(R u120 Z2878 120),(R Z7233 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4668 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 Z1425 28),(R (R Z5596 u62 62) u126 126),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u43 Z2250 43),(R Z6572 u95 95),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3102 u92 92),(R Z7428 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3262 u95 95) u128 128),Z7479,(R u65 Z19 65)⟩,⟨Z812,(R Z4752 u78 78),Z812,Z812⟩,⟨Z1477,Z5666,Z1477,Z1477⟩,⟨(R u45 Z2312 45),Z6640,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z174,Z3505,Z174,Z174⟩,⟨(R u28 Z998 28),Z4953,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),Z5964,(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3763,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1140,(R Z5143 u78 78),Z1140,Z1140⟩,⟨(R u102 Z1972 102),(R Z6204 u95 95),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2700 49),Z7018,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z516 43),Z4220,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1325,(R (R Z5361 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2155,(R Z6404 u88 88),Z2155,Z2155⟩,⟨(R Z2968 u62 62),(R Z7296 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R Z7569 u88 88),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1518 u95 95),(R (R Z5715 u62 62) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2329,(R Z6719 u88 88),Z2329,Z2329⟩⟩,⟨⟨Z192,Z3557,Z192,Z192⟩,⟨(R (R Z1036 u88 88) u92 92),Z4999,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1772,Z6005,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z6905 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3814,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1213,Z5197,Z1213,Z1213⟩,⟨(R u102 Z1992 102),(R (R Z6245 u16 16) u88 88),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z7140,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨Z565,(R (R Z4464 u62 62) u126 126),Z565,Z565⟩,⟨(R Z1357 u92 92),Z5402,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2214 43),(R Z6458 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2998 u126 126),(R (R Z7334 u16 16) u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,(R Z7636 u88 88),(R u65 Z68 65)⟩,⟨Z926,(R (R Z4866 u62 62) u126 126),Z926,Z926⟩,⟨Z1547,Z5771,Z1547,Z1547⟩,⟨(R Z2457 u16 16),(R Z6766 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1083 87),(R (R Z5049 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1833,(R Z6054 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6937,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3866,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1281,(R (R Z5256 u62 62) u126 126),Z1281,Z1281⟩,⟨Z2043,(R Z6304 u88 88),Z2043,Z2043⟩,⟨(R u120 Z2818 120),Z7200,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z618,(R (R Z4581 u62 62) u126 126),Z618,Z618⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5462 u62 62) u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u107 Z2237 107),Z6498,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3052,Z7409,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R Z7697 u95 95),(R u65 Z128 65)⟩,⟨Z970,(R Z4912 u78 78),Z970,Z970⟩,⟨Z1591,Z5842,Z1591,Z1591⟩,⟨(R u49 Z2505 49),Z6807,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3708,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1108,(R Z5090 u78 78),Z1108,Z1108⟩,⟨Z1882,Z6114,Z1882,Z1882⟩,⟨Z2663,(R (R Z6974 u88 88) u95 95),Z2663,Z2663⟩⟩,⟨⟨Z480,(R (R Z4044 u62 62) u126 126),Z480,Z480⟩,⟨(R u28 Z1309 28),(R (R Z5312 u62 62) u126 126),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u120 Z2085 120),Z6342,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7240 u95 95),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z724,Z4691,Z724,Z724⟩,⟨(R u28 Z1429 28),(R (R Z5615 u62 62) u126 126),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u107 Z2270 107),Z6582,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),(R Z7432 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3283 64),(R Z7503 u88 88),(R u65 Z23 65)⟩,⟨Z822,(R (R (R Z4766 u62 62) u78 78) u126 126),Z822,Z822⟩,⟨Z1497,Z5671,Z1497,Z1497⟩,⟨(R u109 Z2316 109),Z6676,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z178,Z3521,Z178,Z178⟩,⟨Z1002,Z4963,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5972,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6857 u95 95),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z348,Z3769,Z348,Z348⟩,⟨(R Z1144 u88 88),(R Z5151 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1979 102),Z6214,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2719 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4248 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1339,Z5372,Z1339,Z1339⟩,⟨Z2176,(R Z6418 u95 95),Z2176,Z2176⟩,⟨Z2975,(R Z7303 u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R Z7574 u88 88),(R u1 Z40 1)⟩,⟨Z883,(R (R Z4836 u62 62) u126 126),Z883,Z883⟩,⟨Z1522,Z5735,Z1522,Z1522⟩,⟨(R u109 Z2356 109),(R Z6732 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3583,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5010 u62 62) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1781,Z6010,Z1781,Z1781⟩,⟨Z2574,Z6912,Z2574,Z2574⟩⟩,⟨⟨Z380,Z3821,Z380,Z380⟩,⟨(R (R Z1223 u23 23) u56 56),Z5205,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z1997,(R Z6260 u16 16),Z1997,Z1997⟩,⟨(R u120 Z2773 120),(R Z7175 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z592,Z4496,Z592,Z592⟩,⟨(R u28 Z1361 28),(R (R Z5410 u62 62) u126 126),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u43 Z2224 43),(R Z6466 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),(R (R Z7338 u16 16) u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z87,Z3417,(R (R Z7652 u88 88) u95 95),Z87⟩,⟨Z931,Z4886,Z931,Z931⟩,⟨(R (R Z1569 u78 78) u126 126),Z5780,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R Z2484 u128 128),Z6779,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z249,Z3635,Z249,Z249⟩,⟨Z1096,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1096,Z1096⟩,⟨Z1849,Z6068,Z1849,Z1849⟩,⟨Z2644,Z6944,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,(R (R Z5266 u62 62) u126 126),Z1287,Z1287⟩,⟨Z2048,Z6316,Z2048,Z2048⟩,⟨(R u120 (R u87 Z2822 87) 120),Z7218,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4588,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1417 28),Z5494,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u107 Z2241 107),Z6510,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u28 Z3065 28) 64),(R Z7415 u95 95),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩⟩,⟨⟨⟨Z151,Z3465,Z7714,Z151⟩,⟨(R u87 Z981 87),Z4934,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1625,(R (R Z5855 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R Z6820 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨Z1112,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1112,Z1112⟩,⟨Z1886,Z6134,Z1886,Z1886⟩,⟨(R u120 Z2667 120),(R Z6978 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z495,(R Z4144 u78 78),Z495,Z495⟩,⟨Z1313,Z5342,Z1313,Z1313⟩,⟨(R u120 (R u102 Z2089 102) 120),(R Z6356 u88 88),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R u49 Z2902 49),(R Z7257 u95 95),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4721 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u28 Z1433 28),(R (R Z5636 u62 62) u126 126),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u107 Z2274 107),Z6587,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3147 109),Z7440,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3218 64),Z7456,(R u1 Z6 1)⟩,⟨(R Z774 u95 95),(R (R Z4730 u62 62) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u28 Z1439 28),Z5646,(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨(R u45 Z2298 45),(R Z6612 u95 95),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z162,Z3493,(R Z7772 u95 95),Z162⟩,⟨(R u28 Z991 28),Z4942,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u64 (R u28 Z1632 28) 64),(R (R Z5866 u62 62) u126 126),(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u113 Z2515 113),Z6832,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z318,Z3741,Z318,Z318⟩,⟨Z1127,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1127,Z1127⟩,⟨(R u45 Z1904 45),Z6176,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2673 120),Z6990,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 Z1318 28),(R (R Z5350 u62 62) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u120 Z2095 120),(R Z6372 u95 95),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2937 113),Z7263,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3320,Z7532,(R u65 Z28 65)⟩,⟨(R Z827 u78 78),Z4788,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1509,(R (R Z5696 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u109 Z2322 109),Z6696,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3546,Z185,Z185⟩,⟨(R u28 Z1007 28),Z4982,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1746,Z5986,Z1746,Z1746⟩,⟨(R u49 Z2532 49),Z6872,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z359,Z3795,Z359,Z359⟩,⟨(R u87 Z1190 87),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z1985 102),Z6226,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2734,Z7098,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4306 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1350,(R (R Z5380 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2201,Z6430,Z2201,Z2201⟩,⟨Z2988,(R Z7321 u16 16),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z7586,(R u1 Z45 1)⟩,⟨Z907,Z4854,Z907,Z907⟩,⟨Z1533,(R (R Z5750 u62 62) u126 126),Z1533,Z1533⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6749,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3598,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1067,Z5020,Z1067,Z1067⟩,⟨(R u43 Z1802 43),Z6032,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z392,Z3843,Z392,Z392⟩,⟨Z1254,Z5219,Z1254,Z1254⟩,⟨Z2017,(R Z6280 u16 16),Z2017,Z2017⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7190 u88 88),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z606,Z4516,Z606,Z606⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨(R u107 Z2229 107),(R Z6476 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),(R Z7366 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R Z7657 u88 88),(R u65 Z115 65)⟩,⟨(R Z957 u23 23),(R (R Z4901 u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1576,Z5799,Z1576,Z1576⟩,⟨(R u49 Z2492 49),Z6788,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3654,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1101,(R Z5079 u78 78),Z1101,Z1101⟩,⟨Z1859,Z6086,Z1859,Z1859⟩,⟨Z2652,Z6962,Z2652,Z2652⟩⟩,⟨⟨Z466,(R Z3980 u78 78),Z466,Z466⟩,⟨Z1301,Z5282,Z1301,Z1301⟩,⟨Z2067,Z6328,Z2067,Z2067⟩,⟨(R u120 Z2867 120),(R Z7227 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z665 u78 78),Z4620,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u28 Z1422 28),(R (R Z5508 u62 62) u126 126),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 Z2247 43),Z6526,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3099 u128 128),(R Z7425 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3258 u128 128),(R Z7464 u95 95),(R u1 Z14 1)⟩,⟨Z809,Z4741,Z809,Z809⟩,⟨Z1471,Z5660,Z1471,Z1471⟩,⟨(R u45 Z2307 45),(R Z6624 u95 95),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z167,Z3500,Z7787,Z167⟩,⟨Z995,Z4949,Z995,Z995⟩,⟨(R u64 Z1640 64),Z5903,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2520 113),Z6836,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3760,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1131,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1131,Z1131⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6190,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u49 Z2682 49),Z7005,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4206,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1322 28),Z5357,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6390,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2956,Z7288,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,Z7536,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4797 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1515 u95 95),(R (R Z5707 u62 62) u126 126),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u109 Z2326 109),(R Z6715 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,Z3551,Z189,Z189⟩,⟨Z1019,Z4992,Z1019,Z1019⟩,⟨(R u102 Z1768 102),(R Z5998 u95 95),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2552 113),Z6895,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z366,Z3810,Z366,Z366⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5190 u62 62) u78 78) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u102 Z1989 102),(R Z6240 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z7124,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4364 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1354 u92 92),(R (R Z5388 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2205,Z6442,Z2205,Z2205⟩,⟨(R Z2995 u126 126),(R Z7328 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z7603,(R u65 Z65 65)⟩,⟨Z922,Z4859,Z922,Z922⟩,⟨(R Z1544 u62 62),Z5758,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6758,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3606,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,(R (R Z5040 u62 62) u126 126),Z1076,Z1076⟩,⟨(R u107 Z1819 107),Z6044,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6933,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3849,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1276,Z5247,Z1276,Z1276⟩,⟨Z2026,Z6298,Z2026,Z2026⟩,⟨(R u120 Z2815 120),Z7196,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z615 u92 92),Z4568,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5452 u62 62) u126 126),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u107 Z2234 107),(R Z6484 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z7402,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,(R Z7674 u88 88),(R u65 Z125 65)⟩,⟨(R u87 Z967 87),(R Z4906 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1584,(R (R Z5814 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u49 Z2499 49),Z6800,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3683,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1105,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1105,Z1105⟩,⟨Z1875,(R Z6108 u16 16),Z1875,Z1875⟩,⟨(R u120 Z2660 120),Z6969,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z475,Z4016,Z475,Z475⟩,⟨Z1306,(R (R Z5301 u62 62) u126 126),Z1306,Z1306⟩,⟨(R u102 Z2079 102),Z6336,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7234 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4686 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u28 Z1426 28),Z5598,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u43 Z2251 43),Z6574,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7429 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3270 64),Z7484,(R u65 Z20 65)⟩,⟨Z813,(R Z4758 u78 78),Z813,Z813⟩,⟨Z1489,Z5667,Z1489,Z1489⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z175,Z3506,Z175,Z175⟩,⟨Z999,Z4954,Z999,Z999⟩,⟨(R (R (R Z1675 u88 88) u95 95) u128 128),(R Z5966 u16 16),(R (R (R Z1675 u88 88) u95 95) u128 128),(R (R (R Z1675 u88 88) u95 95) u128 128)⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3764,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1141,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1141,Z1141⟩,⟨(R u102 Z1973 102),Z6206,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2708 113),Z7032,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4232,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1326,Z5366,Z1326,Z1326⟩,⟨Z2172,Z6406,Z2172,Z2172⟩,⟨Z2970,(R Z7298 u16 16),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,(R (R Z7570 u88 88) u95 95),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4811 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1519,Z5716,Z1519,Z1519⟩,⟨(R u45 Z2330 45),Z6720,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z193,Z3559,Z193,Z193⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5000 u62 62) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u102 Z1774 102),Z6006,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2556 113),Z6906,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3816,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1215,Z5198,Z1215,Z1215⟩,⟨(R u102 Z1993 102),(R (R Z6248 u16 16) u88 88),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u120 Z2764 120),Z7141,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u28 Z573 28),Z4476,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1358,Z5405,Z1358,Z1358⟩,⟨(R u43 Z2216 43),(R Z6460 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R (R (R Z7335 u16 16) u88 88) u95 95),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R Z7638 u88 88),(R u65 Z69 65)⟩,⟨Z927,Z4867,Z927,Z927⟩,⟨Z1550,(R (R Z5772 u62 62) u126 126),Z1550,Z1550⟩,⟨Z2476,(R (R Z6767 u16 16) u88 88),Z2476,Z2476⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1088,(R (R Z5054 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1837,(R Z6056 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6938 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1283,Z5257,Z1283,Z1283⟩,⟨Z2044,Z6306,Z2044,Z2044⟩,⟨(R u120 Z2819 120),Z7206,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4582 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u28 Z1414 28),(R (R Z5471 u62 62) u126 126),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2238 107),(R Z6502 u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R u28 Z3059 28) 64),(R Z7411 u88 88),(R u64 (R u28 Z3059 28) 64),(R u64 (R u28 Z3059 28) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,Z7703,(R u65 Z130 65)⟩,⟨Z971,(R Z4915 u78 78),Z971,Z971⟩,⟨(R Z1593 u23 23),(R (R Z5845 u62 62) u126 126),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2506 113),Z6809,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3710,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1109,(R Z5091 u78 78),Z1109,Z1109⟩,⟨Z1883,Z6118,Z1883,Z1883⟩,⟨Z2664,(R Z6975 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z483,(R (R Z4114 u62 62) u126 126),Z483,Z483⟩,⟨(R u28 Z1310 28),Z5321,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u102 Z2086 102),Z6344,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7242,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4702 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1430 28),Z5622,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2271 107),Z6584,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3125 45),Z7435,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7506 u88 88),(R u65 Z24 65)⟩,⟨Z823,(R Z4767 u78 78),Z823,Z823⟩,⟨Z1498,(R (R Z5678 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u109 Z2317 109),Z6678,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z179,Z3522,Z179,Z179⟩,⟨(R u28 Z1003 28),(R (R Z4964 u62 62) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5974,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z6863,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3773,Z353,Z353⟩,⟨(R Z1145 u88 88),(R Z5152 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1981 102),Z6216,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2720 113),(R Z7059 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z532 43),Z4268,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1340,Z5373,Z1340,Z1340⟩,⟨Z2177,(R Z6420 u95 95),Z2177,Z2177⟩,⟨Z2976,(R Z7307 u16 16),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,(R Z7576 u88 88),(R u1 Z41 1)⟩,⟨Z894,Z4844,Z894,Z894⟩,⟨Z1525,(R (R Z5736 u62 62) u126 126),Z1525,Z1525⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6736 u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3585,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,Z5012,Z1042,Z1042⟩,⟨Z1784,Z6014,Z1784,Z1784⟩,⟨Z2575,Z6913,Z2575,Z2575⟩⟩,⟨⟨Z381,Z3823,Z381,Z381⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5206 u62 62) u126 126),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2000,(R (R Z6261 u16 16) u95 95),Z2000,Z2000⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R Z7176 u16 16) u88 88),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z593,Z4503,Z593,Z593⟩,⟨(R u28 Z1362 28),Z5411,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2225 43),(R Z6468 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),(R (R Z7339 u16 16) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z88,Z3418,(R Z7653 u88 88),Z88⟩,⟨Z932,(R (R Z4887 u62 62) u126 126),Z932,Z932⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5781 u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R Z2485 u128 128),Z6780,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z258,Z3637,Z258,Z258⟩,⟨Z1097,(R Z5075 u78 78),Z1097,Z1097⟩,⟨Z1850,(R Z6070 u95 95),Z1850,Z1850⟩,⟨Z2648,(R Z6947 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1292,Z5267,Z1292,Z1292⟩,⟨Z2049,(R Z6318 u95 95),Z2049,Z2049⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7220,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4600,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 Z1418 28),Z5496,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2243 43),Z6514,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u28 Z3067 28),Z7418,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩,⟨⟨⟨Z158,Z3467,Z7718,Z158⟩,⟨Z982,(R (R Z4935 u62 62) u126 126),Z982,Z982⟩,⟨(R u28 Z1626 28),Z5856,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2510 113),(R Z6823 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z302,Z3721,Z302,Z302⟩,⟨Z1113,(R Z5101 u78 78),Z1113,Z1113⟩,⟨Z1887,(R Z6138 u95 95),Z1887,Z1887⟩,⟨Z2668,(R Z6980 u88 88),Z2668,Z2668⟩⟩,⟨⟨Z499,(R Z4148 u78 78),Z499,Z499⟩,⟨Z1314,Z5343,Z1314,Z1314⟩,⟨(R u102 Z2090 102),Z6358,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u113 Z2921 113),Z7258,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z752,(R (R Z4722 u62 62) u126 126),Z752,Z752⟩,⟨(R u28 Z1434 28),Z5637,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u107 Z2275 107),Z6588,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3150 109),Z7442,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36904 ok36904)
