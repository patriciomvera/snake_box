import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30536 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 218393) (lf 5639) (lf 5639)) (node (lf 24606232199) (lf 6767375974161424) (lf 24606232199) (lf 24606232199)) (node (lf 97855) (lf 24474840116) (lf 97855) (lf 97855)) (node (lf 48719) (lf 8174203796737060) (lf 48719) (lf 48719))) (node (node (lf 7047339141565572) (lf 210263) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 62225061) (lf 7470652178059288) (lf 62225061) (lf 62225061)) (node (lf 17618139969712) (lf 8739493169369146) (lf 17618139969712) (lf 17618139969712)) (node (lf 17073762832552) (lf 8598067143015472) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 4463113) (lf 14044985595928) (lf 4463113) (lf 4463113)) (node (lf 7395894803) (lf 6415534129699870) (lf 7395894803) (lf 7395894803)) (node (lf 10354461197) (lf 34156379256) (lf 10354461197) (lf 10354461197)) (lf 34022484661)) (node (node (lf 20574972553) (lf 50366016) (lf 20574972553) (lf 20574972553)) (node (lf 33201942183) (lf 8738253802859560) (lf 33201942183) (lf 33201942183)) (node (lf 6128982939130169364) (lf 12250872046604) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 6849983639570143324))) (node (node (node (lf 6836920372497540) (lf 216361) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14105727527) (lf 8738250581634064) (lf 14105727527) (lf 14105727527)) (node (lf 17062196767) (lf 8950048842350644) (lf 17062196767) (lf 17062196767)) (node (lf 124647) (lf 8597928093448228) (lf 124647) (lf 124647))) (node (node (lf 44906123) (lf 209251) (lf 44906123) (lf 44906123)) (node (lf 8468059663) (lf 8949220450527256) (lf 8468059663) (lf 8468059663)) (node (lf 8036632798268098) (lf 8739493974675520) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16805844557) (lf 16380497262648) (lf 16805844557) (lf 16805844557))) (node (node (lf 14317311564936) (lf 17475986540062) (lf 14317311564936) (lf 14317311564936)) (node (lf 92725) (lf 6556821374921758) (lf 92725) (lf 92725)) (node (lf 7754883078391948) (lf 28369254456) (lf 7754883078391948) (lf 7754883078391948)) (lf 65400563)) (node (node (lf 31259) (lf 55658068) (lf 31259) (lf 31259)) (node (lf 16255315481) (lf 28498241576) (lf 16255315481) (lf 16255315481)) (node (lf 60951) (lf 6907563439311886) (lf 60951) (lf 60951)) (lf 8918858818762940))) (node (node (node (lf 10231303) (lf 219447) (lf 10231303) (lf 10231303)) (node (lf 31317118629) (lf 27418204176) (lf 31317118629) (lf 31317118629)) (node (lf 25684700831) (lf 8953897133076532) (lf 25684700831) (lf 25684700831)) (node (lf 61196965) (lf 17614499770406) (lf 61196965) (lf 61196965))) (node (node (lf 10615529999) (lf 211325) (lf 10615529999) (lf 10615529999)) (node (lf 32128196267) (lf 7472301445513240) (lf 32128196267) (lf 32128196267)) (node (lf 14114132551) (lf 8883529998987328) (lf 14114132551) (lf 14114132551)) (node (lf 34288291503) (lf 7331843665856572) (lf 34288291503) (lf 34288291503))) (node (node (lf 24333593235) (lf 14591925725230) (lf 24333593235) (lf 24333593235)) (node (lf 15718443541) (lf 25811255326) (lf 15718443541) (lf 15718443541)) (node (lf 32132404879) (lf 8174062599686152) (lf 32132404879) (lf 32132404879)) (lf 6777925770117435448)) (node (node (lf 25543126158) (lf 5569595485728784) (lf 25543126158) (lf 25543126158)) (node (lf 25685227187) (lf 8738254608165934) (lf 25685227187) (lf 25685227187)) (node (lf 63069) (lf 11289873106964) (lf 63069) (lf 63069)) (lf 17626477227246))) (node (node (node (lf 20573393543) (lf 216393) (lf 20573393543) (lf 20573393543)) (node (lf 49108619) (lf 6555171302161432) (lf 49108619) (lf 49108619)) (node (lf 17071673) (lf 8880504999811126) (lf 17071673) (lf 17071673)) (node (lf 64868007) (lf 6697972791801898) (lf 64868007) (lf 64868007))) (node (node (lf 23529856647) (lf 13425300239376) (lf 23529856647) (lf 23529856647)) (node (lf 20897309675536) (lf 33325903896) (lf 20897309675536) (lf 20897309675536)) (node (lf 31327621769) (lf 8740320219015244) (lf 31327621769) (lf 31327621769)) (lf 16271074901)) (node (node (lf 14429703) (lf 17343527843892) (lf 14429703) (lf 14429703)) (node (lf 32930876053) (lf 8881051534403614) (lf 32930876053) (lf 32930876053)) (node (lf 28105347729) (lf 8387367857063944) (lf 28105347729) (lf 28105347729)) (lf 33355371)) (node (node (lf 87715) (lf 6766276462525456) (lf 87715) (lf 87715)) (node (lf 32799291) (lf 8880229048160302) (lf 32799291) (lf 32799291)) (node (lf 104091) (lf 17612083851284) (lf 104091) (lf 104091)) (lf 67500737)))) (node (node (node (node (lf 75397) (lf 215325) (lf 75397) (lf 75397)) (node (lf 31052353159) (lf 6415944567515152) (lf 31052353159) (lf 31052353159)) (node (lf 17062723131) (lf 6768205439726644) (lf 17062723131) (lf 17062723131)) (node (lf 67221712) (lf 12254093272100) (lf 67221712) (lf 67221712))) (node (node (lf 7048439728771716) (lf 218455) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 16243075667084) (lf 8948395816800280) (lf 16243075667084) (lf 16243075667084)) (node (lf 101059) (lf 27697650746) (lf 101059) (lf 101059)) (node (lf 28087851) (lf 13492926050354) (lf 28087851) (lf 28087851))) (node (node (lf 4902734445166467080) (lf 17343520503832) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 5516420955041973266) (lf 8737702704864286) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 5984586550283113540) (lf 12938342332430) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 34021419701)) (node (node (lf 40184968) (lf 17343120734272) (lf 40184968) (lf 40184968)) (node (lf 16929599868054) (lf 8738528680768552) (lf 16929599868054) (lf 16929599868054)) (node (lf 15146928408724) (lf 9019450145661964) (lf 15146928408724) (lf 15146928408724)) (lf 6849877879488034876))) (node (node (node (lf 37032581) (lf 208171) (lf 37032581) (lf 37032581)) (node (lf 7663276581) (lf 25002275856) (lf 7663276581) (lf 7663276581)) (node (lf 17062190623) (lf 27427641396) (lf 17062190623) (lf 17062190623)) (node (lf 120515) (lf 6626366559638566) (lf 120515) (lf 120515))) (node (node (lf 20191755) (lf 210291) (lf 20191755) (lf 20191755)) (node (lf 14914706983) (lf 8738251655375896) (lf 14914706983) (lf 14914706983)) (node (lf 8036632797480068) (lf 27430787136) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 66444011) (lf 15968447265848) (lf 66444011) (lf 66444011))) (node (node (lf 39660179) (lf 13425306530856) (lf 39660179) (lf 39660179)) (node (lf 15718443571) (lf 8878989950086174) (lf 15718443571) (lf 15718443571)) (node (lf 14918915655) (lf 17620555333692) (lf 14918915655) (lf 14918915655)) (lf 66973427)) (node (node (lf 31245) (lf 17345813477460) (lf 31245) (lf 31245)) (node (lf 7664325145) (lf 34135407656) (lf 7664325145) (lf 7664325145)) (node (lf 108183) (lf 6626363338413070) (lf 108183) (lf 108183)) (lf 6886012574028586078))) (node (node (node (lf 52236935) (lf 215355) (lf 52236935) (lf 52236935)) (node (lf 31317117577) (lf 28491950096) (lf 31317117577) (lf 31317117577)) (node (lf 34275686047) (lf 8738530559816758) (lf 34275686047) (lf 34275686047)) (node (lf 64342725) (lf 8316453383075878) (lf 64342725) (lf 64342725))) (node (node (lf 4865508142411944966) (lf 219517) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32123997839) (lf 8950045084254232) (lf 32123997839) (lf 32123997839)) (node (lf 5911824443228325896) (lf 8880507415730248) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16455422287022) (lf 9023167439884348) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 28628560517) (lf 17068648362030) (lf 28628560517) (lf 28628560517)) (node (lf 15717386773) (lf 26885001246) (lf 15717386773) (lf 15717386773)) (node (lf 16383207117966) (lf 8174200038640648) (lf 16383207117966) (lf 16383207117966)) (lf 6777925769845846072)) (node (node (lf 33311) (lf 6414020422152208) (lf 33311) (lf 33311)) (node (lf 6697975103968410) (lf 7471892081439790) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 63051) (lf 11427312061460) (lf 63051) (lf 63051)) (lf 17557085609150))) (node (node (node (lf 27022135943) (lf 218445) (lf 27022135943) (lf 27022135943)) (node (lf 46487205) (lf 7258858749180952) (lf 46487205) (lf 46487205)) (node (lf 17070641) (lf 8881054755629110) (lf 17070641) (lf 17070641)) (node (lf 16267923017) (lf 12942899703856) (lf 16267923017) (lf 16267923017))) (node (node (lf 7259957204161670) (lf 37766672) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 50684591) (lf 8953893374980120) (lf 50684591) (lf 50684591)) (node (lf 15970888682632) (lf 8883531609600076) (lf 15970888682632) (lf 15970888682632)) (lf 16808995413)) (node (node (lf 48050839) (lf 47793718) (lf 48050839) (lf 48050839)) (node (lf 16792832788628) (lf 8883525435584542) (lf 16792832788628) (lf 16792832788628)) (node (lf 43603) (lf 9017388561344524) (lf 43603) (lf 43603)) (lf 66451179)) (node (node (lf 44386949) (lf 8947707548285968) (lf 44386949) (lf 44386949)) (node (lf 32799285) (lf 27694505006) (lf 32799285) (lf 32799285)) (node (lf 24422989) (lf 9020138414176276) (lf 24422989) (lf 24422989)) (lf 203659)))) (node (node (node (node (lf 75399) (lf 213279) (lf 75399) (lf 75399)) (node (lf 8104935117636742) (lf 24196966416) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740691487) (lf 8949636525487156) (lf 8740691487) (lf 8740691487)) (node (lf 131280) (lf 9019453366887460) (lf 131280) (lf 131280))) (node (node (lf 19682827) (lf 215387) (lf 19682827) (lf 19682827)) (node (lf 6589011495) (lf 8878439388961816) (lf 6589011495) (lf 6589011495)) (node (lf 11428729413) (lf 33334816826) (lf 11428729413) (lf 11428729413)) (node (lf 62248619) (lf 8386823738390578) (lf 62248619) (lf 62248619))) (node (node (lf 28089589385) (lf 14044987168798) (lf 28089589385) (lf 28089589385)) (node (lf 25146779283) (lf 6556683935967262) (lf 25146779283) (lf 25146779283)) (node (lf 28105348805) (lf 14525086070822) (lf 28105348805) (lf 28105348805)) (lf 8883537143507124)) (node (node (lf 30235) (lf 14595423774792) (lf 30235) (lf 30235)) (node (lf 7664855593) (lf 8738940997632040) (lf 7664855593) (lf 7664855593)) (node (lf 48729) (lf 6909074999375884) (lf 48729) (lf 48729)) (lf 34560404205))) (node (node (node (lf 39131781) (lf 203057) (lf 39131781) (lf 39131781)) (node (lf 14107824677) (lf 7050087903559696) (lf 14107824677) (lf 14107824677)) (node (lf 34276212411) (lf 8739904680926260) (lf 34276212411) (lf 34276212411)) (node (lf 8530729332999330) (lf 8174891259944998) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 53811851) (lf 213369) (lf 53811851) (lf 53811851)) (node (lf 25682075307) (lf 7049676660438040) (lf 25682075307) (lf 25682075307)) (node (lf 54366919) (lf 8880643780942912) (lf 54366919) (lf 54366919)) (node (lf 122479) (lf 16793889441848) (lf 122479) (lf 122479))) (node (node (lf 7400970914441363) (lf 17065021599784) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7126927893) (lf 7471889933956126) (lf 7126927893) (lf 7126927893)) (node (lf 6020685853485732878) (lf 6624300948789256) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 64868023)) (node (node (lf 16530967) (lf 66143868) (lf 16530967) (lf 16530967)) (node (lf 16257413657) (lf 6767792317556782) (lf 16257413657) (lf 16257413657)) (node (lf 33072712854) (lf 12938336301070) (lf 33072712854) (lf 33072712854)) (lf 6885977045520137278))) (node (node (node (lf 43855495) (lf 213313) (lf 43855495) (lf 43855495)) (node (lf 8174891678910600) (lf 34129116176) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 34275679903) (lf 25817546806) (lf 34275679903) (lf 34275679903)) (node (lf 29150759) (lf 8388196517322790) (lf 29150759) (lf 29150759))) (node (node (lf 21378702983) (lf 213375) (lf 21378702983) (lf 21378702983)) (node (lf 8385998717799566) (lf 8880500973279256) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 5912387943877871624) (lf 8881057171548232) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64875251) (lf 9023992342046782) (lf 64875251) (lf 64875251))) (node (node (lf 14588969297028) (lf 13218341486644) (lf 14588969297028) (lf 14588969297028)) (node (lf 25414690453) (lf 27421874206) (lf 25414690453) (lf 25414690453)) (node (lf 10892384841) (lf 8174887233413128) (lf 10892384841) (lf 10892384841)) (lf 34425138420)) (node (node (lf 33297) (lf 8736188997316624) (lf 33297) (lf 33297)) (node (lf 8809037429298330) (lf 8949635720180782) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 113363) (lf 8597101312237588) (lf 113363) (lf 113363)) (lf 17347441217))) (node (node (node (lf 22722974341) (lf 216399) (lf 22722974341) (lf 22722974341)) (node (lf 49632909) (lf 8947708622027800) (lf 49632909) (lf 49632909)) (node (lf 5769115597764849712) (lf 8883528656810038) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 31333388969) (lf 17615841947696) (lf 31333388969) (lf 31333388969))) (node (node (lf 74257) (lf 17064345530384) (lf 74257) (lf 74257)) (node (lf 25950510737) (lf 6415121812836382) (lf 25950510737) (lf 25950510737)) (node (lf 54368971) (lf 33340059726) (lf 54368971) (lf 54368971)) (lf 16807938613)) (node (node (lf 48053911) (lf 13426116558906) (lf 48053911) (lf 48053911)) (node (lf 5588619561984091158) (lf 6556272961281064) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108227) (lf 11426238319628) (lf 108227) (lf 108227)) (lf 66975419)) (node (node (lf 60123813) (lf 6555857423192080) (lf 60123813) (lf 60123813)) (node (lf 49641141) (lf 8881053681887278) (lf 49641141) (lf 49641141)) (node (lf 47693) (lf 8389843368857620) (lf 47693) (lf 47693)) (lf 222127)))) (node (node (node (node (lf 83595) (lf 220447) (lf 83595) (lf 83595)) (node (lf 5513169417) (lf 6556819495873552) (lf 5513169417) (lf 5513169417)) (node (lf 8471211551) (lf 7472305203609652) (lf 8471211551) (lf 8471211551)) (node (lf 124645) (lf 15964957601828) (lf 124645) (lf 124645))) (node (node (lf 53287563) (lf 220075) (lf 53287563) (lf 53287563)) (node (lf 14911036943) (lf 6767789364766744) (lf 14911036943) (lf 14911036943)) (node (lf 30791799493) (lf 8953897938382906) (lf 30791799493) (lf 30791799493)) (node (lf 65918635) (lf 9020692196526130) (lf 65918635) (lf 65918635))) (node (node (lf 28097979017) (lf 41453086) (lf 28097979017) (lf 28097979017)) (node (lf 8527424343074466) (lf 24200636446) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 31864494733) (lf 15971284734000) (lf 31864494733) (lf 31864494733)) (lf 126583)) (node (node (lf 49102491) (lf 17344731347020) (lf 49102491) (lf 49102491)) (node (lf 8739122713) (lf 27424495656) (lf 8739122713) (lf 8739122713)) (node (lf 42567) (lf 6274107298039822) (lf 42567) (lf 42567)) (lf 9024618900871388))) (node (node (node (lf 51718789) (lf 219445) (lf 51718789) (lf 51718789)) (node (lf 14105727497) (lf 8738937776406544) (lf 14105727497) (lf 14105727497)) (node (lf 25954180767) (lf 33333243956) (lf 25954180767) (lf 25954180767)) (node (lf 28625477) (lf 12941557526566) (lf 28625477) (lf 28625477))) (node (node (lf 14038137640068) (lf 219513) (lf 14038137640068) (lf 14038137640068)) (node (lf 25681548967) (lf 8879264022688792) (lf 25681548967) (lf 25681548967)) (node (lf 8106588688450694) (lf 8951424842508352) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 17074789935) (lf 6909218880781372) (lf 17074789935) (lf 17074789935))) (node (node (lf 22295061) (lf 13425308103726) (lf 22295061) (lf 22295061)) (node (lf 8202250773) (lf 8949633572697118) (lf 8202250773) (lf 8202250773)) (node (lf 32132931271) (lf 5851894024521736) (lf 32132931271) (lf 32132931271)) (lf 17345866345)) (node (node (lf 25677344399) (lf 17350636927096) (lf 25677344399) (lf 25677344399)) (node (lf 5660817894048293914) (lf 8949223403317294) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 31765065) (lf 7331287736023054) (lf 31765065) (lf 31765065)) (lf 34560929519))) (node (node (node (lf 9804452357) (lf 202053) (lf 9804452357) (lf 9804452357)) (node (lf 10492233332311050) (lf 5921852599843864) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8950050334530718) (lf 26891292726) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 61197991) (lf 8174891796815914) (lf 61197991) (lf 61197991))) (node (node (lf 27824824975) (lf 221567) (lf 27824824975) (lf 27824824975)) (node (lf 8737021481) (lf 8951007156935704) (lf 8737021481) (lf 8737021481)) (node (lf 31325523593) (lf 8954174695340104) (lf 31325523593) (lf 31325523593)) (lf 65922739)) (node (node (lf 77335) (lf 51210292) (lf 77335) (lf 77335)) (node (lf 32930883221) (lf 8880639217540126) (lf 32930883221) (lf 32930883221)) (node (lf 54894285) (lf 15961199505416) (lf 54894285) (lf 54894285)) (lf 128635)) (node (node (lf 22051) (lf 6132957760207888) (lf 22051) (lf 22051)) (node (lf 17070651) (lf 8879679292342318) (lf 17070651) (lf 17070651)) (node (lf 108235) (lf 9019451219403796) (lf 108235) (lf 108235)) (lf 67501817))) (node (node (node (lf 27017945737) (lf 214357) (lf 27017945737) (lf 27017945737)) (node (lf 49635981) (lf 6555858496933912) (lf 49635981) (lf 49635981)) (node (lf 34544646833) (lf 8738943413551162) (lf 34544646833) (lf 34544646833)) (node (lf 17073763371208) (lf 8175717235849264) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 6581132809) (lf 13424497027096) (lf 6581132809) (lf 6581132809)) (node (lf 25950507665) (lf 22590017566) (lf 25950507665) (lf 25950507665)) (node (lf 8247326714725514) (lf 33878505556) (lf 8247326714725514) (lf 8247326714725514)) (lf 33484564149)) (node (node (lf 7656975881) (lf 17479754382394) (lf 7656975881) (lf 7656975881)) (node (lf 25683650215) (lf 24203257896) (lf 25683650215) (lf 25683650215)) (node (lf 15725791765) (lf 9018625511934988) (lf 15725791765) (lf 15725791765)) (lf 129661)) (node (node (lf 7392742919) (lf 8948394743058448) (lf 7392742919) (lf 7392742919)) (node (lf 34007775925) (lf 8953896327770158) (lf 34007775925) (lf 34007775925)) (node (lf 129757) (lf 9023986704902164) (lf 129757) (lf 129757)) (lf 214291))))) (node (node (node (node (node (lf 4650039322884967428) (lf 220441) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31052354215) (lf 23391656976) (lf 31052354215) (lf 31052354215)) (node (lf 8740697655) (lf 8738255413472308) (lf 8740697655) (lf 8740697655)) (node (lf 65119) (lf 12116654317604) (lf 65119) (lf 65119))) (node (node (lf 7048438653193348) (lf 213335) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 12942928595084) (lf 22588444696) (lf 12942928595084) (lf 12942928595084)) (node (lf 34410429616) (lf 8880230658773050) (lf 34410429616) (lf 34410429616)) (node (lf 28628523) (lf 8387373225773104) (lf 28628523) (lf 28628523))) (node (node (lf 12853773) (lf 14594741413912) (lf 12853773) (lf 12853773)) (node (lf 15449483827) (lf 6556271619103774) (lf 15449483827) (lf 15449483827)) (node (lf 14649955853) (lf 34157427836) (lf 14649955853) (lf 14649955853)) (lf 33484557013)) (node (node (lf 20574709896) (lf 51216448) (lf 20574709896) (lf 20574709896)) (node (lf 13081309170838) (lf 8878991292263464) (lf 13081309170838) (lf 13081309170838)) (node (lf 6128983214008076308) (lf 6626912825795596) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 6849983639570143292))) (node (node (node (lf 68101) (lf 197931) (lf 68101) (lf 68101)) (node (lf 7661178377) (lf 8878988071037968) (lf 7661178377) (lf 7661178377)) (node (lf 8470158879) (lf 26890768436) (lf 8470158879) (lf 8470158879)) (node (lf 118467) (lf 9020140561659940) (lf 118467) (lf 118467))) (node (node (lf 53302923) (lf 199021) (lf 53302923) (lf 53302923)) (node (lf 14914706987) (lf 6556820569615384) (lf 14914706987) (lf 14914706987)) (node (lf 7473132551373956) (lf 8880231464079424) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16805841485) (lf 16792815695928) (lf 16805841485) (lf 16805841485))) (node (node (lf 14317311563912) (lf 17475986556446) (lf 14317311563912) (lf 14317311563912)) (node (lf 8202250803) (lf 6767927609027614) (lf 8202250803) (lf 8202250803)) (node (lf 8318658068976780) (lf 14525360274492) (lf 8318658068976780) (lf 8318658068976780)) (lf 66974455)) (node (node (lf 7088653) (lf 55617603) (lf 7088653) (lf 7088653)) (node (lf 8739121705) (lf 8881052876580904) (lf 8739121705) (lf 8739121705)) (node (lf 6165082517612825622) (lf 8314938333350926) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 9024618093459644))) (node (node (node (lf 37556871) (lf 220471) (lf 37556871) (lf 37556871)) (node (lf 23800925833) (lf 27686640656) (lf 23800925833) (lf 23800925833)) (node (lf 34275686071) (lf 8954172010985524) (lf 34275686071) (lf 34275686071)) (node (lf 64346853) (lf 6697972254930982) (lf 64346853) (lf 64346853))) (node (node (lf 10611334667) (lf 212349) (lf 10611334667) (lf 10611334667)) (node (lf 32123999887) (lf 25809682456) (lf 32123999887) (lf 32123999887)) (node (lf 14112034313) (lf 8953898743689280) (lf 14112034313) (lf 14112034313)) (node (lf 34288279215) (lf 8176268602279996) (lf 34288279215) (lf 34288279215))) (node (node (lf 28628560531) (lf 14594747181102) (lf 28628560531) (lf 28628560531)) (node (lf 8201194005) (lf 8738939655454750) (lf 8201194005) (lf 8201194005)) (node (lf 32132402831) (lf 6203875186985992) (lf 32132402831) (lf 32132402831)) (lf 6777925770117427256)) (node (node (lf 13078081645710) (lf 5921439209238544) (lf 13078081645710) (lf 13078081645710)) (node (lf 25684698795) (lf 8878992097569838) (lf 25684698795) (lf 25684698795)) (node (lf 47643) (lf 6625951826855956) (lf 47643) (lf 47643)) (lf 17626477227198))) (node (node (node (lf 22720877191) (lf 211277) (lf 22720877191) (lf 22720877191)) (node (lf 61699755) (lf 6766277536267288) (lf 61699755) (lf 61699755)) (node (lf 17071665) (lf 27696602166) (lf 17071665) (lf 17071665)) (node (lf 60657319) (lf 8386822664648746) (lf 60657319) (lf 60657319))) (node (node (lf 27824823943) (lf 13216054804496) (lf 27824823943) (lf 27824823943)) (node (lf 20899323730960) (lf 33862776856) (lf 20899323730960) (lf 20899323730960)) (node (lf 15970888682692) (lf 33339535436) (lf 15970888682692) (lf 15970888682692)) (lf 16271074869)) (node (node (lf 40185491) (lf 13218609922102) (lf 40185491) (lf 40185491)) (node (lf 12943601780884) (lf 33327476766) (lf 12943601780884) (lf 12943601780884)) (node (lf 54893201) (lf 5850382732893196) (lf 54893201) (lf 54893201)) (lf 33355323)) (node (node (lf 91811) (lf 21244165136) (lf 91811) (lf 91811)) (node (lf 17070645) (lf 8950597792862254) (lf 17070645) (lf 17070645)) (node (lf 128667) (lf 6697969839011860) (lf 128667) (lf 128667)) (lf 67498689)))) (node (node (node (node (lf 83589) (lf 217373) (lf 83589) (lf 83589)) (node (lf 6415535501558918) (lf 6556682056919056) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740695599) (lf 25011713076) (lf 8740695599) (lf 8740695599)) (node (lf 112848) (lf 6626916047021092) (lf 112848) (lf 112848))) (node (node (lf 3938827) (lf 221527) (lf 3938827) (lf 3938827)) (node (lf 16243074091148) (lf 6345164579691544) (lf 16243074091148) (lf 16243074091148)) (node (lf 102083) (lf 28502960186) (lf 102083) (lf 102083)) (node (lf 62773995) (lf 16791473516594) (lf 62773995) (lf 62773995))) (node (node (lf 19499129481) (lf 13216058474526) (lf 19499129481) (lf 19499129481)) (node (lf 25146780339) (lf 8878440194268190) (lf 25146780339) (lf 25146780339)) (node (lf 5984022775292528652) (lf 19886010388) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 32943483573)) (node (node (lf 40183944) (lf 17343530989632) (lf 40183944) (lf 40183944)) (node (lf 16930540702870) (lf 8879266170172456) (lf 16930540702870) (lf 16930540702870)) (node (lf 16797136168084) (lf 12938067865612) (lf 16797136168084) (lf 16797136168084)) (lf 6849983638762731580))) (node (node (node (lf 39129733) (lf 216367) (lf 39129733) (lf 39129733)) (node (lf 6587435529) (lf 8738525459543056) (lf 6587435529) (lf 6587435529)) (node (lf 25954186935) (lf 8739767241971764) (lf 25954186935) (lf 25954186935)) (node (lf 120483) (lf 12116922753062) (lf 120483) (lf 120483))) (node (node (lf 20193805) (lf 199029) (lf 20193805) (lf 20193805)) (node (lf 14910508559) (lf 8878989144779800) (lf 14910508559) (lf 14910508559)) (node (lf 101959) (lf 8739768852584512) (lf 101959) (lf 101959)) (node (lf 66444005) (lf 16380765699128) (lf 66444005) (lf 66444005))) (node (node (lf 40708755) (lf 14591120418856) (lf 40708755) (lf 40708755)) (node (lf 8201201189) (lf 8949358694788126) (lf 8201201189) (lf 8201201189)) (node (lf 14918915599) (lf 17624968783955) (lf 14918915599) (lf 14918915599)) (lf 64874167)) (node (node (lf 9998691924977676) (lf 17483252431956) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 16255314473) (lf 8954170400372776) (lf 16255314473) (lf 16255314473)) (node (lf 126663) (lf 6626775655276558) (lf 126663) (lf 126663)) (lf 6886012574028577854))) (node (node (node (lf 39657095) (lf 219451) (lf 39657095) (lf 39657095)) (node (lf 31319216777) (lf 8740312165951504) (lf 31319216777) (lf 31319216777)) (node (lf 25683648159) (lf 8879268049220662) (lf 25683648159) (lf 25683648159)) (node (lf 64342693) (lf 8386822127777830) (lf 64342693) (lf 64342693))) (node (node (lf 21378702987) (lf 221565) (lf 21378702987) (lf 21378702987)) (node (lf 32128196239) (lf 26883428376) (lf 32128196239) (lf 32128196239)) (node (lf 5912387393181747208) (lf 27701320776) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 17486886575278) (lf 8387375104821310) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 28635902613) (lf 17340704815150) (lf 28635902613) (lf 28635902613)) (node (lf 5552520258781471780) (lf 8739489411272734) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 16383207115918) (lf 12112896221192) (lf 16383207115918) (lf 16383207115918)) (lf 33485089513)) (node (node (lf 17055249) (lf 6554757911556112) (lf 17055249) (lf 17055249)) (node (lf 8809175004832938) (lf 25010140206) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 38427) (lf 9018626585676820) (lf 38427) (lf 38427)) (lf 131713))) (node (node (node (lf 20573393541) (lf 210255) (lf 20573393541) (lf 20573393541)) (node (lf 46487181) (lf 21246262296) (lf 46487181) (lf 46487181)) (node (lf 33849917) (lf 33333768246) (lf 33849917) (lf 33849917)) (node (lf 16267922985) (lf 13080339181616) (lf 16267922985) (lf 16267922985))) (node (node (lf 7259959083474570) (lf 42803216) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 46489233) (lf 8954168252889112) (lf 46489233) (lf 46489233)) (node (lf 15970888681608) (lf 8954175232211020) (lf 15970888681608) (lf 15970888681608)) (lf 16808995381)) (node (node (lf 41758355) (lf 51211318) (lf 41758355) (lf 41758355)) (node (lf 93751) (lf 8953894180286494) (lf 93751) (lf 93751)) (node (lf 58963) (lf 6274107029604364) (lf 58963) (lf 58963)) (lf 66451131)) (node (node (lf 60117669) (lf 6133644954980368) (lf 60117669) (lf 60117669)) (node (lf 25953662645) (lf 8880641365023790) (lf 25953662645) (lf 25953662645)) (node (lf 32815701) (lf 9020275853130772) (lf 32815701) (lf 32815701)) (lf 205711)))) (node (node (node (node (lf 83591) (lf 215327) (lf 83591) (lf 83591)) (node (lf 8104935922943110) (lf 8738113142679568) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062723119) (lf 7050092735397940) (lf 17062723119) (lf 17062723119)) (node (lf 6381115388755739682) (lf 12941289091108) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 37558923) (lf 218459) (lf 37558923) (lf 37558923)) (node (lf 6589011471) (lf 8948808133663768) (lf 6589011471) (lf 6589011471)) (node (lf 11428727301) (lf 33871689786) (lf 11428727301) (lf 11428727301)) (node (lf 65920747) (lf 8597929972496434) (lf 65920747) (lf 65920747))) (node (node (lf 28097979023) (lf 14594742986782) (lf 28097979023) (lf 28097979023)) (node (lf 32664022707) (lf 6767790170073118) (lf 32664022707) (lf 32664022707)) (node (lf 31863445133) (lf 15965226051110) (lf 31863445133) (lf 31863445133)) (lf 8742593090398388)) (node (node (lf 15482395) (lf 52528712) (lf 15482395) (lf 15482395)) (node (lf 7664855577) (lf 8879678487035944) (lf 7664855577) (lf 7664855577)) (node (lf 45639) (lf 8175712404011020) (lf 45639) (lf 45639)) (lf 34560404157))) (node (node (node (lf 43326085) (lf 205107) (lf 43326085) (lf 43326085)) (node (lf 14103628297) (lf 7190825392963600) (lf 14103628297) (lf 14103628297)) (node (lf 25954184879) (lf 8880642170330164) (lf 25954184879) (lf 25954184879)) (node (lf 30724709) (lf 8385997494050854) (lf 30724709) (lf 30724709))) (node (node (lf 38083205) (lf 214393) (lf 38083205) (lf 38083205)) (node (lf 23802500751) (lf 7471889128649752) (lf 23802500751) (lf 23802500751)) (node (lf 60658375) (lf 28504533056) (lf 60658375) (lf 60658375)) (node (lf 17074804303) (lf 17618526308408) (lf 17074804303) (lf 17074804303))) (node (node (lf 76309) (lf 17477338463272) (lf 76309) (lf 76309)) (node (lf 15717393957) (lf 25005945886) (lf 15717393957) (lf 15717393957)) (node (lf 6020685853485730830) (lf 5850382196022280) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 8953906156129462)) (node (node (lf 16530959) (lf 66160252) (lf 16530959) (lf 16530959)) (node (lf 16255308313) (lf 24204830766) (lf 16255308313) (lf 16255308313)) (node (lf 23374409) (lf 16374323245070) (lf 23374409) (lf 23374409)) (lf 34560931575))) (node (node (node (lf 52252295) (lf 215361) (lf 52252295) (lf 52252295)) (node (lf 15966585310344) (lf 8883523556536336) (lf 15966585310344) (lf 15966585310344)) (node (lf 6768549873409182) (lf 8738942876680246) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 62771943) (lf 8390120662685734) (lf 62771943) (lf 62771943))) (node (node (lf 23526186631) (lf 215423) (lf 23526186631) (lf 23526186631)) (node (lf 8386960926004366) (lf 8950869717981208) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 27030030985) (lf 33338486856) (lf 27030030985) (lf 27030030985)) (node (lf 65923827) (lf 8600956045414468) (lf 65923827) (lf 65923827))) (node (node (lf 14592728181394) (lf 13426114986036) (lf 14592728181394) (lf 14592728181394)) (node (lf 32932981427) (lf 8739764289181726) (lf 32932981427) (lf 32932981427)) (node (lf 10892384785) (lf 12250335175688) (lf 10892384785) (lf 10892384785)) (lf 33484826856)) (node (node (lf 17052177) (lf 8876926486720528) (lf 17052177) (lf 17052177)) (node (lf 8809174868251802) (lf 7190829419495470) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 113355) (lf 12251945788436) (lf 113355) (lf 113355)) (lf 17346916929))) (node (node (node (lf 27017941637) (lf 221519) (lf 27017941637) (lf 27017941637)) (node (lf 49636005) (lf 6133646028722200) (lf 49636005) (lf 49636005)) (node (lf 25954187953) (lf 8954172279420982) (lf 25954187953) (lf 25954187953)) (node (lf 33481411241) (lf 6697973597108272) (lf 33481411241) (lf 33481411241))) (node (node (lf 2285640201) (lf 17068640497680) (lf 2285640201) (lf 2285640201)) (node (lf 50684585) (lf 6555859302240286) (lf 50684585) (lf 50684585)) (node (lf 61709003) (lf 33876932686) (lf 61709003) (lf 61709003)) (lf 16807930421)) (node (node (lf 48049799) (lf 48842298) (lf 48049799) (lf 48049799)) (node (lf 5588619149531696150) (lf 23397948456) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 124627) (lf 6626088192068620) (lf 124627) (lf 124627)) (lf 65922747)) (node (node (lf 8034428933981316) (lf 22586347536) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 34006726325) (lf 33331671086) (lf 34006726325) (lf 34006726325)) (node (lf 64093) (lf 9023436949084180) (lf 64093) (lf 64093)) (lf 200975)))) (node (node (node (node (lf 99979) (lf 199973) (lf 99979) (lf 99979)) (node (lf 14103629349) (lf 6767925729979408) (lf 14103629349) (lf 14103629349)) (node (lf 17062196791) (lf 25817022516) (lf 17062196791) (lf 17062196791)) (node (lf 117443) (lf 16789594468388) (lf 117443) (lf 117443))) (node (node (lf 40705675) (lf 202083) (lf 40705675) (lf 40705675)) (node (lf 8468059687) (lf 24199063576) (lf 8468059687) (lf 8468059687)) (node (lf 28641168005) (lf 8954172816291898) (lf 28641168005) (lf 28641168005)) (node (lf 61707947) (lf 13081949796408) (lf 61707947) (lf 61707947))) (node (node (lf 12114126772360) (lf 51199006) (lf 12114126772360) (lf 12114126772360)) (node (lf 8527149196461202) (lf 8738115021727774) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 31863442061) (lf 12943174170674) (lf 31863442061) (lf 31863442061)) (lf 33354359)) (node (node (lf 49100435) (lf 54101582) (lf 49100435) (lf 49100435)) (node (lf 16257413687) (lf 8880503120762920) (lf 16257413687) (lf 16257413687)) (node (lf 61011) (lf 9018488341415950) (lf 61011) (lf 61011)) (lf 9024618900871356))) (node (node (node (lf 51726981) (lf 210231) (lf 51726981) (lf 51726981)) (node (lf 14107824649) (lf 8879675265810448) (lf 14107824649) (lf 14107824649)) (node (lf 34276212399) (lf 33870116916) (lf 34276212399) (lf 34276212399)) (node (lf 62247653) (lf 13078997004326) (lf 62247653) (lf 62247653))) (node (node (lf 73231) (lf 221561) (lf 73231) (lf 73231)) (node (lf 23533014671) (lf 8949632767390744) (lf 23533014671) (lf 23533014671)) (node (lf 102985) (lf 33336389696) (lf 102985) (lf 102985)) (node (lf 34288293583) (lf 8386962519522364) (lf 34288293583) (lf 34288293583))) (node (node (lf 11422413333) (lf 13770113454126) (lf 11422413333) (lf 11422413333)) (node (lf 15719494197) (lf 7050089782607902) (lf 15719494197) (lf 15719494197)) (node (lf 28105870991) (lf 6203737748031496) (lf 28105870991) (lf 28105870991)) (lf 16271069753)) (node (node (lf 21381065870) (lf 17350645315704) (lf 21381065870) (lf 21381065870)) (node (lf 5660817894048289818) (lf 6556823522405422) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23368217) (lf 8386818906552334) (lf 23368217) (lf 23368217)) (lf 34560929471))) (node (node (node (lf 9804456457) (lf 211273) (lf 9804456457) (lf 9804456457)) (node (lf 49110699) (lf 6132958833949720) (lf 49110699) (lf 49110699)) (node (lf 8949980942916766) (lf 8739492632498230) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 64872167) (lf 8597104265027626) (lf 64872167) (lf 64872167))) (node (node (lf 27829019279) (lf 11221713563664) (lf 27829019279) (lf 27829019279)) (node (lf 6589010449) (lf 28494047256) (lf 6589010449) (lf 6589010449)) (node (lf 31327621829) (lf 27702369356) (lf 31327621829) (lf 31327621829)) (lf 8813030826419378)) (node (node (lf 14430743) (lf 17066632212532) (lf 14430743) (lf 14430743)) (node (lf 25414683285) (lf 8951007962242078) (lf 25414683285) (lf 25414683285)) (node (lf 54894281) (lf 7331286930716680) (lf 54894281) (lf 54894281)) (lf 33356411)) (node (node (lf 26147) (lf 6344063994313744) (lf 26147) (lf 26147)) (node (lf 16794286651) (lf 8950048037044270) (lf 16794286651) (lf 16794286651)) (node (lf 128723) (lf 12939141607444) (lf 128723) (lf 128723)) (lf 34560930497))) (node (node (node (lf 27022140041) (lf 217429) (lf 27022140041) (lf 27022140041)) (node (lf 62225073) (lf 6766964731039768) (lf 62225073) (lf 62225073)) (node (lf 25953925296) (lf 8879680902955066) (lf 25953925296) (lf 25953925296)) (node (lf 17073763371176) (lf 8386823469955120) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 10876100105) (lf 13424765463576) (lf 10876100105) (lf 10876100105)) (node (lf 13217941770384) (lf 8878027877404702) (lf 13217941770384) (lf 13217941770384)) (node (lf 105037) (lf 34146942036) (lf 105037) (lf 105037)) (lf 34021435093)) (node (node (lf 6564361) (lf 17480968371258) (lf 6564361) (lf 6564361)) (node (lf 25683650199) (lf 6556822717099048) (lf 25683650199) (lf 25683650199)) (node (lf 6128983214411523140) (lf 8174887770284044) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17346917997)) (node (node (lf 5299825134215644166) (lf 6345163505949712) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 66421437) (lf 8954171205679150) (lf 66421437) (lf 66421437)) (node (lf 58043085) (lf 6203878945082404) (lf 58043085) (lf 58043085)) (lf 211225))))) (node (node (node (node (node (lf 69253) (lf 211229) (lf 69253) (lf 69253)) (node (lf 24607805063) (lf 8878438315219984) (lf 24607805063) (lf 24607805063)) (node (lf 8740697647) (lf 8878992902876212) (lf 8740697647) (lf 8740697647)) (node (lf 48671) (lf 6697147352768548) (lf 48671) (lf 48671))) (node (node (lf 7048439726935172) (lf 214359) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16243075667108) (lf 8737289582694424) (lf 16243075667108) (lf 16243075667108)) (node (lf 34410428592) (lf 27429214266) (lf 34410428592) (lf 34410428592)) (node (lf 29152811) (lf 12943168139314) (lf 29152811) (lf 29152811))) (node (node (lf 12853769) (lf 42807320) (lf 12853769) (lf 12853769)) (node (lf 7933290003) (lf 6767377853209630) (lf 7933290003) (lf 7933290003)) (node (lf 14651005453) (lf 8954181137791096) (lf 14651005453) (lf 14651005453)) (lf 33484556981)) (node (node (lf 40184980) (lf 17068242825280) (lf 40184980) (lf 40184980)) (node (lf 16930540709030) (lf 8949360036965416) (lf 16930540709030) (lf 16930540709030)) (node (lf 32939281045) (lf 6908387804603404) (lf 32939281045) (lf 32939281045)) (lf 6849983639570135100))) (node (node (node (lf 9705989) (lf 199979) (lf 9705989) (lf 9705989)) (node (lf 14107824679) (lf 8949356815739920) (lf 14107824679) (lf 14107824679)) (node (lf 17062194735) (lf 8739492364062772) (lf 17062194735) (lf 17062194735)) (node (lf 118435) (lf 8386959298296868) (lf 118435) (lf 118435))) (node (node (lf 7118946179815563) (lf 203117) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14910510607) (lf 6767926803721240) (lf 14910510607) (lf 14910510607)) (node (lf 8036082504795268) (lf 8950600208781376) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 25028547102796) (lf 17617452562488) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 13380115) (lf 12392097146920) (lf 13380115) (lf 13380115)) (node (lf 7664330277) (lf 24469072926) (lf 7664330277) (lf 7664330277)) (node (lf 8318657665534092) (lf 16792815707708) (lf 8318657665534092) (lf 8318657665534092)) (lf 65400551)) (node (node (lf 10765) (lf 55674452) (lf 10765) (lf 10765)) (node (lf 8739121689) (lf 33330098216) (lf 8739121689) (lf 8739121689)) (node (lf 108231) (lf 8385307078052878) (lf 108231) (lf 108231)) (lf 130687))) (node (node (node (lf 39654023) (lf 210235) (lf 39654023) (lf 39654023)) (node (lf 31317118601) (lf 8880637338491920) (lf 31317118601) (lf 31317118601)) (node (lf 25684696735) (lf 7190418176373814) (lf 25684696735) (lf 25684696735)) (node (lf 62245573) (lf 6909078489036838) (lf 62245573) (lf 62245573))) (node (node (lf 10611334663) (lf 213919) (lf 10611334663) (lf 10611334663)) (node (lf 25681546895) (lf 8738938850148376) (lf 25681546895) (lf 25681546895)) (node (lf 14112033289) (lf 8954173621598272) (lf 14112033289) (lf 14112033289)) (node (lf 17486886587598) (lf 8598481070491708) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 28635900563) (lf 45696558) (lf 28635900563) (lf 28635900563)) (node (lf 15719492133) (lf 8879677144858654) (lf 15719492133) (lf 15719492133)) (node (lf 16383207118022) (lf 11425701448712) (lf 16383207118022) (lf 16383207118022)) (lf 6777679273082794040)) (node (node (lf 15897) (lf 6132545443344400) (lf 15897) (lf 15897)) (node (lf 25684694683) (lf 8949360842271790) (lf 25684694683) (lf 25684694683)) (node (lf 42571) (lf 8596276678510612) (lf 42571) (lf 42571)) (lf 17626477223102))) (node (node (node (lf 22722974343) (lf 212301) (lf 22722974343) (lf 22722974343)) (node (lf 25144678027) (lf 7047752515075096) (lf 25144678027) (lf 25144678027)) (node (lf 17070649) (lf 8880642438765622) (lf 17070649) (lf 17070649)) (node (lf 8671741968485542) (lf 8597928898754602) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27829026447) (lf 13426105548816) (lf 27829026447) (lf 27829026447)) (node (lf 20899323727888) (lf 34131213336) (lf 20899323727888) (lf 20899323727888)) (node (lf 14320680929416) (lf 33876408396) (lf 14320680929416) (lf 14320680929416)) (lf 16807945781)) (node (node (lf 41759383) (lf 13426115510326) (lf 41759383) (lf 41759383)) (node (lf 16792832795812) (lf 33864349726) (lf 16792832795812) (lf 16792832795812)) (node (lf 54891153) (lf 6202226456402956) (lf 54891153) (lf 54891153)) (lf 66976507)) (node (node (lf 10280713976038404) (lf 8736601314180112) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 16794286645) (lf 27426068526) (lf 16794286645) (lf 16794286645)) (node (lf 17209452237978) (lf 8316450967156756) (lf 17209452237978) (lf 17209452237978)) (lf 17695063011520)))) (node (node (node (node (lf 99973) (lf 218397) (lf 99973) (lf 99973)) (node (lf 8104935923207842) (lf 6767788291024912) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740695583) (lf 8738530291381300) (lf 8740695583) (lf 8740695583)) (node (lf 131292) (lf 6908391025828900) (lf 131292) (lf 131292))) (node (node (lf 11278859) (lf 210267) (lf 11278859) (lf 11278859)) (node (lf 16243075664012) (lf 6415533324393496) (lf 16243075664012) (lf 16243075664012)) (node (lf 104131) (lf 8881055292500026) (lf 104131) (lf 104131)) (node (lf 65919723) (lf 17616110383154) (lf 65919723) (lf 65919723))) (node (node (lf 28089589389) (lf 13426109218846) (lf 28089589389) (lf 28089589389)) (node (lf 24609384083) (lf 8948808938970142) (lf 24609384083) (lf 24609384083)) (node (lf 5984586550283113484) (lf 12941295122468) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 8883537143515348)) (node (node (lf 79387) (lf 17480559688768) (lf 79387) (lf 79387)) (node (lf 8668436843023510) (lf 8949634914874408) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 16796195850388) (lf 13487825776652) (lf 16796195850388) (lf 16796195850388)) (lf 34560407285))) (node (node (node (lf 43324037) (lf 198961) (lf 43324037) (lf 43324037)) (node (lf 14105727525) (lf 8879262948946960) (lf 14105727525) (lf 14105727525)) (node (lf 25954186927) (lf 8880504731375668) (lf 25954186927) (lf 25954186927)) (node (lf 124611) (lf 6626778876502054) (lf 124611) (lf 124611))) (node (node (lf 20191749) (lf 203659) (lf 20191749) (lf 20191749)) (node (lf 5444222897855679502) (lf 8949357889481752) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 20746823) (lf 8880506341988416) (lf 20746823) (lf 20746823)) (node (lf 66443981) (lf 17617720998968) (lf 66443981) (lf 66443981))) (node (node (lf 47000211) (lf 44123688) (lf 47000211) (lf 47000211)) (node (lf 8201201173) (lf 6768202486936606) (lf 8201201173) (lf 8201201173)) (node (lf 6020685853485732934) (lf 5005819820644360) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 66973415)) (node (node (lf 81439) (lf 65095288) (lf 81439) (lf 81439)) (node (lf 16255314457) (lf 6415948594047022) (lf 16255314457) (lf 16255314457)) (node (lf 102039) (lf 6626913094231054) (lf 102039) (lf 102039)) (lf 6886012574026480702))) (node (node (node (lf 43851399) (lf 220475) (lf 43851399) (lf 43851399)) (node (lf 12117354301576) (lf 33323806736) (lf 12117354301576) (lf 12117354301576)) (node (lf 34275684015) (lf 8949636793922614) (lf 34275684015) (lf 34275684015)) (node (lf 60132005) (lf 8597928361883686) (lf 60132005) (lf 60132005))) (node (node (lf 23526186635) (lf 210303) (lf 23526186635) (lf 23526186635)) (node (lf 6697148857535630) (lf 8950594840072216) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 5912387942937561096) (lf 8880644854684744) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 17486885526702) (lf 8598481338927166) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 28635900549) (lf 17478143769646) (lf 28635900549) (lf 28635900549)) (node (lf 5552520258781471764) (lf 8880226900676638) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 16383071587470) (lf 6626774849970184) (lf 16383071587470) (lf 16383071587470)) (lf 34559355625)) (node (node (lf 12817) (lf 6765864145661968) (lf 12817) (lf 12817)) (node (lf 8809175004832922) (lf 8738529486074926) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 63003) (lf 6626776460582932) (lf 63003) (lf 63003)) (lf 17347443321))) (node (node (node (lf 22720877189) (lf 213327) (lf 22720877189) (lf 22720877189)) (node (lf 62218923) (lf 8736602387921944) (lf 62218923) (lf 62218923)) (node (lf 17068593) (lf 33870641206) (lf 17068593) (lf 17068593)) (node (lf 16267907625) (lf 15966568214576) (lf 16267907625) (lf 16267907625))) (node (node (lf 7259959083474566) (lf 37783056) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25950510761) (lf 6133646834028574) (lf 25950510761) (lf 25950510761)) (node (lf 104011) (lf 28508203086) (lf 104011) (lf 104011)) (lf 16271067733)) (node (node (lf 48049811) (lf 17479217511478) (lf 48049811) (lf 48049811)) (node (lf 7664854567) (lf 8954169058195486) (lf 7664854567) (lf 7664854567)) (node (lf 42515) (lf 11288799365132) (lf 42515) (lf 42515)) (lf 66975475)) (node (node (lf 24337795717) (lf 6344751189086224) (lf 24337795717) (lf 24337795717)) (node (lf 50690747) (lf 8951010109725742) (lf 50690747) (lf 50690747)) (node (lf 47701) (lf 8598475701782548) (lf 47701) (lf 47701)) (lf 206083)))) (node (node (node (node (lf 99975) (lf 217375) (lf 99975) (lf 99975)) (node (lf 6587436581) (lf 8878850632083472) (lf 6587436581) (lf 6587436581)) (node (lf 17062723103) (lf 7190830224801844) (lf 17062723103) (lf 17062723103)) (node (lf 118501) (lf 13078728568868) (lf 118501) (lf 118501))) (node (node (lf 40704651) (lf 221531) (lf 40704651) (lf 40704651)) (node (lf 14911036971) (lf 6415945641256984) (lf 14911036971) (lf 14911036971)) (node (lf 5840188786643076100) (lf 34140126266) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62772939) (lf 8386961177345074) (lf 62772939) (lf 62772939))) (node (node (lf 28089588361) (lf 41436702) (lf 28089588361) (lf 28089588361)) (node (lf 32662972051) (lf 7190002638284830) (lf 32662972051) (lf 32662972051)) (node (lf 31864494789) (lf 12255710962736) (lf 31864494789) (lf 31864494789)) (lf 8883330578753716)) (node (node (lf 41760403) (lf 17344194476104) (lf 41760403) (lf 41760403)) (node (lf 16255315509) (lf 26887622696) (lf 16255315509) (lf 16255315509)) (node (lf 61017) (lf 8598474628040716) (lf 61017) (lf 61017)) (lf 34560400061))) (node (node (node (lf 51714693) (lf 212277) (lf 51714693) (lf 51714693)) (node (lf 7663276553) (lf 7261194137665552) (lf 7663276553) (lf 7663276553)) (node (lf 25954184863) (lf 28501387316) (lf 25954184863) (lf 25954184863)) (node (lf 27576869) (lf 12254361707558) (lf 27576869) (lf 27576869))) (node (node (lf 53813901) (lf 215971) (lf 53813901) (lf 53813901)) (node (lf 23802498703) (lf 25004373016) (lf 23802498703) (lf 23802498703)) (node (lf 60661447) (lf 8740318608402496) (lf 60661447) (lf 60661447)) (node (lf 17074804271) (lf 16799526607928) (lf 17074804271) (lf 17074804271))) (node (node (lf 22293011) (lf 13424502794286) (lf 22293011) (lf 22293011)) (node (lf 15717393941) (lf 8738527338591262) (lf 15717393941) (lf 15717393941)) (node (lf 6020685853350202382) (lf 6202225919532040) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 127609)) (node (node (lf 5155429569463331854) (lf 66668158) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 95803) (lf 8738117169211438) (lf 95803) (lf 95803)) (node (lf 31765077) (lf 17611278544910) (lf 31765077) (lf 31765077)) (lf 34560931567))) (node (node (node (lf 6977933276680327) (lf 220481) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15966585309320) (lf 8953892301238288) (lf 15966585309320) (lf 15966585309320)) (node (lf 8950050334534830) (lf 8879680366084150) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 64869095) (lf 12117459623978) (lf 64869095) (lf 64869095))) (node (node (lf 27821153927) (lf 217471) (lf 27821153927) (lf 27821153927)) (node (lf 8386960926002318) (lf 27688737816) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31327621831) (lf 33875359816) (lf 31327621831) (lf 31327621831)) (node (lf 64349875) (lf 9023993147353156) (lf 64349875) (lf 64349875))) (node (node (lf 14592727393412) (lf 14594748753972) (lf 14592727393412) (lf 14592727393412)) (node (lf 24340417173) (lf 8880501778585630) (lf 24340417173) (lf 24340417173)) (node (lf 10892382737) (lf 6626912288924680) (lf 10892382737) (lf 10892382737)) (lf 34425138408)) (node (node (lf 18979) (lf 8947295231422480) (lf 18979) (lf 18979)) (node (lf 96829) (lf 25815449646) (lf 96829) (lf 96829)) (node (lf 128733) (lf 6626913899537428) (lf 128733) (lf 128733)) (lf 34560932601))) (node (node (node (lf 27022135941) (lf 211285) (lf 27022135941) (lf 27022135941)) (node (lf 46484109) (lf 6344752262828056) (lf 46484109) (lf 46484109)) (node (lf 34544647869) (lf 7190831030108218) (lf 34544647869) (lf 34544647869)) (node (lf 31332864681) (lf 6909079831214128) (lf 31332864681) (lf 31332864681))) (node (node (lf 4464141) (lf 17339223439376) (lf 4464141) (lf 4464141)) (node (lf 46486161) (lf 6766965536346142) (lf 46486161) (lf 46486161)) (node (lf 53843595) (lf 34145369166) (lf 53843595) (lf 53843595)) (lf 6705586425683814452)) (node (node (lf 6414433838244998) (lf 51213370) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5588619561984085014) (lf 8878441536445480) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108179) (lf 6907563170876428) (lf 108179) (lf 108179)) (lf 65918651)) (node (node (lf 85543) (lf 8737288508952592) (lf 85543) (lf 85543)) (node (lf 66419387) (lf 33868544046) (lf 66419387) (lf 66419387)) (node (lf 113365) (lf 8601361919826964) (lf 113365) (lf 113365)) (lf 213265)))) (node (node (node (node (lf 83603) (lf 197927) (lf 83603) (lf 83603)) (node (lf 7663276583) (lf 7260506942893072) (lf 7663276583) (lf 7663276583)) (node (lf 8471207455) (lf 8738942608244788) (lf 8471207455) (lf 8471207455)) (node (lf 117411) (lf 17614231334948) (lf 117411) (lf 117411))) (node (node (lf 44899979) (lf 204131) (lf 44899979) (lf 44899979)) (node (lf 6319525391) (lf 8738114216421400) (lf 6319525391) (lf 6319525391)) (node (lf 30791801541) (lf 7191381591232576) (lf 30791801541) (lf 30791801541)) (node (lf 8812479994762410) (lf 13494268229688) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14313150027912) (lf 17339227109406) (lf 14313150027912) (lf 14313150027912)) (node (lf 8527424074368146) (lf 8878852511131678) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 31867640461) (lf 12943177316402) (lf 31867640461) (lf 31867640461)) (lf 31780407)) (node (node (lf 49100427) (lf 17344999782478) (lf 49100427) (lf 49100427)) (node (lf 7664849433) (lf 27692932136) (lf 7664849433) (lf 7664849433)) (node (lf 42519) (lf 11426506755086) (lf 42519) (lf 42519)) (lf 9024618900863164))) (node (node (node (lf 6907426824589445) (lf 213303) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 5335924988247821320) (lf 8950044010512400) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 34276212383) (lf 34138553396) (lf 34276212383) (lf 34276212383)) (node (lf 64344805) (lf 15965226037286) (lf 64344805) (lf 64344805))) (node (node (lf 6316368399) (lf 199555) (lf 6316368399) (lf 6316368399)) (node (lf 32123999911) (lf 7050088977301528) (lf 32123999911) (lf 32123999911)) (node (lf 14112034373) (lf 33873262656) (lf 14112034373) (lf 14112034373)) (node (lf 34288293551) (lf 8598068753628220) (lf 34288293551) (lf 34288293551))) (node (node (lf 22292997) (lf 14044991363118) (lf 22292997) (lf 22292997)) (node (lf 7664323093) (lf 7190827272011806) (lf 7664323093) (lf 7664323093)) (node (lf 32132931215) (lf 6274106492733448) (lf 32132931215) (lf 32132931215)) (lf 17345860153)) (node (node (lf 25543128214) (lf 17488612752508) (lf 25543128214) (lf 25543128214)) (node (lf 5660817756472759322) (lf 6767929756511278) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 31765017) (lf 8600948797657102) (lf 31765017) (lf 31765017)) (lf 34560925375))) (node (node (node (lf 9808650761) (lf 213321) (lf 9808650761) (lf 9808650761)) (node (lf 45962891) (lf 6344065068055576) (lf 45962891) (lf 45962891)) (node (lf 98881) (lf 8880230121902134) (lf 98881) (lf 98881)) (node (lf 62770887) (lf 6626916852327466) (lf 62770887) (lf 62770887))) (node (node (lf 23529856651) (lf 13420736819216) (lf 23529856651) (lf 23529856651)) (node (lf 8737021457) (lf 8881050729097240) (lf 8737021457) (lf 8737021457)) (node (lf 28104297097) (lf 8880645391555660) (lf 28104297097) (lf 28104297097)) (lf 125557)) (node (node (lf 14429715) (lf 17068649934900) (lf 14429715) (lf 14429715)) (node (lf 32932981413) (lf 28495620126) (lf 32932981413) (lf 32932981413)) (node (lf 54894225) (lf 9020136803563528) (lf 54894225) (lf 54894225)) (lf 32831091)) (node (node (lf 84643) (lf 6414432739015696) (lf 84643) (lf 84643)) (node (lf 16021045) (lf 26889195566) (lf 16021045) (lf 16021045)) (node (lf 108187) (lf 16375128551444) (lf 108187) (lf 108187)) (lf 67501761))) (node (node (node (lf 27022144137) (lf 218453) (lf 27022144137) (lf 27022144137)) (node (lf 62218893) (lf 7048439709847576) (lf 62218893) (lf 62218893)) (node (lf 17618139969712) (lf 8950049647657018) (lf 17618139969712) (lf 17618139969712)) (node (lf 16042568028328) (lf 8597929704060976) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 12853775) (lf 13216056901656) (lf 12853775) (lf 12853775)) (node (lf 91699) (lf 8948396622106654) (lf 91699) (lf 91699)) (node (lf 14651005515) (lf 8954176305952852) (lf 14651005515) (lf 14651005515)) (lf 32947153589)) (node (node (lf 14955029) (lf 50364451) (lf 14955029) (lf 14955029)) (node (lf 33201942195) (lf 6767928951204904) (lf 33201942195) (lf 33201942195)) (node (lf 6128138514200037396) (lf 8385994004389900) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 17346914925)) (node (node (lf 24607806119) (lf 6415532250651664) (lf 24607806119) (lf 24607806119)) (node (lf 66419381) (lf 6556824327711796) (lf 66419381) (lf 66419381)) (node (lf 66435797) (lf 11429459545124) (lf 66435797) (lf 66435797)) (lf 213273))))) (node (node (node (node (node (lf 71301) (lf 212253) (lf 71301) (lf 71301)) (node (lf 31052357287) (lf 8948807059921936) (lf 31052357287) (lf 31052357287)) (node (lf 8740697631) (lf 8949361647578164) (lf 8740697631) (lf 8740697631)) (node (lf 67484369) (lf 8174890991509540) (lf 67484369) (lf 67484369))) (node (node (lf 7048439728771718) (lf 217431) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 16241463478412) (lf 8878027072098328) (lf 16241463478412) (lf 16241463478412)) (node (lf 35395) (lf 8880505536682042) (lf 35395) (lf 35395)) (node (lf 32298539) (lf 13080607617074) (lf 32298539) (lf 32298539))) (node (node (lf 10884489737) (lf 51195928) (lf 10884489737) (lf 10884489737)) (node (lf 15450533427) (lf 23395327006) (lf 15450533427) (lf 15450533427)) (node (lf 14649952781) (lf 18275397640) (lf 14649952781) (lf 14649952781)) (lf 33484548789)) (node (node (lf 20574709896) (lf 17068653080640) (lf 20574709896) (lf 20574709896)) (node (lf 16930540709014) (lf 25008567336) (lf 16930540709014) (lf 16930540709014)) (node (lf 16797136168132) (lf 8597237677450252) (lf 16797136168132) (lf 16797136168132)) (lf 6849983639568037948))) (node (node (node (lf 18094597) (lf 203051) (lf 18094597) (lf 18094597)) (node (lf 14103629321) (lf 6768200607888400) (lf 14103629321) (lf 14103629321)) (node (lf 17062194719) (lf 8880229853466676) (lf 17062194719) (lf 17062194719)) (node (lf 124651) (lf 9020278000614436) (lf 124651) (lf 124651))) (node (node (lf 72205) (lf 218023) (lf 72205) (lf 72205)) (node (lf 8468057615) (lf 24467500056) (lf 8468057615) (lf 8468057615)) (node (lf 8036632260609156) (lf 7262025213843520) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 12815647313021004) (lf 14319173532728) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 4938833749578622995) (lf 13424769657896) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 7664330261) (lf 8738252460682270) (lf 7664330261) (lf 7664330261)) (node (lf 106063) (lf 16792815713852) (lf 106063) (lf 106063)) (lf 65400503)) (node (node (lf 31253) (lf 17345805088852) (lf 31253) (lf 31253)) (node (lf 16257413685) (lf 33866971176) (lf 16257413685) (lf 16257413685)) (node (lf 126675) (lf 9018625780370446) (lf 126675) (lf 126675)) (lf 17347440239))) (node (node (node (lf 43848327) (lf 212283) (lf 43848327) (lf 43848327)) (node (lf 31319216805) (lf 8951006083193872) (lf 31319216805) (lf 31319216805)) (node (lf 34275686063) (lf 25012237366) (lf 34275686063) (lf 34275686063)) (node (lf 62245541) (lf 8175715893671974) (lf 62245541) (lf 62245541))) (node (node (lf 10615537167) (lf 215421) (lf 10615537167) (lf 10615537167)) (node (lf 32128196263) (lf 8879676339552280) (lf 32128196263) (lf 32128196263)) (node (lf 5912387943877872708) (lf 27432884296) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 17486886587566) (lf 8389848737566780) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 24333593221) (lf 51207214) (lf 24333593221) (lf 24333593221)) (node (lf 15719492117) (lf 8950045889560606) (lf 15719492117) (lf 15719492117)) (node (lf 14321487285390) (lf 6626087655197704) (lf 14321487285390) (lf 14321487285390)) (lf 6777925770114281528)) (node (node (lf 15889) (lf 6343651677450256) (lf 15889) (lf 15889)) (node (lf 33738815147) (lf 6768204634420270) (lf 33738815147) (lf 33738815147)) (node (lf 63059) (lf 9018489146722324) (lf 63059) (lf 63059)) (lf 17626476174526))) (node (node (node (lf 27017941639) (lf 216397) (lf 27017941639) (lf 27017941639)) (node (lf 8245948290253962) (lf 7188490004479000) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 17331157561) (lf 28501911606) (lf 17331157561) (lf 17331157561)) (node (lf 119401) (lf 6626917657633840) (lf 119401) (lf 119401))) (node (node (lf 6132957785691270) (lf 14044983498768) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 46489257) (lf 8883524630278168) (lf 46489257) (lf 46489257)) (node (lf 15969948371080) (lf 34144844876) (lf 15969948371080) (lf 15969948371080)) (lf 16808995429)) (node (node (lf 40185479) (lf 14594749278262) (lf 40185479) (lf 40185479)) (node (lf 16792832795796) (lf 34132786206) (lf 16792832795796) (lf 16792832795796)) (node (lf 14390073069712) (lf 6624438924614668) (lf 14390073069712) (lf 14390073069712)) (lf 66451187)) (node (node (lf 47534757) (lf 8877338803584016) (lf 47534757) (lf 47534757)) (node (lf 32801341) (lf 8950872670771246) (lf 32801341) (lf 32801341)) (node (lf 113245) (lf 8597925945964564) (lf 113245) (lf 113245)) (lf 199939)))) (node (node (node (node (lf 71303) (lf 220445) (lf 71303) (lf 71303)) (node (lf 8104385361822854) (lf 7260369503938576) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062723127) (lf 8879267780785204) (lf 17062723127) (lf 17062723127)) (node (lf 67221712) (lf 8597240898675748) (lf 67221712) (lf 67221712))) (node (node (lf 11279883) (lf 212315) (lf 11279883) (lf 11279883)) (node (lf 89647) (lf 23393754136) (lf 89647) (lf 89647)) (node (lf 100933) (lf 8951424037201978) (lf 100933) (lf 100933)) (node (lf 62248651) (lf 6697973865543730) (lf 62248651) (lf 62248651))) (node (node (lf 23794622089) (lf 13770109259806) (lf 23794622089) (lf 23794622089)) (node (lf 25146254995) (lf 6415946446563358) (lf 25146254995) (lf 25146254995)) (node (lf 5984586550283110412) (lf 28363485222) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 8883537143515316)) (node (node (lf 15899) (lf 17480969944128) (lf 15899) (lf 15899)) (node (lf 8739122741) (lf 25813876776) (lf 8739122741) (lf 8739122741)) (node (lf 45651) (lf 16786373242892) (lf 45651) (lf 45651)) (lf 34560407229))) (node (node (node (lf 51712645) (lf 201009) (lf 51712645) (lf 51712645)) (node (lf 7661177353) (lf 8949631693648912) (lf 7661177353) (lf 7661177353)) (node (lf 25954186911) (lf 27696077876) (lf 25954186911) (lf 25954186911)) (node (lf 124579) (lf 6697147621204006) (lf 124579) (lf 124579))) (node (node (lf 38083211) (lf 211321) (lf 38083211) (lf 38083211)) (node (lf 23802500775) (lf 6768201681630232) (lf 23802500775) (lf 23802500775)) (node (lf 27038279) (lf 27699223616) (lf 27038279) (lf 27038279)) (node (lf 17349179197644) (lf 15969252575288) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 47001235) (lf 51204136) (lf 47001235) (lf 47001235)) (node (lf 15719492147) (lf 7049677465744414) (lf 15719492147) (lf 15719492147)) (node (lf 6020121941324106766) (lf 6202088480577544) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 66973367)) (node (node (lf 8138255) (lf 65111672) (lf 8138255) (lf 8138255)) (node (lf 16257413673) (lf 6556686083450926) (lf 16257413673) (lf 16257413673)) (node (lf 126615) (lf 8386131711779854) (lf 126615) (lf 126615)) (lf 6886012573489609790))) (node (node (node (lf 52240007) (lf 211265) (lf 52240007) (lf 52240007)) (node (lf 15966585310372) (lf 33860679696) (lf 15966585310372) (lf 15966585310372)) (node (lf 34275683999) (lf 7190830493237302) (lf 34275683999) (lf 34275683999)) (node (lf 27577895) (lf 9020140830095398) (lf 27577895) (lf 27577895))) (node (node (lf 27821153931) (lf 211867) (lf 27821153931) (lf 27821153931)) (node (lf 8386960926004390) (lf 27420301336) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 5912387943877872648) (lf 28506630216) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6669628066400871474) (lf 8600955240108094) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 12389946041476) (lf 17480965225518) (lf 12389946041476) (lf 12389946041476)) (node (lf 5552520258781464596) (lf 8950595645378590) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 107089) (lf 6697143594672136) (lf 107089) (lf 107089)) (lf 17625670871272)) (node (node (lf 33305) (lf 20438855696) (lf 33305) (lf 33305)) (node (lf 8809175004828826) (lf 8879266975478830) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 6237280849675981850) (lf 6697145205284884) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17347443265))) (node (node (node (lf 27015844485) (lf 215375) (lf 27015844485) (lf 27015844485)) (node (lf 44911245) (lf 8877339877325848) (lf 44911245) (lf 44911245)) (node (lf 33849905) (lf 34139077686) (lf 33849905) (lf 33849905)) (node (lf 33481412265) (lf 16378886647856) (lf 33481412265) (lf 33481412265))) (node (node (lf 7259959083209862) (lf 51191824) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 23802499729) (lf 6344753068134430) (lf 23802499729) (lf 23802499729)) (node (lf 20748875) (lf 8881057976854606) (lf 20748875) (lf 20748875)) (lf 16271059509)) (node (node (lf 41758343) (lf 13219146793018) (lf 41758343) (lf 41758343)) (node (lf 8470160935) (lf 6415535471877160) (lf 8470160935) (lf 8470160935)) (node (lf 109267) (lf 6203875723856908) (lf 109267) (lf 109267)) (lf 66975467)) (node (node (lf 47532677) (lf 6415119933788176) (lf 47532677) (lf 47532677)) (node (lf 34007775931) (lf 28499814446) (lf 34007775931) (lf 34007775931)) (node (lf 32815693) (lf 9020688169994260) (lf 32815693) (lf 32815693)) (lf 209815)))) (node (node (node (node (lf 75403) (lf 218399) (lf 75403) (lf 75403)) (node (lf 7661178405) (lf 8949219376785424) (lf 7661178405) (lf 7661178405)) (node (lf 8471211567) (lf 7261198969503796) (lf 8471211567) (lf 8471211567)) (node (lf 120549) (lf 13491047002148) (lf 120549) (lf 120549))) (node (node (lf 44898955) (lf 207763) (lf 44898955) (lf 44898955)) (node (lf 6589009423) (lf 6556683130660888) (lf 6589009423) (lf 6589009423)) (node (lf 28642218693) (lf 8883529193680954) (lf 28642218693) (lf 28642218693)) (node (lf 62772907) (lf 9020279879662642) (lf 62772907) (lf 62772907))) (node (node (lf 28097979021) (lf 42810398) (lf 28097979021) (lf 28097979021)) (node (lf 6556824359486610) (lf 7471477617092638) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 28105345677) (lf 12942905735216) (lf 28105345677) (lf 28105345677)) (lf 8883537139837108)) (node (node (lf 41760395) (lf 53577292) (lf 41760395) (lf 41760395)) (node (lf 8739122729) (lf 8880228242853928) (lf 8739122729) (lf 8739122729)) (node (lf 45591) (lf 5851894829828110) (lf 45591) (lf 45591)) (lf 34560391869))) (node (node (node (lf 43330181) (lf 214325) (lf 43330181) (lf 43330181)) (node (lf 14107828777) (lf 25807585296) (lf 14107828777) (lf 14107828777)) (node (lf 34276212407) (lf 8881054487193652) (lf 34276212407) (lf 34276212407)) (node (lf 30726757) (lf 6626916315456550) (lf 30726757) (lf 30726757))) (node (node (lf 53811845) (lf 217465) (lf 53811845) (lf 53811845)) (node (lf 32128197295) (lf 8738526533284888) (lf 32128197295) (lf 32128197295)) (node (lf 54365831) (lf 8881056097806400) (lf 54365831) (lf 54365831)) (node (lf 17074802255) (lf 17624968783928) (lf 17074802255) (lf 17074802255))) (node (node (lf 13906453) (lf 12805219316782) (lf 13906453) (lf 13906453)) (node (lf 8202250789) (lf 8879264827995166) (lf 8202250789) (lf 8202250789)) (node (lf 28105873039) (lf 6624438387743752) (lf 28105873039) (lf 28105873039)) (lf 17345867369)) (node (node (lf 25677346447) (lf 66684542) (lf 25677346447) (lf 25677346447)) (node (lf 8471209515) (lf 8878854658615342) (lf 8471209515) (lf 8471209515)) (node (lf 23374361) (lf 6697969033705486) (lf 23374361) (lf 23374361)) (lf 34560931519))) (node (node (node (lf 70153) (lf 222127) (lf 70153) (lf 70153)) (node (lf 87595) (lf 8954167179147280) (lf 87595) (lf 87595)) (node (lf 8950050334534814) (lf 8950049110786102) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 61198023) (lf 6626779413372970) (lf 61198023) (lf 61198023))) (node (node (lf 23529857679) (lf 219519) (lf 23529857679) (lf 23529857679)) (node (lf 90673) (lf 8880638412233752) (lf 90673) (lf 90673)) (node (lf 28104298121) (lf 34143796296) (lf 28104298121) (lf 28104298121)) (lf 64874163)) (node (node (lf 14592728181380) (lf 47269428) (lf 14592728181380) (lf 14592728181380)) (node (lf 32930883237) (lf 27690310686) (lf 32930883237) (lf 32930883237)) (node (lf 10891858449) (lf 12937530994696) (lf 10891858449) (lf 10891858449)) (lf 34425137384)) (node (node (lf 20003) (lf 5921851526102032) (lf 20003) (lf 20003)) (node (lf 8740173365) (lf 8738941802938414) (lf 8740173365) (lf 8740173365)) (node (lf 113307) (lf 8597238751192084) (lf 113307) (lf 113307)) (lf 67501821))) (node (node (node (lf 22722978441) (lf 212309) (lf 22722978441) (lf 22722978441)) (node (lf 62218917) (lf 6415121007530008) (lf 62218917) (lf 62218917)) (node (lf 34544647857) (lf 25818595386) (lf 34544647857) (lf 34544647857)) (node (lf 33481396905) (lf 7331292299425840) (lf 33481396905) (lf 33481396905))) (node (node (lf 4464137) (lf 17343518406672) (lf 4464137) (lf 4464137)) (node (lf 50684561) (lf 7470652983365662) (lf 50684561) (lf 50684561)) (node (lf 54367883) (lf 33341632596) (lf 54367883) (lf 54367883)) (lf 33484564181)) (node (node (lf 78361) (lf 17343529416762) (lf 78361) (lf 78361)) (node (lf 5588619561848556566) (lf 8948810281147432) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 109141) (lf 8385306809617420) (lf 109141) (lf 109141)) (lf 8954181570909370)) (node (node (lf 7394316839) (lf 8878025998356496) (lf 7394316839) (lf 7394316839)) (node (lf 50690741) (lf 34136980526) (lf 50690741) (lf 50690741)) (node (lf 113357) (lf 9023574388038676) (lf 113357) (lf 113357)) (lf 216337)))) (node (node (node (node (lf 99987) (lf 208167) (lf 99987) (lf 99987)) (node (lf 6587436553) (lf 24465402896) (lf 6587436553) (lf 6587436553)) (node (lf 17062196783) (lf 8879680097648692) (lf 17062196783) (lf 17062196783)) (node (lf 120551) (lf 6697971986495524) (lf 120551) (lf 120551))) (node (node (lf 53288587) (lf 207203) (lf 53288587) (lf 53288587)) (node (lf 14910510631) (lf 8878851705825304) (lf 14910510631) (lf 14910510631)) (node (lf 28642216581) (lf 26893914176) (lf 28642216581) (lf 28642216581)) (node (lf 121453) (lf 15968178829368) (lf 121453) (lf 121453))) (node (node (lf 14317311564940) (lf 17343522076702) (lf 14317311564940) (lf 14317311564940)) (node (lf 8527424342803602) (lf 8949221255833630) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8318658068976836) (lf 25254721592) (lf 8318658068976836) (lf 8318658068976836)) (lf 33353271)) (node (node (lf 12803069781130) (lf 55617571) (lf 12803069781130) (lf 12803069781130)) (node (lf 16255315497) (lf 8880640559717416) (lf 16255315497) (lf 16255315497)) (node (lf 60999) (lf 6626088460504078) (lf 60999) (lf 60999)) (lf 9024618898766012))) (node (node (node (lf 3936775) (lf 214327) (lf 3936775) (lf 3936775)) (node (lf 22726658697) (lf 26881331216) (lf 22726658697) (lf 22726658697)) (node (lf 25684700847) (lf 8883528388374580) (lf 25684700847) (lf 25684700847)) (node (lf 61196997) (lf 16377544470566) (lf 61196997) (lf 61196997))) (node (node (lf 10611335695) (lf 201607) (lf 10611335695) (lf 10611335695)) (node (lf 25681548943) (lf 7190826466705432) (lf 25681548943) (lf 25681548943)) (node (lf 9816541705) (lf 34141699136) (lf 9816541705) (lf 9816541705)) (node (lf 34288291535) (lf 9020281221839932) (lf 34288291535) (lf 34288291535))) (node (node (lf 22309397) (lf 14182430317614) (lf 22309397) (lf 22309397)) (node (lf 15718443557) (lf 7472302250819614) (lf 15718443557) (lf 15718443557)) (node (lf 27836386959) (lf 11288262494216) (lf 27836386959) (lf 27836386959)) (lf 6777925770117435480)) (node (node (lf 25543128206) (lf 17488621141116) (lf 25543128206) (lf 25543128206)) (node (lf 5660817893911712794) (lf 24473267246) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 48733) (lf 6274108103346196) (lf 48733) (lf 48733)) (lf 34291445439))) (node (node (node (lf 9808654857) (lf 214345) (lf 9808654857) (lf 9808654857)) (node (lf 61693611) (lf 6414433812757528) (lf 61693611) (lf 61693611)) (node (lf 17071677) (lf 27428165686) (lf 17071677) (lf 17071677)) (node (lf 62770855) (lf 12942094397482) (lf 62770855) (lf 62770855))) (node (node (lf 27824823947) (lf 13421542128656) (lf 27824823947) (lf 27824823947)) (node (lf 8737018385) (lf 8951419473799192) (lf 8737018385) (lf 8737018385)) (node (lf 31325522569) (lf 28507678796) (lf 31325522569) (lf 31325522569)) (lf 16808995443)) (node (node (lf 14433815) (lf 17341510121524) (lf 14433815) (lf 14433815)) (node (lf 32932981397) (lf 8740314044999710) (lf 32932981397) (lf 32932981397)) (node (lf 54893257) (lf 7331836686534664) (lf 54893257) (lf 54893257)) (lf 32831035)) (node (node (lf 85667) (lf 6555170228419600) (lf 85667) (lf 85667)) (node (lf 16793237045) (lf 8739491558756398) (lf 16793237045) (lf 16793237045)) (node (lf 128715) (lf 16787446984724) (lf 128715) (lf 128715)) (lf 67500793))) (node (node (node (lf 5921439234722948) (lf 221525) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 49629837) (lf 7189177199251480) (lf 49629837) (lf 49629837)) (node (lf 34410429628) (lf 26892341306) (lf 34410429628) (lf 34410429628)) (node (lf 17073763356840) (lf 6909217270168624) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 10884489743) (lf 13426107645976) (lf 10884489743) (lf 10884489743)) (node (lf 7933291059) (lf 6345165384997918) (lf 7933291059) (lf 7933291059)) (node (lf 14649955909) (lf 33887942776) (lf 14649955909) (lf 14649955909)) (lf 34022484693)) (node (node (lf 5047131659050690568) (lf 50415168) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25683644055) (lf 24471694376) (lf 25683644055) (lf 25683644055)) (node (lf 6128983214411523092) (lf 9019312706707468) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17346910781)) (node (node (lf 23532490375) (lf 6556269740055568) (lf 23532490375) (lf 23532490375)) (node (lf 17343127581876) (lf 6767930561817652) (lf 17343127581876) (lf 17343127581876)) (node (lf 66435789) (lf 6626091413294116) (lf 66435789) (lf 66435789)) (lf 217369))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d8e3e3d5508f7ab908d80bce4e3aa602b3b188361e56027090837603080d60ca9df1808c73e807ce3a3a360032279e657f8d0d642d4afb2b48af9267c95a267512f3aa8cae2d84fdb3918ea1001c00644b8fd97c4c886800433b185887e7c483360ce9fe12c5ce122c5601b2b482662bf4fff4308ffd778c1b677850fb44c90f9805c09e07450d746790d57c4ced61f99f117d0c2ca7d060132129055702cade702600f2cb8b2a1ba600b2b48b6a09f8dde2f68afd2c3cade2c35e772b79e75801cb5e3a860031859e897d5ce463e15c5f2249e7d702cdfe7d55a9f6a79c5e10c9c092c5cade2fe8b157ffc2ca0dd83120c281967ff5dcf71884767735fff0a09fb5415c3ee1ba455b15691aa45390557fecade2c55ff73a1870b1c291857fccb7a2f98ad209c8dd22bf9fef7ee8e857f3cad209c9fcd7fac29a0a280417f9c3320e149e32788bc97f8c2d21c19fb6102830e0a380411c2d18a45847071c18b5e1c25fdf40691324645fdb3af8dd67f5c7be3c25f6b7da8e7d7f4cad27f3cdd22bf5e6b2219e697f2ca7a0755fc72eb9f097f0c8867bd5fbf03c83117eeddee4585fb703580c20105fb338d9eb57ebc6e27eac7727e9d07a7e8d18a4235f9f2b489222bd5eeb3ad9ee941dd19e41d4d7b35e8e517e6defe4575f97256910346791022d14e533948e5a31850ab42b90a97e4d1aa438d14e4385f8f3b28f8576ece3a1ca9db97e2cb6a7e1cbe62b48dd23c2834e2bf5f833e19f7f2d783797decfc27db479717f87957ddc89276f5f733eb9f6f2fc8c192c5c2962c55f6b2cf899d7d9ce4e3a85f6321a9f6202183817d8c86a7c39e7a0ca80417d7cbee3065f5b2179dbd7d5cbfa2c551472b791457d4c0427d3c32e0dd503342b90317d2cbee2b18c157d1c3767d0c2220c4507f45a907d7cfce4a3908c617ced19e7ce5e8f7a391997ced09e2385cf73b78eda318454b1529cf57cdcee22248f917cccade2fd8b157cbcade2c54b0f24b8b0d7cacade2c34113096862d043c10e00281117c9cca67c8cc7633e4d8335e8d823185f1f37c8e0a3185f1b3af87b63c25f1717f9d1d7c4c6161e65f0f21a9f0b0b883797c1c32e0658375421d0ae4215f037ab90ed7bfd19e4665e871f39e857bece4e0b89ef7185870d7bccc0638f881e3d55eef0cc9dbe1e682d60b886357bacc0638f884e3d55ee72fa9ecd7b8ce3e2079eb57b7c9622745edb46291857b5d18e7af8afd43cd0f23c2916a4635ed317f86997b3cfc63065ecb2689ec743b9ec346290b97afd16a43c5ebb22082e276f5eb73018eb63e79e863d59eb34619eaf46291a13fed0ee4628ff97aacee23918fb62188f857a9cf867a8cbaa3065e9f0b283097a6cca63e05e970b4830940bd13240b500f462900d7a4cbf23ef8c197a3d19e4275e8b0b48e5e1c35e873e79e833ad8f0979fc2ca76f5e7b0cb837979dcbf624b8b1127bc9ee7785e733318cc22d85e6f34b8d8d79acee2799ce5e3e15e4b0ef8cc6792517b12f8c61400d132400503745e9035796ccb27964a272898505798c1422f25e5f0e693d9796c09a1095e530f19e51795cc923875e5309686b244d4a3b33b8ea5289ca2628e8bc9793cc7a33e5e4b029842134ac07234a515b0ce83360104fcf3f38005452c372073500734c8bc93f8d15a4524f473f890053cdcf362ea8f45254c9122545e470298b61790cca633e5e3f3298cf5352cd060ec811a2838d4978ec09a107517b45f905d352cd4a12c503b45e9039450c3ba01d8c9a0f94fdf3098fde4505e37245809e2a18cba25c5e3335790673468d1e2f2441331880421048c620108e620b98715412d17e4124fd73f59065455c91201d8c9a252494f2448076326894d411d15645e9045451cbea2c5513736a86393f4cfd244d8c25352cd4a411917a4515e2f2fa8c15076cc7e33c41d7075801e0765d6378b9d625208aa25215e2f51f998e2a99995789c75e1cd876253b5dab1cf87665525497509949637994a5758caae2aa99b539edd6239e9da939cce727895e2b5d3974a3749741789cefa67f5e23129849a3208cf1787cdaa31e8e19786c13e2f25e1704e8d221335e13459916a4294d033409691783d16e430d14e4305e0b2b28c15340d5f233696c533fcd0230a8cfd781c5ba5475e032b78b6115ec57a77fcd2e3645dfb1e1863e31384cd3bac7a23b9ceea3b98c6177dddc60e19df30cb804134ac9122c28c922544d2734a8d262f25def46290ed77ac9de2855de73b584b61fa879d2a5cab62588a95778c9622ad8a8d777cee23e25ddb2af9dd72fb8c11774ced63d05dcf6a19a961129aa1366cd2e1334d973668c3e3655dcb40b913246b47970c887ba1dc47931e58bc61e45dc70b5832a0e15dc31648425355cc7a33c4d533548d563185dbf0cc837976ec5fe1b85db72de87423a14b7f2b48b222df8afd76cddb676c98a61c9983976dd58a554871e54e5db31d28732601413304a81322f243cb09686350eac3aa0f25daf0188171) (ReplayFast.packedGroup 6 0x37595b976dddb6899df9a7ab62637bf9ead7fddff67f65fa70ad905f17f883638fa02a7e986e1412d04a417625f03ea09588ce232271625b3ad884282c9eb23d542af40690950a9c2ae00482a5895cdd23a1625332c8425893c00e04060f32d9a0f1892deda3c2620f176a20d891c13a01062433ad9ed584ce132299623f2e98c1188ecec620f8f5588dd12676d6233017895188bc91a2f2615b375a15988acc96386497b25e8e89290c91e29062273799fd5888cca673d621f2d78385886c40a010621738d8e85884c3fa12743ff0ff8499883c3fa1294fdb3ed8fd923ec5da23e5fd73af9fd5882cee21e6620733b8ea9880cd7e35d8c6187fcc8a25261fb09fa04987dc04287cc32e06f837587bddaa0c561eb25c8b6183bc27e6f44a1f2bda0ee28761e72f49dea83b8af5878caf6877dfba39f61db3af9115875ce22379827e1f49bcd874d10645c61cf0af9eea872ce3e44291a5871cc7a355a1c33108e1d86fcc92250509b1dc909a46561bb3ec8fd986dcda638761b30b3810586bc72a3a161ab3b88f91869c9622a261a37c1a061867cb9228645871619dfd866c9de445619701a8945864c95a829618f06a8041862c386070c1ba070804142bc09a42b6187336a021860ced61f98f417dac0ba3369f6985fc0ee0c5617b3918f8185dc0ee0c4617338fa0d1339cce6318616f3268951787c6c678786d185acb5e0c46167023849d858c91e36e9f2981dcfae81d615f2278379856c75a3a1615743891aa3d75ecb2488bd27b28af9854dfee2bf614f01a8949846e11a46a4a5b2969f923d4614b76a84a9851cbd609d8de62bf6143397889e3e4613f224a13584ec102008829d84dcee23e161334389029806cdba806612f2d08e8584acb563aa61272798c6182ac89682a61234689eda82c611f2de875a7e1611b4388a61845ceb638d8f51275cad227489d6255891e3fc9dee2bd61130158101843c02e0a7610b31e8d56831cc4238649a32689ec77b18af5349c2da8314a833498a8227c601f1d0a01d841c95a2976103017894583fc9e62f251670b9916583ecfbe30460f77e48a5983cc9222be8a1283bd0ce43d60eb41d9db9839ca667e48f59812cbd2248a04a2be60e344691ad837c2560dd60db0b58041835ce36834ceb63d560cf0dd833222a60cb02b8991831c61a0985037324894938bdfba2bd4e2338b8c3238843ab0ea903617260c30b5826182fdec626460bb44090e9448cd263644007001912182dcec63d560b32f98ebe1f08f0982bc3fa16a60ab0fe8715829c9de29660a31aa84821c460671858705804df2a7cb829a2525f6301c89497a1c3fa1c15dfb33b89d5770ce4e3a95dab015805e2c4519f0b9918b0248b6145fc93a7ca516b2fa8c11459c2da01051530b89f61453ce3e804513f0f19df944ec68e81951332f99e8544ac75e76a50af0ef9dc1184c3b618443f70eb83f512cc3b212c492b24389292c0cad22c04a5f3008a5d2bfcad22bf4af72b48af52c1cad22c14f573018f550dacc0a0da4f5b3018f593d4cc063d44f633018f6129acc0229a4a673008a65296cc022964a633008a61426d0ae426511b44c9119441d132441501b44c90193f3d17e3f350cf45390cd3fbd14e3fb50434539041442d16a442424f45a824d449d16a459506f45a906d443d18a44350cb46290c941ad18a41a4d9f4678d9d445d19e445508b4679089367d1523674c2744e8c25448d13e3094b9f44a8b9d447d1222e7511b4498b9d445d11a2e7510f4478b9d2d1d10e2d151134458b45442d10a2d151074448b453fcd1062d1424f3fc824d2c3cbf62c3609f0b283793d7cc063d75db738e9db5044c3c60445e5b0ef9e5978ec3be78e5e170f09e1544dc3c644d457b32f8579366c3c236643e70ee83e5250c9122504db72b98db5098caea09844230ef8421109c3be109441f0ef841d106c3be10644170ef84152c4cade2c44b1b2b78b1927cc91a27c49472448945826c12a76b494b244894925cc91625c44cf0f084cd18ec3c618e463f0f1863d18dc3c618d462f0f1862d18cc3c618c43cb0f183c9825c2d20c460930b18305259c9662d8608f06ba08b0cc888a0df60877e68e85820c05203f607f2279fc581ecc4233d5e9b3969e9981dceca80060732d7830981bcdba3a9606b0c283162d780ae3a98cce26860671a0869270960630c283120a19fb5817c9b22d85ed73799ed542ccba63054fe33f890b1816c0f2815c2ca0c450d344c90d17b5cad22f987d27b5605343e91917b0c95a77a89927b090c9813c2d20c35ed73c2827e7b5604b7b1898d811cb7a3749fce810dfba3a2419706581a20105fcf2de8be67f3603f2fb8abe305603b1cf8e3a3a160373f28c197e1ce363e68eb62f987d23759ff63c251874588e7d43bce363e68eb62da8dd23a1916246290ee4619f857cec2967a55e1378488e13b4ced23b38c6142fd16a42f501f42b901d466d19a16c9f3980cce8e457919e301919a3d55eaf3b18c06)) (q (ReplayFast.packedGroup 6 0x9129f7a2448c5a30d8c0a39e8f963ee89c628f9da64cd935e4cb93264d9936e2a889de2568e362f78b723ad8a5a35c928e9098e1a4d28ad237489228738af64b590ea21991020d89d99909cbea913a42590ecbea7ca5da72468c522458c462aea43a2a34a3f244891a2fb8ac628f49c724489163118c362b289c627280f633d4e7b8d68c1e8ac8c363118cf23168e1a244935e4cb93264d9934a2488dd239e9da5917c5ee916c7ee24263bf9098fc67b9801a00f8c4630da3be911a2b233e85f203ba17e24283120aa86be80163bf3f1a4267b99f7a3168c363aa8eae2d78e2a0c283121afa3be91164573f19f5d3edce463ed8ea9914c876241644f2448c5a30d8b127ca8296387644b30d9f7a3148d5e7d2a4470e391dd910ceee2f2643f0c08b614bbcec63ad92ed90ec1b63638a8990de3666ef864a6e264333638a9990bd36e90acd724a364270e2920d25bc96e0c4478b1e28bc9908d01e0d5639b8e68509907cae22459d573979d55906ced62f264172b889163939d570b48b6174ac2e21c55c4b0f385e612a5a837559c4a1929d2969dc5e60f94d1b8ec8d5e3468f8110cda7610ca41670c846a6a0641710c9c0d84dc7e212d850a1ab87917bccbea2c44f173e79ef1339c88e84d4cdf3378ce53c1cf062e08f15899cf96242601f2dea266807641322c83fa1c4640f5178832512640b0f183c21e8640732c84198ffc48a8ff640321988f5886c4ba8864d4b31c8d498ffccb202384218fecd0612c63f71aa87a18fcccbe1064d270a08d258fbc09a10563eb01581058f9c08e10763e302384158f7c08e8f6ccb210763d735c97398f4c5e623d62ab17b88f5343cd0e344a2aa3c463cf20088f58f2c5d223d4e9b3a68e19328c82a20788125904083020855632863c75b896ee21095d9328cca20fd63c34e6838a4f0504b32f9e39342c67219e9c41170c3028a7411b0468d0a14a85c241284b16e9e3c26e9868670463c319686566e05fa71c99fa58b3c8728b363bf3f18c2208c89098eecd723d6458f2d78f823e18cbe16386fe10963b736a86350dcc372241634f01482168d363b33458d5d8e2c08a0c0a3898ebcbfa37f9f29835cf9a8354a1f2d98a1d8eacc763218e9d8e9c25604d80418e8c09a8cc4e8b38e8cda3a2639f03582920c1639b133812e14649bf0178c7e26f89498e5c3ee2129c758e4c5d2363636f17489016a1c43270c9c021119a8110cc43210b845e6a444336ac843271e5a7769d845a110847269c5a7769d846610d9a8569de36e69d638f50181565f2638b01581098e1c6d2096863d8e0c00e00b82a18dfc00a00882a18dec33e2f26377009802a39463732ac8c118dbc44e6fd636b00b82a98d9e3668da9c1e1a09b7d8dac67e19e9bad8d9dd166e986927046363377a0418d7c0620aa50af32f90ad8d6cbea306635732a8e6582dce3682d41bf07181be010635301aa34f04981718d2c12e05c634701b80762c463433118c52364633f30e8016317829e3879f2d8cecca633ca33730b8d918ccc4263968cbe3e4632f0eb83b61b94b8b40a90e24098c0a05f895a4428b8a29763272faa32236a83ca8c9632b3218e1d8c7df2a8c79f2d8c9ce1e3248b118c8df2e7ca825a8c7c0720a7631b2ea8bae1e7631712d85098c4c00a05c630f79c84258c2c84a83d6307018806a2c460f735c895a277a0f63d841970b5819677cc2d60e0837e0b79df1069ce523e3419b06681a6010630303680c601062ff3af8f093e2c1260744d7b3e18d7a3e262fb30c8631273c3320df496f2d689cd06ac96e06a8a8d89bdeae421a26d0b5c32a0b58379830c32a83062f70c987be3af9db98bcc85e0df62ef0b59f598bace861c28f158b9e00a09f87ba17f8699423e02a4239ead8b8c05205c62df2778a618b6c27e6f362d712d87918b4cdb218d60db0b7a0d98b3c1ae0df4c1f2fb8c1d7ead8e2379980576ec5fe20c9faa76e62c73eea2c58b2c87206b83818b1df7e30661d38748e8d8b0caba5ab62bf2b289d18aee2be5285f7f2eb8baa21e9f7e8ae62bf3e6949d8aec87a3e162b73588f817e5cc027e5604738ea0458accaca30860432daa0422bf4c1f2b18c1d76ec2be76e5083420895a44160bb256a0b98abc9f22f26133063a1320da4a1f2f489222875dbb20c9db98aad11a46441df0778aba07362a738ea27141ccafe1a6d0721a65ed341c9ed18a8ce3a38d98e57fdcdd67fd629f09482e97e6df9a214883e5905f9b58088425dd4f472c0883621396052c0c84620b884a59c497b2b4897a43a90fe77b91023d191620bf89863a2497f3d79f9a3a3497b2b48b7e2c0897e0bf8ff63d1910245d897925fc97e26291024578e8926ac9aa2d84caf32b8caa2d8629b06c83758a5ce3638e94498a4c9222be628f8149e818a2cdde50a6287375a0873ada0863d5628338d8e3a556627f248a1e589ec85a12d879d89dc5e6146508742191b189ccb6a3748bd6854507343e907189bc83676e5ed31ef9ed189acdde) (ReplayFast.packedGroup 6 0x91662f2fb8ab2305662b2b29e2d24ec93a90e651f2b1a51d979ce5e0b4a1aa29c8b61795cb127959f2d2e4d0ca7b68b929798f052e4cbde3c38b92284662756aa192565662312d850d84bcb2e84b661f78d8b61986ca0e263661712da319984c7361d3876254a65ff203881a5fe65c360d87565c74613970a5fd092c24a184660f248a5fd982d8a21cf971d981d8a260d993e38e9d01980d8a21ca983597fcb6a2f48af5961d0ea43d9efe433a5863d565fb397888686a65f7277895a2a8818e29765f338ea2e9878cb6a87865a338d83262108ec695ba47246891a67e8912639f8676194877188ccd3627c612f449a12d3c0e5a23c09875258c9622ad89c9858c75a1d097fd3d0e43a87f8f4175ccab6258a23275c4e9344990be3a4a16226365ef248991997adebe2bd65e72478dba90e65e32ae9e2d977c27643c65db08b821a16965d73f2a359974ceb63af98f93a1ce3a1cd8e8531dcc7633c65cf2779ec5972c6d2321a465971cdd23c265c343890f596fc9de43591162cca0a596ecc3a3178e1d96dc4ce14365b3019a4e5870cc2a87065af751868670d5ba76e99c2674286626ed65ab4269fd5969cc363168e1d968cf0237799f1967de72108652330aa521966cc463168e6638b64433168c52246a441965cc363118cf1964ccae33c5e5b1269e5a12a64333118916314891a90c658f02e8aae3369ec9950cec6950658b30e8c4a0ef83ba33c849d854cb6a85465872e48a15960c572127616f1c58706395863901dc07685b657f34884cd95ec9de256a577442911d95cc75a1d0980995bce363b1884280c656b01b83e51dfc9c233f43b30ec83b61df5e1715f9e158e1e3861b2656704981cd958cc2e30c8eed957c25a18e40d385980d212a655b455a439955cda23878c2a3996553105841a0289e71953d14640d9ef1952c41e028870d767c9ba76a89496dec14613343ff76783666de40c703183fd951c3ba0f08505950defe91c653f0f38505355c4aa1268cb2355653b3ee8c19932cfba93265370f3a2757f4cb6a7f46533096870d29bca6e2f24c8f32383e594bc5e6242652b3488d5d949cc7633ca52330f8d5d900c5d2900651f2ae89f1946cc2e3138e1d945e4f68ca640f3698eee30ba1b550ce40e210884e50c5d9b3ad9d99944d5be2489599943cfba21b9e65942ce3a38d9709941cc2e3138e19931ce3a9314c931c187160b6863901acc9201a8951938e4f693865033af8eb664a64ff3978f8d766dd9a83564fb36aa4b993dcc323138d5d876cc0a87664f335c81828b764ef1ca9ff5863c75a7fd60e33b1a0e27ab419f067a18d93ac4c21e764e732583e58a1ce368a1623788d918d938cc8638664df3b28f3d936c4b616941b706d8a91234ccda2f4892223464d72189ddd859e16612a64d33889bbd933dc4a0f3a1678598101932c86223f60b7210a0b5886c5aa88685a5931ce3663764c3611a2f663f61af38ea1ad92fc08e04149ff7b69dee2f78b6a3748af627f9ec592ecc963874f033748dd661a49ff27f8f010f6c0ea0f684998adc26689e619f86787421d69801867d5361ca954d824ddaa0c15fef1c28e817e6c81a2039899328cca27e696717e3c7ca3758f097b7c00a00381cd75ccab67b75d6f38ca2b52e0cb828675d037fb872a6285cff3eb9f8d739ce3a38d98ad6e7db9e3758dd260c5b9f60f8dde65b5b9b0f3849938bc9162b88b612bcc15e0598041236c28682448d32da8e2d098c61e0b18261231c3c60ef871122fc8d223188be73a9cfa2bc9b99234c8da2349d026e78af273f48db6f19d722bc9d79232dd6e23288c22369ce575bdd6e73588d274d5d6f23188be7345d6775b9bc22bc9d657e6c80e7e664b727489ca31f895192cc086014810592bd1a27e887717b1cad22f4910d3f5cb722f789223748dc37b1898d0d7ce36435835e9214c270a5a17d184cdda37086123f58c253a0ce822ca8e9192acf5e7e4a2dd38bce2e3a461db0c9a1d9929c2d285d523f1b486c636a863d48ed23a48f8041928c2ce03383057fbcb722f489223779fed927c88a76f649b0dfa4972eb8c190d7c35e29764932ad8c15923cbde248a46d922c2e22258381783de0e26364873019efe4408b8e91c64832ae8c1589ecbd28a4604b31283be0f08c56362859d7e6c80620496553a2c73e3a25dbb0c99db92a0cba62a05ecb2d99ec93d1cb668124d0b1a08d09367df9a3d28f452b6c7da89e424f2b6824d2b5cad636764773e8a4753c5ceb63c563732fba371163c0a216345c302285c191fcfc67d9615f0b8a15d851cb6e851647b0b29f5983ecbf283e64773b1881291cce363d5646f3749fef7fb8af591acbca2a0c13e2a05fc33979fc1269c0922698971919c6d21b18daa38664630cc8ed62ff8bc9912c3320dd64470b283127c19fb5909cae22458e462d863bf3f0a3594aae3be4aa8dd24b063bf3778dd64d461cf03b8cf943ccde643c8afd766d1a27b68f0139ed1a228fdeda7a04363911a3be))) (q (q (ReplayFast.packedGroup 6 0x809656b0c982be20c8369785c6c295a457f15f851a785850515fc06e32383e61448c2e04e857e13363a300381d1887e46a88763338cca3a20b78385745e6ee7079d2619b9d159bbe6ee710864a75166ef191865670d66eb3eea35969dc05a69d5c077019c321109bf96e0db8219a9c359b9de7287a66e33b28bf23eb8f399b7c8ba9849db19b6c5d2944c7da23d55a794495a59b5c2560a760cf0b2a0ce9b3505722e8fa20924b3338e873e4154a532cc8a5244366d306ca4822e98bae2a38b5a0dd4a6b3d79f9229a66cf0b28381366cee23e047871e18d999b2cc4210966c76ed9bbe1a29b819b0c2d28259e96393a02e7d99e52125a3de1c45fff7ffa6bf0caa4459aecfb230666b72d99ed59accb2a7ad66ab1c1a54b1c38e6292c548b52286cd92cc31223d808e121841d89ecfba23f517f1c18c42395a54939fc2d239388c5381ce0645f4ca339f8ca13a2cb723a24a832f08a816decb6689e4d37085a4b1343cd366de497b2dd8979341cd06343633f00ea33d7dacb727da4b8b2aa8b8983dcaa283d630b38fa30987ecb6687e49a32d989a17b0caa27b05eef2759eed970c6ae95bcdaa38a474b1d2872662a64b7223a1a9923cc9638a62b71448c8e141626f3ad8f0d88bcaea2b98635453c73a45340c717780c5858d80e214975935be16254c872a55241870618d6e001622b214a0d5877cae288b5d032ee919d522e22a1b1493f24f8b114bec18e5224f43397886e3e3424b7d28249260c5de06682350d7e1de2bf424b0e499523d0835e0e4898289b9f72739824a7409965092c9822fca1ee3058aba0e4a26e7dc9ce63d08b720d7996665f98a24c092fa657884e0af895a092a4865c790ea8ada17d89bcf420d7a1ee0e489822fc8c169298a9e2ae99665c7995e7a5a1af336895a3d1c2663d14f430e489822fca6a90d7c392654a6b292389820e4a1ee92d9f7278b8a9e2ae835e7dc997e2dc897662882be86ba26e36e98ee90e91463b580721fa8f410d7d15e65f98a2657884e277835d923c392654898287ba6b292983922c5a6b678b8a9e2aea6ba45790d6923997d8c5c5d68c54f432fe8f41923cb725c7a5c26578cda95b895a277a19229798ee3588d7205d97aa175a48d9aec9820e4a1ee92da4a69ac8b729ae8e363a3971d9aee6b60e4997d9addf7226066b326083922fea6ab782993d92dcb1660d4e8f33687563a35dcb7728369272c3160c48b5a92d8072272424b1cf82499a9c14e3c1664f356816a1fea68d98cc01600e829d981c38a56148232bc8235206c81a20860a3129a0a212650372c490367cb64db099a071923c87e936435f2dc895a0d7603338da031098c28209861e304f823501ec29201e5f9b0f183be1c65abf17582353c1c23609181762a78a5d39fc82a7e64b9338491452b0c616993427b09e8005275c3c60f08791266cac298c49830e4997a7d28981261c34e3c149830e499522e483923028bde87b899a9ac8ad23748b6a275a6aa24898a29818af60af8e3a43aa48e8789102982895a261898203ba67665789462ae9abd275cdd22f798a203c8aca2da8ad230282be38e89d639f8cce9a966ab0e4993d266e1ee2f783920b4a4a69aa8b729ac8dd2248971e2bd8cda43d831243080ae26666b32e4a6af0e499659aae1ee0e482d27ef993d39fc0f239f8cce7ef8b5a8af499b2dca1e22cf8999986c95a2a88991267d0c2267639f26790b64359efe297836683561ef0e283925614b930e4995278b8aca0e48b922dc993d2e4c3920e28e6a975958678b8aca2aea6aa2f78b9287b993e302995e60d98a225687d286b82be38e915e45891027b68b8e3c261ef78b8aca404cbea0a5a1ee9534b930c79e2e2b28a9e7ce82d29298e5e780a39e255a54e099993e2f78bea60d971e97087d2336a2923a4916245b90122e490c298683559aacdba3759146561829660d66a7878915e247910225589c99a8c14e0d5669f2368041415c2be21190559a6cc8a3219f299a5cdd686b669301882a19a3c3ce17a85199a2caf21416687336971d9a0c2be440663f0af8369977d1a64498e7d8a4c75698f45a78359f027f444cb13285a543ccbd643c624b2f5a5dd874c7aa23d4b3b2ce83693b0e24a468495f17c88f5092cbd22da8ad20af8e3a3028cda234990695ba1d2457916225790767bf9dee1b8a4728a48ec209262572daa25599fc0d60c565ef2b280f292d8b5a7ef618776783157c6cb72923590f2f58dd23a1870a7c659072dca1850cdd90697b990d098c336098667b03b85ea0c484aa12682ce8946677038a6730a3831599bcac678b666b5f5817e50266670308af208f66633749f19904e4121c3665f3348005985c7e298548232089775996d11a425665713087a1994c5ae090664f21fa64b1f8a2d5184c922184a19124de30605c407b24d9daa8c1a34601e61932a8a191991c3fa397889a1c55e07781939d990cbee80d5fd32f59fd198fccda3a0663b2f59f1998dd98e336973198cc16a) (ReplayFast.packedGroup 6 0x635895262c83667f798ce374a60e0d4a28d7f7c36605398d6628895262c8b7217b9f4a62f9f7a6368be618498de78b90122ae98029c598c67e18dd61d59e82277895a5bf918203b90d63c1436763598a225498b22dc85ee7d298be18498de7de98da3ada7d2301836678b98ce7b589fe60091a21fba3ce91c4367628895262c98d67d298be7de98da2f9a7d218498de2a78aba631a27e63383662479ef290e82660a58dba9c59e827b0dfde0d54367628895262c8aba631895a7d298be2778a9e6358b7217b86126379f7a6368eb62f99dea7b090c602b90d67bf8f06297a47208688020d9a6ce592627f2dc8dd289f430f1788905038c0e20c367d30c78322935d64a91e988d184c612935a2c662867cf31e8cae33e67330b2a7319f2cba22d864d7935a7c30e8943d935c6120b29f7662383227dc98da3afa7c23088a9e93567c37d298be184a6d263189de30082ca7c19f7662383227dc98da2f992d24b58f963ec98d69f0a06263367c33af8ad2374911a464a639935df4a62fa6d263189de30082ca306a35a8ac8bae63398b20dd9ec625681764368a5d184d64a184839262846135929f7a3ee98da8d68c1a30898ce2fb98be9f2980209f8de69f0988e7aaa4d66358d620e3943e8ac8aba62c861263167c32b48be63ee838e50fa2b22ae98b2631a7c26de67cb3ee964a0e3a45e50f67c736e8dd27fe98cd9f0c9de87690e93a7cc7e3a767bf30a8ca638a8e9d9eec83e35c8ec63d8635328ba3519edca7a365483b9ed883a20f95f99edd5e621497199c1c2ca9c15e173259e159eccb6226c83117a9ce467a967af0f183be1c14f930cc8ee2224879d25fc82635c8fa238d897d0e1c8a20728f922ef8bc62a68b5a0e167ab377a1517eccbd63749fb195bce4e80b8ea231ea56d9e9c0fa0c467a30b182820c25ecb81ca16a09980ae7b2606b2488b6646891a677b90be6de826681a679f377875a854676318588569d887919e6c12a05c67970098032074562f580962d9e4c3c60f087a584bc2ca0dd4b8b2e2836983ac3924ee5faf5f985ba5264b873af8dd61f2874e17f8e3a7eb8b867e39ff64608b2e83a5faf38e87727eba12e424678f58c966617f96499e2cde670767870e495f14b2c3924f152a74a9930e1ca92c9670cde6670628b580963558bd62e58e5efb1d3871e510560704f81d1580d6025b48de65af56033758dde5b0480f2039606590880a580560720188165815a5f07b81ea697562f374962d462ce5e2d8481b0b39189203c80e20654975259efa5245b9f6e7998265a8de660e5acb26b809225c5a6b0ef83c2168578f69a82026b24f033c099fe61c8de667b577b5e3960a20c97797becdd28a24a6f0db8a6d220c8827be678333d8e4e2d866c7374a0b28149fd1711dd4a711842e72760df0b28312911821e83765af11784466ff513b9b1913a96b5c13751866a6ed468b1a29c11197c65e745677f9df865219f9c159dfdc261999d0993ac042456a4e99decaae268c92226867773aa8c7a3f6677339182ca3ec8c1a2e88baa2eb8b6285e9e360dd611b0b2a4493d4cd72060a11a3d4676f393870d9dac2d21c348fb1f5885a23e676739ea2299d8c6ca13488f5157c7d621586161e4a06615788f59d7de96825a75b01582a99d5cc2a32c8e2a3a96133256a1319d4c2d2393a47e3f19e963068c223aaa0967948ba226a8c7a32b87121228cf945fce2a36a917d92bdea29435d5b17fa4ae7ab5ce33af87c20c88771735dcd675688e67385d5b7569cd723a88f27355de70cc9de5800e0022f1a15d779c88a779646b91a8f919d3c5121ad850d9c1e7069b3674b0b88e5e227a15e81fa6ce79e8bba3058b6229da0157bdce4e7bd664b029841d96ac4ae1435c433108e29426cebe4268f09707cebe17f87be96a40cf0b380ce0c45baf3b587ea3cf50532fa903f76aa54d3e3c16205b80411a4ce463e3468f79284220288b611a1c85a992465b007800e04143f719683f61a1868a1959bad196c6921969c4219a9c15196c65a1a39c1d1a4db7e6e1865e6e246870fd9baa1999bcd0fdc6921a1866274940ff007800e03f400340f90520fd800212c67473e7a26d9d0caca304673f43a9b799cec2667a542af0ab83559cdc2ca0c4a73391182220ca83759cbcc4218e66d32aea6d19cac2ce068837586cc30a86c83159c9c3167679e2d6ecdbb219e86627465bb36f0864a6ec67231ac83c916fd40616f97a99c7c02200b81d1928c00a00882aa92866db90890fd95fe57e14662db095833d810c85a9b6495303c85ee2548aca091495303c83120b382c625489c62bc499b379a2d925bce3a810495398a80f217b899a30e8c4a005a71a25480f233d896d9c6c3ba0ef84999c5c7d2600671304e84cd9c3c4aa127808e109670b38d8e3a60367070dea3a70c4830a02180568e967030168c820f966ff2ba8ade0aa66fb5bc8cda61166f7316801a18e82aa81c870d9bcc2ca0218311824c29282466ef36a8631809c2ca)) (q (ReplayFast.packedGroup 6 0x9f9d0c628667e32708ead272e62a80f8aca03c89c99f7c37a0dd81ae22a66a73f1a6a63f665f32da8dd297c67631f5a7619f6e61a9f5c0ae2e260bf2f68b7682f8fcd9f4ceb682ace3e212a0f5405c2e2393a0a92aad00a405908a7bf8fee1dd8f6214a821105fc17e2aa673f27791169cf64ff227a4fd9f1cf9630867c344090ea983677b251a1020c567771d0954d9c8caba30867172fc9fe99b9cbee9ae66bf2ad8c219adde469b94dc32d989222a8895a37066a73088fb63068baa85e9ea621d9e9a391a7768d69f7a8ac8aba33e8d9217ca17e313890a1af8e2997ae02a09f90927af9b79020cec620d8e3e1e59fa24688f62425902e424907e17f82be95a905e1bb872202063df122a3dd96bc85a24162232f5a221961cdaa9c85c6b0fb87228e59bfa71a88e61959c71936c2ce0c464d7219a3e5453c8662414f330ad914d3b4cbfa2b7a3ae37f9c0a3ab8ea22448c7e01ca6323928e429b58c623b48f3191acc42398863b18e870d84ec05684e63cf0499dad8b9cdde1caa2e51a6e00a1ee827e1a65ed3379827685187267b4445b71e845a71562232d98afd6a3e5ae6a3469339186928888f858d8cbaa9ae623f7169b5614e9cad251c072251608738ea085850c39a52460e70e39491821c27e2f6a3613fecffa0bf600f2019f15419cd726354f334198f317facf96306405f017a1fd77de6be0dd4dc70709df52b5c2ca99da7a60c4830a2b380ca0a0a1f5181ce3a37186062b55f331738505637cab688fa1a5635dfea6de58cf34fa5a9631e15e2f1a14162fc1ae92258b3393a02e7938ea1628ce5e1c54b8b25689de9a99de92aac2be38f884e2e24a672568aaa299588f43690de77b907e5dfe00e2bf56ff35ca0e5592cdd238da0853f9c88a79f4fcf09c8af9064cfce3f98191553d2d29359f7a62852d30d9954e0e798a259298d64b483668f3954d4b4d8da4b498ce0d9954e7f39ebe46390ea7bf8dd22f998de9318f9a44c9ff27a098a21d99f325bf564b5928bee62f8bae2ea836655392d263382722b498da2f98f5291a98de3018eb693598a23f1a2b230898b22ae9b7a63190ea27790d6445a1920c88d726238ada5df64d70d9839e553646b0d9954e09c8f523eca17a8ac8c2235898b22ae9b7a6319feb43a90d6864564b5929fea635564b91a836655392d263382726369fce9b19dee62383665538b6e2b48f520e7838a78298a259298b294ea6d27d698de93198c60ac8c062568ff191ac36655398da7fa98d63e98f9a62898de8f3e2c60e296494b4d2d2829cf968d652d32fa9fea4b45f937e4a0a58b2c1ae065a3068f35feb0d9954e0e79ece62852d32fa98da3d4836655392d24b598d67fa98be0e7838a8d69e2e98a98a25928fba2a78aba62c85ee637a4c6631895a3ad89de2968d725dfa2ce06b88728b2832a77c82de2bca3cf76a82358f2df762248ee22d7a46a0df5feb7d28f517dac3322f25f331eaa0d6200a3d17adce0e7cc58031fba3c950fc052040905700781713d4c366553839a50f49d333b89d12cfcfc63084aaf3918fb284f49ff7fa9f2d184cbfa2f2436718498ce0d992d24b59e2e0e483a2592a73650f461318498de2ab98da3ad83663e78be627f98021f19ed63798b2a0e49eb659288022049e7e6234aaf0d9a7c27a48366635861263792d24b58bf230590569cd964927fc3664b492d627f943e7ff839259249ff0e883670d9943e3d498b29368b3e3058bee62f8aae27f4b3f2a789fe62f8bee2cf98d66289f7a636a7c618498de6289f7a6368b3e6358f9a0d9943e3ad9f6a200a4724689eda82c988e91ea3cd7dac36650f92d24b5a4d527fcf5262c86122cf98d693198de6289f7a6368f9a0d9943e3ad8be69f48c0627d815693690126338dd227f8922983916242ea5867da88021fba3d25bf64db18498de6289f7a6368b3e6358f9a0d9943e3ad8be64b492d6600a7163759e824609efe9364f53628a03e62f86126379f7a6368b3e6358f9a0d9943e3ada7d230192d24b58f5278b98ce27f91a2936e472200a4d79c1a3cf0e396493d4d8a280f98be1848b3e635a4c66379f7a6368f9a0d9943e3ad92d24b58a9e2ad98c62778f525df838e59288729c14b3f0d9943e18498de6289f7a6368eb62f9a7d23019ee63f198ce3068c222b48bee62f81562cf98b22ad98c62778b9e4079fde09983560e387c29355fdf0c5a0722708ea92cfc36650f98a23f18c1a2fb98be0558c222a79ee66339f7a6368be69f486126378b662489fde7b28dba2bd90f643087ee23fa52e20096fe02ea27e2648b3e9615ecb3ab8ea23339ec989fc9222d981562f98af6287a77a43f8efe333901e3aaa4da0d55fdf2f998029c58de609fa6da2bd436718498de6289f7a6368eb62f9a7d23019f4a62f83663e5a35a308a2b26338aba62c8ad26318b66248a45e27798024478de697a436718498de6289f7a6368eb60d99ee63f198ce917a2b2600a6b662c43677d298be6289f7a6368be618498de) (ReplayFast.packedGroup 6 0x447936d0cfc9164cd920e0cf9f7a4d9433f1da89122b8803e00d8ef247f934a90e8bea9ba8dba4dba44282c8e360cf91827bfa7ba7ab928e553839a62f91dd447e2c63ee8c1a2fb911d6d9c87a827523b2eb9f7e48e5b5f8b1923b7c392396d2d326336925d643d34a37493654d5c9c64774a5f1c2a661245c36624589c6297470b1c2a2554a1c3a25244a5f4a19305245c3664c189162975323244801a00f9ef290e8e120a749172b889164c9935e2dc92ce7dc9d565f49366553934a3e9990d4b3c39e4834a5f0d993064cd93268c4936e4d7839e483a47646a90e238d88123b1895a0b2a59a4b3932e2778aa283d8a5e4a3817692252cf7d292870e891dd48ec2ca966522706ba12d488c73e487cdd2895870a82c520346191c947fc2729b151870e691fd199cf0a7b69185198c6628d986521999b81473db5e6d986da6d24b9f21da36d1a2dd162e7868a9df4b9f74586769df43670d98b9e4c151bf7f78c21447c3624884b9f2e78fc63088c1a2eb911e0d89235447c03600aa09e0b2a05621c837608881d12e7c3664cda38e4c18fc681a91ce4838b9e4898b3e8b19f7a5ef8a9e89f93567b392ce2eb839a524a2b28b393228c292852e7d1ce2f48ad24cda38e0d9930648389de3f18c02006803e00d802a7de8c222e7923a0c882723af911e7af839a6de91be2b2921d2e7d3360d99306473920e006a06a00f82a27dea2c689f8bd22b489de27d8c023148c360c88b9e447901e7af8d5e4d982722f48b6e3f383221f0a1460d58a0e6f287ee4ac51cf0d99306473a45648051cf0d993068a1a4560e691cd8e3c3660d8838a47f43670d9a3130e49235876cbde2b489222d9a1da43190ea2848efa2bd43670e793360d9920d872cde67b843678729e9289fa41630087b20c8936e0e8a3122778be224493660d99ee23c58dba468a43a7b193498c4d1de8a1df4a4cb627f3b18ebe4df61df2fb8a49872c2ca90961230ada1ca7ab606b244801a00f9ef290e8e0e0a74e2f3938e2d7f8ced65fd5c37383a8015fdc33287757d32faa44d5f2c7ee94d46638d9a436193866270d4493124a7015efce4e0b88e2d5eecf22357579f2ed8b6149ec38a57252730e394a93fcc56a78e4f53325a5c1294c8727de97ea49c927a5e797ba78ba35a2ad8f963fc885e21a887221e8f525fba4c67f8951e0ad8b7a1d08a515eed27a5e7887221e88025fb92765f7527349c88725ee527b49c887249e8bee80f9ece5ef527b21c927a5f99ee65f7527b21c97ca49e97e55f2cad25e7887a21c8ff249c97ee3b18c062f594065ee97e65f28fc63088ab60c887c28e397d22779116402839a0d5951e5fcc2667a7577330089de445a7e549cc87221e97ee5dc979e3fc88725fc94065fd97e63e692715fdcf967b39e923088bee5fa8a9e0c897ca0e6951e0b29eca0c48dba02ba27d5fccff221a8f5221c927221c8ff2501979e7ab977220097f249d97e55fcd1a27b68fc67b38c222fb8a9e82c97ca0e68dba81a951d5dcd77221c97dd5dcd79e3fc887221ea35a7b99f7a3e5a12250397f25fd8b725dc839a549577321a887221e978a38e82ca0c282965dc8be693b61235e7a35a3e58ff221c94067f8839a5475fe33fc886a3d4887220082ca0c28296a0597655e7c85e21c97953fecb663fe9b794a2d28a4f557876a6977707e9a6d592c1268c48f894a7c2aa002a3a14a4c95a24889de9869fe2297528b0e694e54a0c6ba939527f3e6a28549dcf9a8358dd2848526b0a5830942dc2967a74ff349d8ef249a886a21c887a9b48ff24b482b65fb97e65f48c0638f9ee63f197de8ac8c1e2b48b6e09c97ba5f2a0ba6de4ff39b492763bc926a217886a21c887a4b48b7a20082b61d08e3a294a35a3fc4b473008b45294cbe63e588ea5e597ee365a5025f49eae1f0832230191a24699d4268f8a524424ff35fb92ee5f74b472a8895a2b48bd22488ff24408b4643290b6438a7d949ede925fa527721c92737de97e949ac872547928a0b2830a099926a7ef9282217887221e9ffe49da6d27d29f7a49c927d49ad2822bb82ca4a2926a0c28312035a82200f82a949ad282217886a21c887a49a97765e8979a5d78b6a1ca9f867de979d49ad28221a887221e880249a978a5e0975a09f85a67de978549ad28a49a88724a4927949ad28a21c929e49a92794bbcf9a592529f8b992814a2c8724a252830b29fbe21e887221a82ca4a7a6d20c480c249e8c4a317928225c9e027b98e654a7d2867b9a59949ec2ca0c2a0de0b2831285d830a217a81e9cc9ffe0858c2223a857d49ccbda2b48c0249c929e49e92ee0c8a73d8bee2fa0f9682b2eb9ecda09ccae3a968239cd8b3da07e736837a025894c49a89484a9a06c2ca85d68170c88ec61ee9d59a04d1aa438a191a03c0420709f4d6f0c2a66f0679f09b8bda9e7680b10b9cd9a01c8969c168030a58b199ffe75e188a76d9fec8a29fdc1ae9b35eb70a59eb5274cb5627467f338391459fbcfc624167eb0558355)))) (q (q (q (ReplayFast.packedGroup 6 0x158422109856a12a40471c79d0a0ed82662c280462439d391b7dd0a1b79c716d8c3920458ee26d896623b88eb22ea8c1a9ae8f9659a8b6a7b55b63551871e3b88eda18c880204587ca3b288ba1ff8bc62ea837a0b282a69ae8e227049d09551c3922008ee25909b5a0e795456d6cbc682741930e496c9045db5a0e48eca5b2407f0e794dd011c71e74d9b627429bb620586020a7804601880566c59aae04581e601f81916d6cee23b28bc67159b5a0de82ca0e795716d6cbaa6d65c573b88eda2f1a15e18c8eca1f188ba1ff8baa71585fe3068f6e0de82ca0e79555715cbc68578eca2ea839e715955672ec2ca3069c7f3db8379715cbaa2019d1e6d6cf6e3064557155853e6d6a71272e5c07422909d700c87e7bd47b71c787b66fec5fe7425bf70a9a0ed3a6cebe0c8a65a1dd4ae72b98ade3a65beb205881e5fb5be365f997a3e699756f2c9ba84057bf3e897bd6e2e5ca3c886d16e0c47e8f95b4b08c822a1435ab308c8c156a8cba23065a97599883e5835a934559e167ca55e31d787365784d8f30a8c2e36341cf00a803607359c32d99f9d628da025efcf9e67f513b321851529fcb4a29f8bc9342cfa689c467744e86763429b8619f9bcd197c65e9df9d155dec2d21c45367509838e58d53574d598714d7c02200b81cd4d5d8363e998751a2cb561c4465f197868919dd13a342866e19d9b894d4cbee2fca3b11e2c78e1e252fb09682a13a7c332882417b99a817a4be4943250a1be3a751f3374a60d203c80e5de4b873e98b85165cbd647c445b16584594cdcbe64d54dc32f48dc14cbc2d26284fcf2db8fcd4c5cfb27a952e3086a3514b4cf9a84547871608785381e4320be4bb376982f92a0cbb22a04147051a231359cbf6381418735981853a4cb723a452ab69aa219484c5e693344139eb8411483e4a699e435f2da835d481c8869795203300a5bd034c00a03451f738da48547ccb6a91b4e8f2dc8e8d47bcb7a856511f3e69d99412cfa67e34f7b2f4a0f1316cbd68894c5310980a27914c4732c848a935a3fd30dce4a32c8ea924fc8aa29488b5164c592412445b3dea7b5113dc321139bf9114c39a52644432fd893d10fdf5e2b3443b10e843e773846e11a9a9110fc43a6a29c5611c9c7910ec43a114843e1109ab1114c43a6a5844e736443b10e844a1119aa110ac45210a9c0610e844a703445330d845a11484627184c376fe9bf611b9c0110ac42a10da8092c6cbca2d483792b8cdd667049c74f9839a541495f0b8a16d246cc3281e438736183851f7c2aa01082ce818433f7fa82490bec2fa0cf8ae10d9c3ce78743632da8ad2300895a9f0433f0d882fb0cf92ea48d9eba44792364b883322468e6a00d802a0be83668b1885e8bc81d21f7895e484839a47b495f4db92d24d2920e1d090ed1f7c91290e93162c643670be83664b892010bec3664cd911e48d92e24cb8b5e0cc891a39a89c6823a3427cda42e4c1833239a801a316803e30d885e4aa8e1a0a8895e1f782fa75a91f61ca91f10bec7de75a82fa6fa495f39aa5961f5895e6d29be20d39d8d0d9d11e4b8935248d833224683664d788ba39a8fca244801a316803e30da35a0a892063869d650d9d2364cb8b5e0cc8c52311889286a8366364535f3e98fa24df532f48d9f764cb53531d8873647d532f4478e6a96652070e792054b8d2364478e6a0b2932e4b89236717932f0cf92e94c9ce3a0ad91012c4df2a1b08b114aac85e4b593262c647df316803e18d92aa3b587de1e653271f5a2a94c5c7d624493262c486b24c587914c9e31a4c5c56623d4b1b244801a00f829e9698b194b8deba96652d72fe9fe14b3cd722098f5d46ed1ba7cd525f84f91bb2d79f751c2cdd23e98e361c291310d1e19243690ca2f889de30089226359ec60d18a15447d11e46e9235470c7ce7b851bb0d88ae30e49305246c91a2b88bf290651872f587ca872511f461925e0e8833e470911e0e791b9461d25e47791860cf92ea91e839a4835187472833e4b8911e461525f4d7925e0cf92ce4b5931e2ab92e14b5e2c64db52cf7d2833e4cd8c523118f4a362932e4b3a08e4ba52cf4b5a42a4a392ce4ba52d72a792d54b3de925ef92ce2b292d72cf93054b3d2d6244884a4c9a30a3ac8eb65fd93162fa885e4d48922765525f4d7833e4cd8c5231193663d28d8a5ef92ea823a42a4b5928e4b3a81a6e0872e4975b8300a8c465ef8426a069b8249753670cf936e4ba93664d75b830fb9c7d4d9e08e4d950bb42ea6190d9c4b62238ee22468c5a2b8803e2f2a6160d94ce73918ce5643c5e296b5367391a3427cd53571f3a74548ec3328bc511f00d802a8468fe6074436718d87a50cfc3660cf935d245c9de876433f24583664cd833e447920e7de93663e6936e8b1838a48d511f3e59f7a8d68c1a3088bee48e8a9e4d9934a4cb9236277838e87693564c9433f24583664cd8c020c8833e7de93665f48ebe2f9934a6438ad29b1a0b209991827a59efe445954e2779eae) (ReplayFast.packedGroup 6 0x3b887a531ce6b61c4404f31c804e3f88d4d68fc2ca912a46227aa6f20745a3b1f187b26065a370a992fa1b257032d3a21d5bec746542c5b22384e9f90e9f62451492b2248e9d013cc72013892953dc13a07447331cc94f678995091ccc7325be87425c847331cc9e265c04bff2ff8a4560ccbf2924582f320848e33e514b2d88096452582b3859f2d06dcaba06d58275b1838a57057ff8c782a524ce43a24e89322b3565f56d838a5ae55833eea451069ceda3b78d82069541b0e3939d4d5c38a5b153277359c4e1929d2d3d9c72a7514f433d9963118ed6320e295350b9ceda3b88e5e3248f4232f841e00882e618e51978b1804544ec82e1e54fdf325a70d3dfc14e96a4f670e2838e4e34bc70e693b5252c39a4f2480f0aca1751dbdfee82c45572eaa53a011454770e864e7084423277a65a1e540478d88eca3b887fe15584221f083222f980462f18eb22ea85461db983a54c838a0e68b7a589941a857a48278297fe60b982638e82b61d08c022569a3e4c9a57643a89de7f3982a99b98311dbc5463b28ee21ff855610887c20118eda2f18baa44e8f7e1db880e36e9b9e7828fde90ea35a78ba66e01c894a3d98aba704513b151855610887c20118eda3b28ee22eaa55e3f7476f1518eca3b887fe15584221f080463b68baa3df876e3f78f6e8d682a53dfc5fe3df9d0a1ca95891dbc54615584221f080463b68eca3b88bc62ea880e3f782a61dba3593f7de565978f6b09f826e560476f1518bb60a982663b28ee21ff855610887c23b68ede2ea8f9615a814e1db9f4a78298aa3f784ce175851a9a68d5d2edc00e843480f1b7a15e552839a50d46df8f0839a0e394c5151ceca3b887fe15584221f083222f980463b68bc63ac8bb62ea91964d59e56099a55e8d68f963da8f663dba09e151880e3759fda15a9182053876e42287761de85fe44e838e1b7964544ee76a50d4fdf732913a387476f12b9a361db8fde75e5a377498fdf387a4ba44e480f5a1871b0e39471151e35a3e58c16795a55e09987c20c89f4a7828aba1c698aa3f79a3a7479a367489a4a1de84ae151880e693a5da6c15a4f12b814e1758505692cbe6425908a406911a46083563c38a066544fdf3f785fe092964562ae4ba956471b0b4a6b61c653574658eca3b887fe15584221f080466e78e226939a4a1f083222f98bc63ac8baa3068f963dba2fe8279182464911643e935665a968609f8b060e3856a28094727d299554d5e00a59f838e0cf9491465c0462f18baa60e8c1a3dba09e589838e0cf94193f7d83a17f98a5108cee2011842263b4f7f1c99bf9000cfde00042771d682763779bbd1f2c7ca7d9474b1f2a005155cbc61d29c566d9874a71582ca2f19c7e4d580463b28ee263d87ba1ff874a71582ca6d88eda3b78bb693f863262a85fe7489b5a3df88a25ec85564659c6d6d6dc566d68749715cbaa3068eca0119c561088baa3ec99820cf9cbb0e39475715ceca2eaa53a5a2560331f8c7a7ca474b72e9b623ee8f421d29c564d58eca2eaa6ba9ba82a638896021d68726638560309b838a5809bbd72ec74a71580463b2838a5a2474b71593560118eca3b8a2c61ff98f61ee8eca3b898f63b68bc6857863262a874a6fe5c576d893560118eca5639c568b194dd715ceca3b895721ee8eb22ea8fba3d0955676ea6ba5735c1330a8bb62eaa31e7ca8022094893287a5b633da9ea1597ce221ff9b9e6f353573b2804660f84233ee9ea1045c012041404701184223b28ee260787b222e87fe2ea965e9ae8eca2f1a15e602987e1cd8ee2607880622e9356045442310880462f18baa0e48c1a3dba09e58c44236d88ee201187ce3b288ba1ff9c123e9a6120458422201839e54b44233b880466d88eca22e87fe1f39c123e9a61239a811697f8eda18c8ede2f184225fe5c132eaa6ba011839e54e5b632f1a15e597c0460e49631465de72314504b391a1ba1f2cc7a3aa41176d89d35011ceca3b888ba1ff8116011a3625978ee23b68bc685786321f28baa4129cba22e9db2742839e55b85fe554504b1f28be63ac8fa61d3904a46590aa23885ae2329b633db9d49597c04604587ca3b28ee222e87fe597874e2ea8c1a3db9d35597e362551c3925b14c9b0fb9c71243dfb60c140470e48bc6011a15e2438b0b0e794d5243c0463b88eda243a55e7a5490f01186df2009e8915acbe60c89ec282c45674509f29011c80204587ca3b28ee222e87fe3b68632011a00e5534423200a6de2329d0a1db9cbe108837e159a711108c39e52f40472eaa6ba01143b73eca359011db62551871e0e48ee23b6863204587ca3b288ba1ff8bb62ea9e560119f2a24483b68cfa31e1b7865e0948c9a79c9cf50edcbaa7ca89121c788021f28ee21b79d460ef8dd69c19669011cbaa3b28eda6d89e5655183923b8863204587ca22e87fe2f18eb236ea1c2387a4ba31e804659a8be63e9904a46391263a18b725979e0a0e893bd011c802827871e20086de0b5829e011800a)) (q (ReplayFast.packedGroup 6 0x35c884a29a53639ba9e2e2ae8a9e8d68f9699ba3be98a975e2fa876a782a3be9baa35a3e59e2e6498bb24d857fb30ea5ba3a753635719a0666a93624238b72553a4a69cd974e5b28cda968575f68199aa67299e638d8ec6423895a277954e2968d725fa98be0e296c9581e5169a68e9d2d2c85e23d4a7f0278b4a2f28a7e5814db35fe975d18bc63618ba22e36c9f69323c42a10e805a32357ff0f183ba0fd57fb1f387b260757bb10d9c715d7d8121f0983d5d6cda2399572773185326d44f3b3b587a12f4cbd26704ecf2fe8ece37d8f3936dcc02973452f14b9c51184cade184462b3178e56010862a36d571b005803a0aa4c4731187115bde6fe90f56e309f8bda9b6a0095b7c1362f2556709f826e55955db0709df10fec2d27a183fa85b8716096a07156fc39a50b54e720d884e58853df09f826e56f53d74f5975e20d97594f5c83e21297f94ebc27254b45476ec85466e3532f003a3694a2c86a2414f7b2778f79494cc2a831524f2eda6d68ab520316d97e945fccb28f9a0953c6c86e4cb4d3b0c282c648f4c93212954d271c2d28198616952479f39782e21c5859363185920e0479b0a583151a6de728f9467f3639e3e025cd963639d7100ac67e8b1809617b85e600a89c691e9f7a5c3975234e974d00ac86a7f1a7ae271801b9c1802a00682fa815863318c8c1519fc5ee179869a4f9409717b85e64f985e602586990b9e35a0aa409702588ee17485ee179a35a0b98c2230682ca2eb830a0dd83124a7805602186332ad81050b9c5e617b89c5025c5ee179863202582e65779e7e79794e90b9c5e602585ee0e393d9025c63202588f23e585d217b85e60b98fc69328fc25d2867e1a6c38e57c467f4eb93d64fb93f22f987d2375a76519dceb639ea4710b9c09623c863217485ee17982d679f83327ae82e619f84d219d97fe2fa82a519fc7928b4879d0b9deba0cc9e7e0b5a3b624a87921e684d23c6867e5c982e519fd28a539839a5ee463302585d217b85e65bc867e1a694fe3248632825870669d8c2a6e046333f18fc218c4c9320e831681c805a69da2fa30a8c328f98c9120ec06e9578c320f9469b17985d202596f219f83ba0b5895e18b85d217b85e61a6928a4a3a7051a6c8f217b85e620e93e21a693dd20ec83a45f869b20b869945fd24e0e6a70653b483b494839a9c194f11a6c5fe1ee9d1d19fc5e6174809619f869a20e895e3ee971a6c196dd1a6d6e21a6895e20ecfba6d8469b3ee971919fc09623c85d217982ea3f1974a19f82d6257862e1a696f61ca9c2a1959d0d1a6c7ba0ba467f23c85e60ba85ee3f087d2198d50257d42eb74d9c3e0b9867e19e9d7a7949bc50b9dd3670f864a747409717485ee17985ae23f87da13987f602582ea25786620b99b621a69752480974d0b9c2e6799469b7359c4e4c9867e19e9da27949bd5198d3da0e395dd0bad6f28d68e220ba86331a697490bae35a0b5975618b82a6198409723f87f617485e60ba80965b942eb393a35a91f87ca45f409717985ee17488fe1f6883a5d184e60258b5e3908632576a35a30882ea2715197577838a53a42eb465830a0c480560aa80220418ab636582e9576e82a0de409717985ee57680955bbcba295455db5d589c52a5c322426409717985ee17488fe1f687f620e9746139a35a3089ece2e88eaa3a88c7a38a8c423138cfa8e489aa02582c627140975d1862e46580962a582eb5bca3d66a04097308a35a7b781d62ad95da0aa809686c82e9576cc227b38a769f251974fc838e57e483b5d191965c68e4e257883a0b98f85257c2d60b88382257a46a78e51975b891965b7a6c24a2519720d88325bb95da4659f556d8c83a8f15b5b57e838a5445b0720d96ed5c6d71a20f882e5c2571b5bd884a5c657bb4f7884a4fc5757925a09d5d1ce461558f855c9c7d25d355030e393ed53fd50253f94b1540c38e53f9385539d4e653b884a54454ff0e2839a4eb526353f892254045db14685062428c8634897b90f6c5da0f6446b498845e11a9c0d498dcda1159c31495c1825bf52033e6974934ecf4a0b2a0560c28d3a00a82fa966a6d22cf8ab68fa4d3b0b2830a099926a0c887c22f98d3a480a70649892563e6a6c5480cbe61f0832234e82ca49a8ef22009202460974a3e69e2a82c52037bfa0d65d24d3b0b2830a8158eb63d28b3e3f19ece2a78ba62ea8bae2fba09e0dd8fe221c8086088a3ea2708ab69ed8eaa3ab94f69e58e4a36e9f1e34e8d3e3c497325ce918235c920157bc72a7e14a8f7e89ce11a6d6f21a6971657d97068b982be1ca974641783922fa975694e97251a6d70e5538dd68bd872a17f869a57ba0a68bd872a37585fe1a695ee2fa83222f987be423909a57e880694e95e92a2ca8a2a38d6205d9dca3d84daf18ca6ee36b8ea14a7e71e4a75a4f92980ee85d85f285f82ce0b18f3e8944fab2f7911d04dcbba8b6813204d82353cfc06e9ba8fba0aa86b62424ecb3b28faa3cf5a4b0b283053f8ca528274d4f) (ReplayFast.packedGroup 6 0x4d8bca27c8132878470321a8195138d14618e828a17c9e2e2aea6ea2faa66e98a8e9e30a8c2e3628c3a30c9f2a01c9ee61278cfe2eca3be2b78e661a3843255397325d4974e5ce972a3ada0aa5b9819a168823616a81461e284e28e1463b17ca66e98a8e9e30c8c2a7b9849e33f84ca9ba8ade18e8e661a3843a5bc463b17c8bea99ba62a3a7a69a30c8c2e30a9f2a45180727b9849e33f846a1329e2e2aea6ea8ef8ade0a7a6d649380227c38eee1f6a316107843246545f378b8aba9ba8bea99ba62a3a78c2a30b8c3a30c9f2a4518072127846a2eca3be7b9a38a04289a6780801e0088e6627c91528c78ade9d8a5628de449f2faa6ea2ec9e2e2aea66e7b9a62a2b785f2962863a1c987021d491463a7828a30a8c2e30c960212aa302127a762884a69a267c7ee8e6449f17c849e9c38b42170832e8b347531c98e167678d551c0e62a2faa66e18e87267b985f278b9ef290e86be355822a17646ff1bf87029ad47274558b1118ee62a2fa9ee617c846a78b8aba99ba3be2b79b622c9a54e1d4872698aa66e2fa84ca17c9ee68ef9b622c9a58a11aa6ea2ec915218e472798aa66e2fa85f27b9a3be6d88b26953846a9ba9e2e2ae8ade1c9849e2678b42094829d2d0e6b679c8e65267cbea2c9a54e2b78c323138e9e262e1b6493472778ba62a99b8bea17c9ee68ef9b622c9a54e11a8aba2b787251d4c4aa1c9d1566a098a911ae66e8ef9ee698a90126d8875298a8bea99b901269da35a78ba6ea2ec9ee68ef97fa9cd9b621328aba2a78f9661e985261796f261d987258c9846277895a3368eb62dc9b065d985e211aa39d132e6ea8d68f9699ba3be7b9a62a19093626d884ca66b9a0237587d21c997521d58cda74f876e257c7da64a47271c9a62a7b9a3be99b86426d8875317ca4a685d80ee1d482ce12a84a69b298a91c9d3622faa66e9ba84ca6738bde7b99a023759e2e2ae99ea98a99ae2568b728ef86426d88a9e8d68f96572875a1c9975217c8b2695382662678b422579182464918e43590024348e920bf898a9f5495f9ba84ca8d68f9678b8a9e98a99ae2ae99ea7b99a024d88dd657287265d4a66e6738bde1909fd6257499f9ba84ca8d68f9678b8a9e98a99ae2ae99ea7b99a024d88dd657287265d4875a99b99ce2f78b721909ff6257da9264a47272dc8cda8a480be267916d132c726132829299f44cb98a8bea99b86421c99ee6132a35a3e59e2e2a78aba67899a625693623ada6ea2eca3be5fea7365b19b065f9875269d9b62178974a10a99c62778ade95382861f7819a007895e8e2a59e9ad886638c8a5a35892a9257c15e08d4753178a62a7b9a3be99b8bea6d897fa9ba8bb285d80ee0b18b26260815e5d747277b98bea132a62a8efa66e1909b62570895e1c98752553974a17c8b26953a6d67c39355257dee62faa62a13299a6570a66e6719e2e2ae99e24d88eb68ef86426d897fa9ba8bb21f4982625785f22c98196294886a82a954d2c9e346852495f2fa9ee699b84ca98a99a678ba3be190960669d974a02f895e6ab822a08c8519257e62a2faa66e69d9ee68ef9b625fea6ea2eca35a2b788f223a842a8b2a5527ae895d132d36298a9e2e2ae84ca2c999962dc927e84795a949fe4a657b954d2c9d36298aa66e8d68f9678ba6ea2ec9ee68ef86425fe84ca6d98bde38d8eb66d88a9e277927e2c98b722968d6235c9b8e6ec527f4d8a62a132927e25695ee553a4a6847959549fe62a99ba35a3e59e2e7b9a3be19093621329b662778bde17c8e363758eb66d88a9e2968d6235c9b8e49fa21620091627b6a1d23c25b8f17c875a1ca954e929951e219a20e088a0ad6d9d98e2dc9f861d6872a567a4a655344cb4d8a62a7b9a3be99b86425fea6ea2ec9e2e2aea35a1329b8e6d9998d6e3e62a8d69e2e99b8aba9ba8bb27b9a3be19097fa4d884ca6e39b666655b8f4d88bde98aa35a78ba66e2aea6ea2ec9ee68ef86425fe84ca2779b8e6eccdd63ad8c063e587d27e1a11e7a08b1e5659192446a7360c796916e3db8e4d88bde98aa35a78ba66e2aea6ea2ec9ee68ef86425fe84ca38d8dd63ad8f962dc8cda49f866620087aa8aa5b8f98aa35a78ba66e2aea6ea2ec9ee68ef86425fe9362132972a6d9cb727e144cb38d8dd63ad8a9e3e5875a1d5872a5cc973a541972a55389de9cd82d2825a06225695f208c82222969b068968d625b9970e21984c96d8cbea87196023a75b07214818e5bf53638ef9ee64d899fd6a4c5f27b9a3be99b9a922faa62a5819e2e2ae8ade1f6850a051878a23d5a9378b8aba2faa62a2b791568d198aa7bc9a8390e8c4e369924d69de3466a4a4e67cb575f85da17e0b182921f753638ef9e2e2ae99e69ba9a068d68f962a7a62a66aa66e6728e364d899265d796ca0e295c669d8d7281097e969dc9de2568b7238d8c068648a5a4378b8e449910a3a399c30aca1765d3575f99ba3be6729e2e2ae99e6277a62a66a895a9ba9a068d68f967aea08e48e954e5fa8176))) (q (q (ReplayFast.packedGroup 6 0x1579e9682580560aaa6fe188870679c87be1f6a4b11efe04202045e32a391a1020df7a64583224d2934217180820b289c666f8be267c87c23afa2c611a99f6553883638f85e23e58dbe3068c225d59e9e81594922eb8a9e294826602b81560dd835605d8aa9178d34a4d0846a553a2c667d83220b28be24239eae61a91a27ff900e0c29492099a7e906ac0d699c40834549f7a17190563d2927e27199be5ae99f294089ca02081aa2cfa752172caba31941ab5f796ba64599f21f088423d2a5024d2934249f8be267b8ab24d587be38da25a2ae91a23c08c167e89eda17b87ee2e98bae1dd8f0e23d81aa12b8d3e22d85123498af1020d99e64599f23d2a5020788c0666f8be222e85e24d18fc62cfa7522428aba55399da0af89de1fb986a36b905e80a808217f8722425903a446905a1729a294d1d9f21f088423d28be267b8ab238da0b689691a24698f027e89eda44987763c384ae34f98021fb8866142954e0f399065d050830f3920d415d152415908267d533f0afa131420c5c65ae97de30289ca9a9a53a3ee9a4e66799ee2e88c2292b974233f8b729548aba5538cda0fb8b3267682be38e9a264205057415915328b9491415d9f617895812b6cbbe2f08ad93f8c00a41545c73f895b627185c659791523f18f960cca2ce8b18bb29b4885e76f8b5a7ae9f7a66f99f24d099f65f7954e67b8eb606587422128b7a319a0320378cce8af51532179dbe48e8c220dcc2260dc478b67d878a67645c77de85c5418c872072a4991e2cd725f745c7171965e41895ba646a2c61e2835a3e589c666f91527b38bae8509f0e634a2c667ea6d28aca2ce67799a282a97e1418d65e17189c666f95b6645a14236fcebe8b18ab27b38bae7c38f969b4a2b28b38c6667d45c756d965e27185c667c99be53ea1423ad9ece2eb9f0e3f1a6d28aca2ce319d54e676999e82a97dd171d65e4d899f253ea1428b1a6d264581e23ad8c0627199be2f888ba0c887c24cf934667b954e93199da847a01e0ad87427ab9db620d89de61a8c6646891a636f9fa27b6910e41f87763c386ea3508c9e17b87ee3f49a2e418852217154fb8b199f54d8d65e8b189c666f886a7f1839a524a6d262f9e0a67c99f664593573ad99ee67697de6678e364aac83e83d4d1b391a3aa346527f0c78322598526301892f9495c3ce031a689271c9c63e59f5d454d6c28b18ab32ac99f12ffc9da2ff4ab367b8f9a67d49c72ac89c6498a47a5ae4fe3524839a56d49c77d2a0e5157c55e2714ab32ac9915271c7d621589c52acd1522fb92627d29f7a5248c161e2a03e4d0934a67d8a9e2ac999e676895a0e396ba0b2846a553883649590d28e98fe1498d5b67d2a141467c6ce14482669a8519721a88f5454cbee94e430f21d830d434ca529b3501321aa7ae11a50033f189091ebc8061eb85fe40088e13dfcd3e3df500370187713eace7e9059ffd37ec2d607083812c9d86a4d0934a7ff4b139cc823528bc38e5ae49a73158041262c0f2873479742287951efe23a38d99ed1e2cec63af99f91d4de9694ca75d1c0c87e176468f2eea6b51a2cd1614346871f187ce61b45f321585db0b49ef69ff458b07282f9132ca2e14644bf21083263b187be756449f0cc889284f9702777446b82591520159e950dbd26253e41371629e39004e62a2faa66e127801204ac72669d401317b801102ac4366a2401398a9ee62faa66e8ef813602a800e76aa30608d80120428bea1f687ee581a51a143857613340132fa80aa76aa306004813698a849e132a66e8ef810a8d688ea9baa3be7b987da1fb91361c185f1042c506146a69a94a40ab04da62a7b9a66e8efa54e02a8c3a0f08c5696e8d5e1af850902ae62a99ba54e04d9ee6127846a9baa3be78b80aa04a822a8e2810a0249e025d6a55694886be146412b02aa62a99ba54e04d9ee62fa849e33f846a1329e2e2aea6ea8ef8ade17c8dfa38586be1a188f61a3843212fa3b23579e3234885da04aa2da0db85a21a2468f9548b4221c80a28a744bf98aa66e95381367b9a3be9ba84ca12780aa17c86be23d868637e8cfe2b7850a12fa55210c868912fe66e78b8aba051a6ea8ef8bea2b784be21c8eee5b7468b1279e2e2aea6ea99ba3be98a893e55397325d4974e5ce972a940a0a91a1e62a99b8bea78b8aba11a849e04d80aa1f6a54e9618dba7b98cfe9baa3be2b7868623da552200885e10c863a1428d3e6d697325d38faa5d2463b051878917cccfe2b7a1c2955868e10c96f102ae62a99ba54e04d846a2fa9e2e2aea3be7b98ade17c80aa946898902ae6ea2ec85f218ea62a99ba54e04d9e2e2ae8ade0a286b21af88f61bf85da086815e2bc91661a280a918ee62a99ba54e04d9ee6127846a8ef9e2e2b7822a042919e3958e1e1af85d917cde2e2aea6ea2fa8c2e04d8e1630ca62a99ba54e11aa3be2b7924e3bb84e3215a51104dcbea9ba8bb278b8aba99ba3be98a8ade4519f2a3a7807230b8c3a17c863a138a7629588702) (ReplayFast.packedGroup 6 0xc88812535959e9b496be56a954e5b0cdb64688f15281ca064cd56bf9b498be56a9f4a547959e546e3ba28ecdb64684a0b01189d30e795c9176c92266b455b2259f0913dcea27938ea913cc0462f68aee0e489d213c8e4e7ae82d27a5a4a61769fbe099880221f96ca1f396ce3e7926658c96921858b661c4891645fa06d13cc9d20e4855a28e9a065b29f4a2ec88ba9b4a0cea068d968fb8d3655399ca5d397ea67998760fb85b235c87c67259c6613c84f60899aee7298a0a72850a37a396f928ec55a0e4a08e5b2455b2748bb20e487ce4288f9e156951a57b954e58395f26fa8a3957bd54e461908258c551b3e787ce0e4951a553922e57c91863c5881e1cb963246891b20989eda42a93362388d3e16b84b61f885120578af27eda4d9546c39203b85de9c6954e46187be58c455b3ad8f9e7d28bb222ea6d2823a0ce79fa81a05d880234d92665bc985e55397660fb8d728ee85b215652673e787ce2f68de69aca24134de81a7ffa05a8158c3a0ee83c2315821e34d8d5e14350a3274839254696ce1f39f4a2ec8bda22ea6d28339e7ea0681768fb8802499954e67397525fb987a67a871e0fb827e37989de62390a25be8f96308a2b22a7a10666b50a342790a241d9dee5df5267a069ffe816a05630e8c4a0ee92660878cfa10a551b0e494d382396cd274c3920e789d2466deba53549d30e4839e5719f4a1f395ca3e794d69b4a08e53489d255395065478a3b3c5872e46649d33ad8bda553951e56795aa470a0aa36e95962b28a3a03d89d1534c8262079519331d15a0b486160988712010a3e61308cc65e787a1245e28e2bf48df39382d295b870d011c0460e8949a57b839201188de2aa96c5237c0460e496c622e804624596be68e95ee7dc98721ff8aee38882ca0c281125348f9664888de3088c1a2eb83760899cce73e85fe7ea54d301196be57ba7fa53489167dc98722f68aee64883225538f0270799fd598c3229e2491701195ee2459546231e41e0b48e5e231889e9c1565f5f985b25d249177dc96be245804659749175988f9657b80467d2a7223068c228ac8bae2a78ef65b1992267f99c667889166694ef70b29f45284cef6284566357b80460e496621f396c271796d1598d54e0e88046526839259895ee0119f4a420974a1cb96c667f97e66719c5e9b4881616c992267888e20c88ebe36d90a15b0c7b21f3992d5afd5ee0119c5e551566357b8046551a7fa597c3a252654d353498922059799038c28e0385607388899957bc046576c39e57055bb0e893a1560ddee6de54fb0b89fc1534c80a2019781532ce5e2279d290e1c8a20e182d60be95d90e1c8a20e181ca2d78381506cca68cd9e3d152db561529cad4d8c8920cc87a5412c05219681712efc0220b1a1e90f9c3e614346b3142a5b214440472ef83a24d58fb239188ba1ac80463e08d624b29f4a9c8a2b20e496325a896ae5a48f6709f98d51acd35622e86b24b24e5b3108e59360cfb2412498b36182fa36046b33918fb23aa904a86e8c2230693168ac8aba2ea8bae3e09e9a2628cfa82583160c48f661ac86c2163849a17788a677f87a14d5cfb239182ca9dc8c223068ba22d889aa84a53431c793414d1c8064d1459f12b859d4d2c8a237e534720597954d0c72e5bc52871ec87ce649527f22e87c636c52572ee8375454cbae0dd4bbf2ef91230e7911b0e8939d425c39e0e893a5417d41a535505b0e494d5415c3924e04bbf2ef8aae7a48fb29b4a2b23078c229ae8a9e2eaa17a358839e55a95aa56595c65678ebe0d1503b6d284993d9c6be86e4e5b3138d912efcbbe0e78fb230783925334e031ec87ce55c4dbf1f187ce58e4c67380a1b92efc392391839e3ec8c228aca1ba3aa8aba5328dba3338dc253441b73ec8d8606d8bbe85e4b4f2289755299e1f20718041260c80a209991d172c082172996626097de2998b4e4a199ee65999f63e88e365f79f4a9b499be676878a4b391aa438a1926679e0a8ac8bf23f24b4f67b99664a182ca7dd99167dc99f2202934a4d08aaa5538b867ff98692aac89e7f1a15e631a6ce7828bba78d9d55299d9660e496b9260d9ee02099661728a665ae8fe6645898267d8fa291d91a644992860b298be06ba81a55383765d08bae6419e0a667498302099661728a6626096b9299c0829ab4a2f0608a65260e7fa4a140c70f3a17e03b80c699d828226049c752498be5af49832bc89811efc4b617782621f8925517cca7a805449f0cc8ed62fc8fae2249cfe1279dde2d38e5a8dc9121172c082659839e56d45c76e28509020df7a67c85c602087be7aa85f291e8fc62cf96ba67d8eb60e3949264385c627199be27285c917cc7be17185f202047bf1ef8a2e67c8e2202087da67b986a3c0954e1f48f6528bcaaa5248082171a47a28b4ab30f397ca8d285092aac7be2aa85c602089ca17b99ee67c87d62ac88f62168802420974267d999e5538eb62dc8cda1cfa0312aac0822a3c7da93247bf17180820b48856)) (q (ReplayFast.packedGroup 6 0x4e795c69b49f4a98a8eb656a959e419959506edeba2faa6ba81a9e92823888a927a08a46d93a64e493aa0b582de06e8be647089fe36ea31d208c5ea20859170c88ebe1eb45df06b88a2177837e2eba2c9643cbea2b79e0a978a6b5634e4a657c4a972f98a95633cbea451a31e8c882521c458ab14486ba14357935e499f14d4cfb2391a3aa4d449bf38382967ad9c360c5a07226f588f2a8a1055e0dfa655349832609781618c2ca2faa09278b90b62b78e4e38b8e7e7a5a096780828646189ae9ad9aca9cb87115fbc2ca38b8e7ea0157e3422a029064ce4e0b888967e68e0e064829a45157933e799f55e0c8125e456c39c79dc556ecbe647049ff38389fd4aed15614349bf26f8ea54adce4a7cf8ee683f527f38090b649f5267383a0125809dc1419cd72a04a3b9349cade9a69e31269c2ca7c183323b596c29ca8bca26989f11cbce7e905a061166c3be0f08599064c2e206441a3608a0b26214193393872d011c1a23e581920119f6e628482b0e795b9068c1920e8949a0e481925b19f4a5fb819220a81a25e6a6d264897e6671976a67841a362a882a06886420e897ee06480462bb8d2641991e24799456423a80651050672ec988d20ac3a2064949a06897ee06498aa4ad882a499827e0e496c69b49f4a67f8bf278299c65f999e241999a54add8aa3f98d270649545068c3920e8839e5fb819206894264ae92b658d953a7d297e29b48d26618576b0c88ec65464d275da8d7261582ca0c28266635a05a61241a30e88192633949a06497ee634979a3498bf262a8c160e4804678296c62ec88baa06974a5978cfe068a0967ff82320ef83ba10a41a3a0688aa83382d60688222089a3ee5e083ba6a758d30e88192526839206496c63498bf262a8c162ae9f4a064922662f831a671819267897ee30181922f68ad22779922838954d349c39206496c606498d262a83a20118d254d6d15230552932d98aa24a44d2722e8fca3068bae82788aa3499359634c1920e496c662a83a2064804622e8fca3068bae4899499633d8aa06483925b1819209883a20cc935b526935a9ca978120ac80279f882962ac39e06495c15b7c7fa0b296de5e7c2ca5e7589b7bfa0d15e6c8262049799623c2ca5f8971a0c2586b098a11a0cc81a29029781600c1a25e0c2ca7c1a6d20be97815fbc1920119a015f8c2ca06b9df55e7c0e20f38ad68158a6635680ca3e294f6145578b300a1995e0dfb6010828e6924a4729186c920ac82620a96113d8c31e0c89669295ca563d8577f0a383de1b1572b5ca989a20297895cac81620197a1461c2ca87c8a664618041064de92064570329f8b615b0c1b28464c730b2a44631c832a8a65337393a7694a1ca061c451339a4806200b8171371c0568944ca309f827254d4883423954d1cbc8961c38716186840a37144f30b380c20c441930648abe0e88046064888213c96f25b088124998f9e448a50222e91d6477942250183929e893c60b29e9e9c1a05601588aa3939132468a3ba521a1f22998042740837513cc046220a5024a1819213c96c25bc83a220492663e783222f691d647794220e493c63289e9ea0193e6099954e1cb8f1646891b24039fa27b690aa0d587764cd88e205384ae34f85ae9d356f30e894a15b7c0ca7d456c30e8945144ce0960b48e4e2049fa27b69ce244c85fa36e95ef1c48ea6122917d461d2562064fab20483223ad87ce7e89eda1dd98ce4cd4ca30b2a6760c4a7a2032a80d220c1922208abf0e8949d292c3924f34a4780686c5220c4f206480460e88881173c5ce94f4883528888250891860e4954e7ae93c5220d2ca09891de47594a22f688ba2208fe684682ca7a7954e501a056099828e3c580860108a66468812604f94863659dee7b68d724cd8d3e291947e03e93e617d872e16c9cdd291cb666de8afa520891e8774a0b0b49c01281cb6279ca649253c7e20f384b67cc48af0e795c513cc19244844232fb85162928a462af894d064c0462bb84f228288ae10896be06444230649f4a2f68ad222ea6d234d9a06301992661d99ca679954e0c888123b1842127ecec60c89eae42391a26168db661948cb0b2a0560c280d65c6a0de065a73622a81ae80948af2829f4a13c80462f68aee2b487ce0e48faa3018eb622b82d27a59fbe09996be59983225a896926de90ea43f9ebe445901e4638a060d548af3ea8eb630183927d28bb22f68ad222e96c222b8ca25998322232954e5a895f23c5872e4689eda36d910e4cd96ae27e8aba75348cb0e488ba03b95ee177a71a23280c61ff56c33ad9f4a2ec88ba9b496de0c888124998d36553985e5b0985134dc2ca9b49f4a2ec9ffe8158c4a3158d36362a0ce0dd9a6a2eb9ab15b7d2e65539ffe46198153eac3922bb8faa5b396bf9b48c713eac39264a83222f696ce2ec88ba0b28faa3e58c1a2eba7dd3ead36a5539ffe201a78a61e4c730b28e4e3ea9e969d7a05a2ba825a31c4a0b13c8a0a0e795c67d283920e78eb63e7956a) (ReplayFast.packedGroup 6 0x5485f20ae833e5b242bb0e88a49054d54e1d18a7e17c804b0118e3a978a62a0e88be61f389ea0e4a35a3e59e2e2a78bea39a96a25ab9692300895a2dc804a3099ffa0a5a7863408dba414830680e86660ac91722e39105012c0460e496922dc922a48c8e3a1f38be62789632458916e45c8dd6403906a7b690c28ba8f0a3518d422e68b8e3ae91060ac82ba0b0830a099869e0d5804a2838152997898d29fc3a217c92c927ac3927d293c51d1c5f20e48b0917ce35a0118e6a22e87468d68bea2b7804639a88ba0a2c28a2c98fc90a2e35a78ba62e2b18fca17c82891e9e03e98ba6b50a2cee20cc9eba0a29f76224837e8c982de53d87a5279cbea146850a04b89350a2cbea2b78b267ae8289278d6325a48b729a549a704c8935222d45e16e97a120ac7361d3961d1edcbe67a0a0b259c45ab1cd874e50445a3168863a16a45f353e88920cc8ee22fa8ade22289e20a296c1011c04606485ca27985f278b83922fa81925b187b60b29ffa0a583063859d9e7bc47b706495d91d1dc5e3f245f38d68f960e785f206489e627a87b67dc874620a8d35236d56e54e908e574482b7dc9e2e2fa8ade3b59fe20cc8bca5709e7e3f982ca846a09204f8a6e27c8c3e3138e662d88a7e6b288da26947b7064987206489e6353874617c839e27a87b62fa82ca82497d220aa62a7c197fa81847b722e87fe573956e54ea3261ed4d4f22ea35a0648fca27983922fa8ade2c996c527ac5f255349e70e8819299b949920ac19217c83a27be882a0e493ca0b291e251091e68d68f9622e94a63f29c5e4d294567eb9915271d7e667199e297d99a5222cbea2b783323b88bca27989ea224a7925fd844283680427f9809e780a376187ce1624e428b22283322fa8ee25fda7922228fe60cc8bea2b78ee22718bca11089ea836a18a0a2861d34dda02648908e61c4c6f35ca8124b34b270cca3c9187c61e83049c78c9888e12d8d4d17cc19201185f22c983a20e489c52cdd60233c44430a684412c9cbea17c81921d182e222598be0e8882a92282d682491e247981c11d1c19255145f306480461728bea3068c160e4874606488ba2c982e23f28e5e85798c62279e020cb83822c485f12c9c1925b14b1322782e278298c678d83811d1c19201185ca06495da06495460648b162fc9f6e81d8f9630583a21d18ac652647470649a023059eba06499220649eba5e683a268e8b120c88ec62c998721d188e24279efe3d58b3667899c62f897891d1c2d21d183125d280fa9298acd2c9caba5264b137eba4a65974a2f0b489ff2258df9260cd7228b490f8c1a34614348cb277988d21fc2ca7c1890d1ebc7763df8f0d1c7cc6e8fe904637a44570b2a1a1069c1a635e41bb8d69491064c3920e8839e011819206e84561c793c62faa6ba7a488ba7d2a5e298a878255396ae5a496ca5b396a29f4960d1e0e62a7d28bea9ae9e2e2b79e9239382d2825a4a6643928608a823204a871622c8782042471f11583920e893c67a4839226f845636f9e2e2a7a35a3e58bea9ae9f4a978a62a1a1954e58c96ae5a496ca5b396a22078f1656e908e1c78be646891aa46c8dba59990ca43890aa451a43a2388292247a1fe45585ae2e284b66d2468797889be78b8e4e0b49e96825990e78087161c49aca21f8c4295744578d68f962faa6ba26f83a20e784561a1942252887ae618888251447af26f94221f18bea9ae94a250188267a4949e47591de0b2a0928d68f9678b83327aea11a5538f1656e91b236e90aa45196fa0a193e6299a7a62b3872f90e891278b8bea2b78d6698b8a229e58bca4ada8263b946870e784568d68f962faa6ba26f83a23f997ee5539422528908e51444572fa82ca9ae9e2e22e9f061cb84567d0a0cd115c2ca7c1872e7d2a81a2faa62a04aa092953a6ba2eca35a3e589be78b9e9222ea08e06b92269fd927e1ff81120c688025539342115868661d878b42399251a1e62a2fa82ca8249f4a95382668d68f9678b8be63c595ba46891b236e900e42a8e9e0d588e230e814e16b8b11115d3424da9a0664a975261ea73294085fe1eb9aaa1159c1506ec0460e496ba01183a2524839e0e481927a488ba5af93569b48d361a181ba365878a23287fe22a9d762609729232c1ba0119e9222e83a2524839e0e481925af935634d86865e4a81a79f88022c9954e67c99f65d097de4288f1506ec0460e894920e7839206493562ec9e9222e96be34da08e232419356d94d67a481ba38089fe064939e2faa6ba8d68f967a4a6d27d2a62a572956a571951e56a959e5658ebe2049065064cbea9aea06a7a488ba62f901622581924e593aa4e187fe4e388121d19d3527fc1ba27f939e8d68f962faa6ba7a4a6d27d2a62a572954e4d1956a571951e56a959e5658ebe41949ff7a481ba380a35a3e58bea9ae95ca553956a4e795c63c595ba42383227d2a62a2f991a236e953640391461c982660d585d60538fa906ee35a3e58bea9ae9e927ae81ba54795ca5539bea))))) (q (q (ReplayFast.packedGroup 5 0x658aa225689de8608be22008aaa55a951e1ec83223b1a47662f8a5a46891a646c954e4039fa244990aa1cd83561dd990604688e10aec39e2fa82ba78291190aec39e41695360ae804a4469e2e7db8a9e3e588c60118e369b4959e56595aa2568aaa547a08e62f888255a4aab4b38d727e448c70129f7257242bb0e8a66e0ae479f3989e7263341532fa9f2a3a7915631f84a1012c04606488ba012a35a3e581521e78fca231824a292caaa5b248c7064a35a22e8fca1e78bea01282d282497d205483a247a8a4a0cbc2d229f889e37e41538d6804a0e8804606488ba0e481521d3875e1e79f3a3f288c64eda4a657741530e487ce01281520e88bea06488ba1e79f3a1ff832e4b29e0a7d2a4a66d88d0274f479f0e48b0a0cbe35a0128bea2b7819222e82e20cb8fca2c491890cbc04a0b8a35a78b8ade06488ba3f2a15e2278e5e631832e0e08b6229c809e074a6461e747472f587452b9dfae65d45f33b185f114cc5328a24ad77ae986129fcaaa9d2479f227879d1f2ce4e1f2470b1c28045177cbd61774a5f2da92ed27acee24d8483b1aa8839278cc7a2b9474b2d787491abc6ae93e498f2f68fcd064ce6a064482ba068ad5062caa22e2403f00fa6f5061c18a0614807310a7551d1cfa6297469f2f5a5f117cc83675643472a88345177cfa699845ab1d0a04514cce6a58b428b2dba249012e35a3e5804622e853216a824a0a285de01296c9177c82a30995e1012d54e0a2853201285a90a2c53222e80468d68f960a285ab14c81520e89e2e2fa804683a83924f393be2018b860e793b64159ffa0a58e167bc89ea86145332fa804639a85325f482ca82485aa99ba62a7c190360a582865fe87dd16ac3a2527853242d81520e8954e01194522018b86508453301185321cd954d14cc39e57188ba8d6804639a91223f2815216a954e0e787ce78b8aba0bea62a99ba35a3e58a9e0118e6a55a9596482880614c85de228950633f8cda754453356595aa256956a201959e54785f242990de238a62614c88c917cd5962dc8bea1c991263a499063a18cce5418dba17aa01230aa70d16ac7ce054804639a88ba1ffa326742839e0c1d54e55a85fe54d42bb0e7939d054c1521d182d28d69e2e2b7804639a88ba3f2920697e9d5632e9aca0c4428b0928b09054c3a28d68f9601188ba05487361d8828a83a824a20a95e230994bd0a2de2e39a88ba0a282ca846a05649a822216a428b8d68bea2b78289054cbea01188ba) (ReplayFast.packedGroup 4 0x824a54e0a185ae0129f6e78b80462078e363e8874e04a8ace51f91d6477a1f22dc8e8e010a2164f980ca36e8402054412b953826616b80462078e363e887c6012811a2c58bea929812a2968be20d5814e1438f2a8ad4a5b6638e8e5cc49f378b83a204f811a59992ea51492e69cd48c70e880462078fa21d3813e0468bea7d293c651f94522dca47678ba62e4698a9e521912642f895a8858dba7caa056247a0c9207c3920128bea20782ba306481f0e8811a0128bea3068fae78b85a24db936a9cd45a35288fae30642bb3eb96cd04fc13e012811a2c58bea01181920e483a278b9f6e7dc96324f18a9e2ae8f965b387c61d39e0a7d296ae38d96925a8895a2aa960e1688f223c982ba929812a8c542bb0ae954d168c04a04f83920e893c67d28bea7829f2a3a78c8a1fa9dd10aec81e2dc895a2b78dba37d8e86457917643591f642a88ca86482b223881763588b4216b85a104fc04a3b5811a2fa8ade06492d60b283327ae9e7e3f9a11a717a0922f29e2e027ca6e04f809e9479a3e27c409f2b78c3e3158c4e3998b620279aca9a7411b0e7905a48282ba0128b920a682662fa8e127ca93220119f725728fa238d911a078a6d2782a66e56aa1fe565959e)) (q (ReplayFast.packedGroup 3 0x4f839e535804601281921728b6a2f6827e37787c61d3907219095ca81d830504fc12a011804a06485ca09f87c61d386420a987ea6ed412b011804a06485ca09f8dde1d38642046c2a6934407b2f6827e9ea404b0e4804a046807a0e88b1658c94224ac92ae115407b0e4812a2fa811a782807a0e880462078fa21d387c604f88ba51493c647591de0c885f291d88120b2954e46ca25e42a93e623885b227f85bd04ac3a2011881e38d8fa21d387c604688c627c832217c8ec691d881255391a246991b24039fa244990aa1dd88e212b812a5a493c63a398d104ac11a2fa82d2) (ReplayFast.packedGroup 2 0x13f0c1813d115d152306413f064804a04f88ba19087fe38880461f1874e75143070648046012812a04f874e1f183061728b6a2f6827e802907277b85fa45896ce5b28fa69a5954e2219e890c1c04604a874e7179eba054827e681a4c634241530128192172413f1908f0104ac12a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,276136600307032579796651554),(1,276136600307031751799606276),(4,55935633),(6,3969864269440037520),(10,50684456),(15,1958874377359690117782),(17,61505),(18,109121),(19,2237627806217439757),(23,16313948932745),(26,16864779537037),(29,28507736741),(30,4511930544058421),(31,8877339877343774),(32,55673428),(37,4584082257763996334),(39,1487779998865208305045918645616798286946264591965828),(42,2995182450250107400),(49,3501173730821354129),(51,52769415),(52,4185544539330650247),(56,12460948270213),(63,11565311006345),(66,2328260429274796869772),(67,13766483845257),(68,12806297577109),(69,7048439057683078),(70,2328764795594575212564),(74,10462288964126),(76,17209452206731),(77,15831159361167),(79,17334236637726),(81,27702433451),(84,43073),(94,4546888381588585999),(95,1172956300338697876497),(97,157494545182557694571552710148),(98,809131899105242688649466436),(100,127553),(101,6838846670840452),(102,3500961728144154244),(103,3735817411837107844),(104,1796846546172930611013684),(105,4620673727438872226),(106,24333591173),(109,17556941135505),(110,34397530128),(111,3735817413582200452),(112,3500961729889246852),(115,13423693340815),(117,14179607584911),(118,17073763356869),(119,7365512199476358),(146,13213634720287),(147,14816060118673427),(152,25146241683),(157,8595173534886425),(158,141381939357543657493976585222),(162,2310249450925222425),(169,28501422229),(171,11089407459731468),(174,17694904089630),(181,49888915),(185,17616384369796),(186,3429363182604941365),(190,105667),(195,17626462248593),(203,4600509985552413316),(205,2328115997152212191802),(206,1196551429484893186896529),(207,15144092758559),(209,4300063966534217),(215,1182775522678407211540),(216,1118157802722487996950),(217,2328765536670261269140),(218,10066995192540174),(219,1959036857548855857176),(220,4619052836433240719),(225,17546997218948),(234,1803695023394660356),(236,11056284949038618),(237,66974421),(242,16654588274325),(246,3627697145976802437),(249,2180829428862354004100),(253,8597929985124405),(254,3429292609879495321),(255,4403689086428172319),(260,1144975072032787807147140),(261,12530342776454),(262,15829952975015),(263,15828877659782),(264,4258871249774662796),(265,15829952974470),(266,15966584522793),(268,8174891275718697),(270,15966584508457),(271,17620291653776),(272,28642208389),(275,4185192337487710217),(276,33323806745),(277,34401496206),(278,17693038444175),(282,6839055648636569),(292,31320001161),(295,17557472763039),(300,20492643227146),(303,2310320022336858655),(306,4258765695987310756),(307,16105367754378),(312,25953136304),(316,40182407),(317,9024343482405032),(331,1737062235410834150415),(332,4548368741397228062),(337,9019453372170293),(338,2198555455842092605487),(341,66975412),(342,24607800986),(343,13288005790361),(345,8600133710205093),(346,2310249035252639756),(350,32132126375),(351,903709349194457888923276),(353,16454879106703),(354,26218413711),(355,17626477186711),(356,4600369248871464598),(357,2310249386641492024),(358,13080368858766),(359,8386960926002219),(360,17415593327632),(361,4477021452532756),(362,4406375548743193),(367,6767375970229289),(368,12528190827145),(369,1215939408042246659459220),(370,65120340),(371,6627123710743180),(374,8950591339665989),(375,13378667591008827),(376,26336353089074),(385,14539545719369269),(388,17419637986458),(391,30791801525),(394,2310247085608601717892),(395,3970287446398942866),(396,3970462401343851652),(397,16654588274322),(398,3970570573867480747),(399,16655125669522),(406,13766481745545),(407,16792832002101),(408,8878027882690600),(409,310076433066994231655051324),(413,1182883855705276709948),(415,2347212491852356082856),(417,8775570506461841),(418,8425237673232524),(419,8669538633463446),(420,2365785690005681306786),(422,7400697920040073),(423,1182847685273247051831),(427,17350658451109),(428,4421844090103092392),(439,13215385854016),(447,7402901244571303),(448,8775502325964441),(449,25549431974),(450,8744173077048),(454,8738937776406559),(455,567765169954975500490250),(457,7755226541025957),(459,603199283867692522425360527),(460,4474338759325807144),(465,2256065243031828024),(466,34425129623),(468,4439014201525088918),(475,2310249386378032696),(479,17073757835401),(480,2300463472057859519121),(481,16449637537418),(482,4546181530769190453),(484,13081982624938),(485,14539537785843253),(486,28635902600),(487,2254671611775209779350),(489,16933230825110),(491,123516289809018189286470792271115277),(493,1796845356233892748621854),(495,1792709248091081486993),(498,34425129655),(503,917802228369371332678788),(513,4548406269090818215),(515,22722978327),(518,16933217178247),(520,1792384318418749821062),(522,1931366531227718336153),(526,12805891771029),(543,3500504126088881297),(544,12524157957685),(546,2346093307477153313841),(555,33862776897),(559,2254040297074043431489),(562,22962928652814),(564,1182775450175730380841),(566,1201771839935802180136472),(567,2365731645361940687001),(574,9020487260004009),(579,8318658732446853),(581,605636533943530016765972),(582,33349817000),(586,17548748612767),(588,8600752193117328),(589,7755226526325386),(590,32809265869),(591,8949980942916654),(592,4620463860576522437),(593,14595962014357),(594,8736601314180121),(595,12874881520268),(596,17069458666129),(599,17480700722234),(600,27835861128),(601,16936050725526),(603,1118121352194840096276),(604,15833181032070),(606,293118359199224309131521044),(607,1173551656132835307567),(608,11760318273576465),(609,13378874294458389),(610,8988677133917858),(611,45656344601),(614,4402138085548390453),(615,2180937973338921327780),(616,1071787896534285455880),(617,4511354854717857933),(618,8671395412546198),(623,33476143769),(625,3085081093166159425567),(626,52769425),(627,25550470798),(628,34131213377),(629,25550747299),(632,17694792733395),(633,4258906363545077904),(634,17548612031647),(635,27835833483),(638,610273305396243844713182775),(641,8669810021977750),(642,8773783801650841),(644,1569017743439300878701636),(647,2093475991198667276),(649,1182781350139572083312794),(651,3501244098625221252),(654,13484009715440154),(655,7516516522262575164),(656,7754883078363205),(657,3139339580075857195093),(658,4602550677921921054),(660,25954172462),(661,3525620247302144556047),(663,4477021452532792),(664,11759150178276366),(665,1912738515754624294532),(666,605636407630738981682190),(667,2309813579994122501775),(671,17548074106521),(672,32131618447),(674,257992979207228885844251915286),(675,66945723),(677,2310249035521357362),(683,34290890399),(684,1116363541258790819405956),(687,33860679745),(688,25146780335),(693,17139786137241),(694,27296888495),(696,4475043952815544373),(697,8738941809258545),(700,6836920374336134),(701,11970670340647492),(702,11969020535539732),(703,11970670340647444),(704,8949633556180527),(705,11970670339852308),(706,21246280222),(707,32805067465),(708,8987159924915857),(709,34013014681),(710,8811238468959898),(713,8987161406830239),(716,10915477798539807),(717,8741766843968200),(718,10068442463613966),(719,65380545),(721,832476018731502141739542),(722,13288141054111),(723,17626457521817),(735,23380216293908),(736,11689678545656332),(740,34013014676),(743,17626462255279),(748,66684561),(749,24199113355),(751,4439648897704473235),(753,6344063994313753),(756,23380213668425),(767,8917891906082891),(775,67213969),(781,34425130663),(785,2273153679652825934985),(788,8671189247024295),(790,13378874286306869),(793,34291970741),(795,1182883606523214594607),(796,2300445528026483864209),(797,17074301029576),(803,4277587614244097065),(804,24460951087),(806,3392551656248598057),(808,24199080469),(811,31333393558),(817,79954759493926620865095837723987076),(823,4494115958587740834),(825,17626476934831),(831,33347178664),(832,8739490763428382),(833,591367652369285510092314),(835,27295046827),(838,9024756609571532),(841,8882777866213530),(842,32936921749),(845,4584395751701934135),(846,3393263744272380564),(850,7499696068109),(852,8918308121838754),(853,4476204769075349640),(857,33480354509),(859,3465180459479367737),(864,66974437),(867,34154072750),(869,34154060974),(870,17626476174523),(871,6556823548657215),(875,9024335416748211),(876,8879680917633588),(877,14680278366460442),(880,4088545417140809),(881,1681830378561623886981),(894,3501490389229841540),(897,34142510222),(904,17350658468020),(907,33471426198),(916,8989020060222626),(918,32677665966),(924,8883521541429865),(926,6904026972940187708),(927,33468270233),(928,13238136269230136),(929,6777925769841639991),(930,13237654550507049),(931,6777925770106137129),(934,591164467545044962801194),(935,16798209906888),(944,6904026835098581052),(946,8989434392459452),(947,17626206939836),(948,9024618758498456),(954,1088250721305268557792410),(957,14383751705233),(960,17350649800821),(961,3083781905820117931078),(966,17549418646681),(972,10915890115400217),(973,17626207213756),(974,8914590545564826),(975,8985301407312530),(976,12390752133172),(977,2687810404523217478),(980,17350247147173),(981,13449243308649534),(982,13449243308645438),(983,13449243307596862),(984,17067436208155),(985,3876132708717109),(986,7472301440264725),(990,1948551218833166868),(994,7259957204163206),(995,7226149638314630),(996,17548748608671),(1005,34290913473),(1012,7155734524663464994),(1013,1155104911853104697926),(1014,34290919617),(1015,2263913597650434350249),(1016,27418237575),(1017,25144671897),(1019,217873),(1020,15829280312975),(1022,785376304128700459016),(1023,168729),(1024,33470904496),(1025,8283473964521114),(1027,213789),(1028,13357530562201),(1030,219933),(1031,221981),(1035,219935),(1036,221983),(1038,2180487014140733900945),(1039,7755226541009033),(1040,217897),(1042,7191378387868297),(1047,21246320664),(1048,17620019797663),(1049,1182883747260702948399),(1051,215861),(1053,211767),(1055,215863),(1056,12461623554705),(1057,196407),(1058,211771),(1059,8813154168373),(1061,17337747044417),(1062,605617924223379442525210),(1066,222017),(1067,32125832847),(1068,106699),(1069,28635905689),(1070,7497091443880921096),(1071,215881),(1074,213837),(1075,217933),(1076,13284239809582),(1077,211791),(1080,217935),(1083,8744182524472),(1084,1182847719083229604372),(1086,219989),(1088,7444104811786046486),(1089,7732335187937758230),(1090,7588219999861902358),(1091,7516303143849202714),(1092,7786378383466204182),(1093,7444245549811274778),(1095,2292234987869616190),(1096,39919681),(1097,215929),(1098,6767926818665001),(1099,9024343482672278),(1100,7473126096314509),(1101,16861283575442),(1102,11056284545346095),(1103,3447165995216348298),(1104,26488164517),(1105,64072340),(1106,2272739524407751417482),(1107,17618138128559),(1110,6838640511356036),(1113,6838365632402564),(1114,67218128),(1118,4367592538999969442),(1119,8210557758951065),(1121,1163614893301687749513860),(1125,13288140005535),(1126,12875143855128),(1127,352166043172770718339493296154),(1134,34288006815),(1135,17625659028116),(1139,4293701090009443854),(1147,6777926045398493721),(1148,11971292707461705),(1151,4512205824620057),(1152,8878435611202065),(1155,11979914818193),(1156,2143431995296965533828),(1159,2310249386641487416),(1160,1182847685960441556521),(1161,12047289496209),(1166,25953123982),(1167,3393263744272378002),(1171,605569976496439902997654148),(1172,17350658477780),(1173,28361698446),(1175,34426680991),(1176,14592593963661),(1177,4493340455402041013),(1180,8953892301238303),(1181,4477021452532795),(1182,34131213343),(1184,16861683075716),(1185,4438943351071920278),(1186,17618138128543),(1188,2996110820121608),(1191,3826312857559310479),(1193,4474445001523232825),(1194,1173570162493812405807),(1197,603213589588749038065108122),(1198,4258589430526334092),(1204,26267918594670),(1208,28103220877),(1214,14592593963652),(1221,66974398),(1224,34013021848),(1225,619883192225566405097450032),(1227,28501420683),(1229,17136699139225),(1231,520199608588818769002010),(1233,12805193629239),(1236,17556949555933),(1238,27959045262),(1239,11978433962127),(1241,8738115028054068),(1259,3357021766523840533),(1269,3357094071376838196),(1271,8951419473783317),(1286,8742179559791784),(1292,4582214040905596432),(1295,7191376240384649),(1314,2328765853329610073236),(1317,4548368741393558032),(1330,34273578143),(1332,8949704578890782),(1337,3357022184479157812),(1341,7259960828305030),(1343,11566118412328),(1344,8878025998356511),(1346,2953787186055603052073),(1350,605636478808724117937690),(1363,93238),(1369,7471889121831445),(1376,28667450528276),(1385,2346562741221358864920),(1391,8949219376785433),(1403,1178142605719839799848073),(1408,31332874453),(1409,610471718721446883318069301),(1426,7262022815260301),(1432,1182846663342821240373),(1463,82235904162127833354694924500537988),(1464,4263158245241868),(1467,15211477684391),(1468,34129116225),(1469,4438520929086411396),(1471,605636478632801317969422),(1472,1182864540806845700841615),(1478,28501427861),(1481,2198555242800705986090),(1482,4582214044948660799),(1489,17626476936372),(1493,34409627289),(1494,8953906156915894),(1495,1968079381983257764490),(1498,1182882445438932776495),(1500,577126495305366597022732),(1501,3391712454533980680),(1502,16929599868057),(1503,12943601775237),(1504,12524005911065),(1505,3392909145705292296),(1506,7444245411029359130),(1507,3175539957498389006),(1511,82235904179085897637746760676352143),(1518,3392554749162181157),(1519,17350628015681),(1522,16243748065932),(1524,17350650070681),(1528,28398205038133),(1531,17135757508249),(1532,41759253),(1533,17209448298143),(1534,4548368813348972707),(1535,16792828061749),(1536,3266316945465090703),(1545,33327493240),(1546,15766344002196),(1547,16042560676517),(1548,66428617),(1562,4510227164200514193),(1574,14539958844189758),(1576,8954181138575425),(1578,8636413297906828),(1580,9024341327048360),(1583,24607800977),(1585,34288004767),(1589,3876132708717076),(1591,34422234825),(1601,13238136257932841),(1648,8876995340423191),(1677,4402985264509692548),(1682,21380802696),(1683,8985301139927697),(1687,6202088480580111),(1697,8174203805159465),(1699,1736990112672211292710),(1701,6556271637200414),(1704,131283),(1711,12045407295624),(1746,8317897043681929),(1751,8739150521775257),(1758,23376050819604),(1760,15828877396617),(1766,12461891996808),(1767,4548368743013608000),(1769,6626916070092853),(1771,17626205108411),(1776,4619157495250710548),(1778,14596634151561),(1784,8954181155095104),(1789,1210884567537011708426293),(1794,34022468244),(1799,605617924223379307260442),(1808,8883329102358708),(1809,4618312109858519081),(1810,15968870158984),(1815,34274623129),(1818,467487583138217305945955881),(1838,8879675265810463),(1848,21594709194290),(1849,8950049109503552),(1880,14183645126737),(1883,17626477162095),(1898,29583807109),(1899,14038809516682),(1900,4474338760936452153),(1904,33484296375),(1908,8918445423950011),(1909,67215565),(1910,67214025),(1911,17626474052795),(1912,14252096446097),(1913,34006195871),(1914,5984022775561750540),(1915,213845),(1916,6838846670838916),(1918,8775229330510472),(1919,16454879108267),(1920,33073499286),(1921,6132545448337944),(1922,57774737),(1923,6795093470842489924),(1924,6795936312805322800),(1925,32927468181),(1926,8811239533256331),(1928,4475677003494018184),(1931,109264),(1936,16455287541928),(1937,16933220854919),(1938,26757124263),(1940,32932193941),(1941,4548370808364689556),(1942,3284824958128168584),(1944,8811239545853579),(1946,34426681015),(1947,17486885510315),(1948,31059431062),(1949,28642218644),(1950,25543126155),(1951,25550470809),(1952,6849983777411741756),(1956,129785),(1957,48050836),(1958,17626477220583),(1959,41759380),(1962,34290893499),(1963,26268053304887),(1964,196477),(1966,49114783),(1969,7516303142908367898),(1970,2365677422175982754377),(1971,65386689),(1972,4403895599917593),(1973,4512205959637557),(1974,213885),(1975,11978433175173),(1977,65383105),(1978,13449243309403679),(1979,4512127327398619295),(1980,55937172),(1983,211839),(1984,196437),(1985,21380014731),(1987,25952075418),(1988,17548613347993),(1989,1755833661009097944629),(1990,1182847685960446284344),(1991,4494221511301360290),(1992,16317849112744),(1993,16455825723560),(1994,32806906564),(1995,32806906516),(1998,28636441241),(2000,14383751438991),(2002,105105),(2003,21380013195),(2005,17626477228734),(2006,25953123990),(2007,131277),(2009,34425137335),(2011,131325),(2012,130813),(2013,34274623126),(2014,129729),(2016,9024756325629594),(2018,6857442933015638613),(2021,7444104398663094806),(2022,16930540701334),(2024,213819),(2025,8735306836505),(2028,2292234983697579068),(2029,3500503712831706249),(2030,193365),(2031,27017948305),(2033,29712019103),(2034,8423450695245967),(2036,23381431069204),(2038,6849983639429609013),(2039,9024338508722836),(2040,17415606728351),(2041,13081841052814),(2042,112769),(2044,2310249386641485849),(2045,605618015212231006646325),(2047,6838228195553937),(2048,34426678943),(2050,45665790517),(2052,4403550420076695733),(2056,6777925768231022121),(2058,21594976841269),(2059,34425131191),(2060,1182883750150548782136),(2061,17488635082944),(2062,6777925769841634857),(2063,105161),(2064,50689711),(2066,8951012270366371),(2067,24602028168),(2068,195413),(2069,41759368),(2070,27019522705),(2071,8671395410422921),(2075,33484820597),(2076,64828052),(2079,34283548319),(2080,5921439235773062),(2081,4264467271544373),(2083,25144671889),(2084,15146913442949),(2085,48050824),(2086,14039616135309),(2087,25543128217),(2088,1163393298678892761524872),(2089,109185),(2090,2292126543291641391),(2092,26130613856315),(2093,13449243308357151),(2094,3147298876980914328086),(2095,1534043649007956488),(2096,23932512403),(2099,4582425151189889678),(2100,13449243309435966),(2101,26267918594622),(2102,6836922120737924),(2110,66450128),(2112,14595962014345),(2114,8883537141147848),(2116,7047339814490758),(2118,25140474510),(2119,8744182508057),(2120,605635974511324186832409),(2121,4367592540483716258),(2125,4421844228482883759),(2126,7049264363806857),(2131,15695473642125),(2132,1182775522676794748948),(2133,11795577819421758),(2135,34273574554),(2136,2346021463042473617439),(2137,2143431396337335214212),(2138,64828040),(2139,3429292609877126290),(2140,13449243309407287),(2142,17626477228782),(2143,22722979985),(2147,605618015212231006644761),(2148,22967089928777),(2149,14595962014349),(2151,12531143864889),(2153,16383207118025),(2155,1376465171890818028073),(2156,7048439864041604),(2158,66974452),(2159,16864779538629),(2160,17350658477748),(2165,1192327575627825943980597),(2166,610339731838715503605279),(2169,1071499419523797518348),(2171,50409503),(2173,1912738515754624289924),(2174,1876493624525753397),(2175,16313948932740),(2176,4602202692574348450),(2177,17625670849193),(2181,6777926182836940856),(2184,11971292036370964),(2186,13449174320438815),(2189,13414058129649177),(2190,13449243307570735),(2191,1737170469836129591343),(2192,4512343801244213),(2193,3500820990655270020),(2195,7047339142091398),(2196,3284824958128164998),(2198,2310320030271698463),(2199,27025822361),(2200,28398357083703),(2201,25953394817),(2202,4547097972903799320),(2203,6849983777409644604),(2204,2310249386641485844),(2205,8316799949293708),(2206,34276211900),(2208,8949357888204312),(2213,8949356814462480),(2216,8954172278895223),(2217,2310249382204698132),(2218,25953925265),(2220,67211921),(2222,8954167179932176),(2223,15969948344968),(2224,14383615089694),(2225,66945695),(2227,13286388872337),(2229,13081982624943),(2230,12803069782666),(2231,11759150178277902),(2232,14038137640073),(2233,8326480686645),(2235,25953123987),(2237,4406369501080095),(2239,6849983638758520891),(2240,3500750621911618697),(2241,29583809157),(2243,7401248481160326),(2246,15212555105962),(2247,8600133710196882),(2248,8600133710210712),(2249,4548368810390939288),(2250,8883537143519924),(2251,10915271776421398),(2252,2356470166586377715354),(2253,16454885153966),(2254,8742179559805102),(2255,4548369295588017816),(2259,27417975433),(2261,8953906156130998),(2262,131285),(2263,14592727393421),(2264,66975481),(2268,67215053),(2271,28494080647),(2272,28494080651),(2273,4404040798633028260),(2277,3428585057472503337),(2278,4259644135578885284),(2281,6836921584397455),(2283,34022468292),(2285,16860746704530),(2286,6886012574018337839),(2287,66431681),(2288,6766277557256208),(2291,14038809517709),(2292,25953925289),(2294,16035036089990),(2295,31318429321),(2296,12530342776457),(2298,7048439326118534),(2299,12530342776463),(2300,16448428265639),(2301,2309236308072142812309),(2304,25953398447),(2305,16036111405223),(2306,17205151221402),(2307,4584540965113787572),(2308,1201753501491362787572886),(2309,33471426201),(2311,34276732569),(2312,15241163366213644),(2318,64072388),(2322,25140472974),(2325,65379009),(2326,34410425008),(2327,34410424977),(2329,2328765360748400822420),(2332,13449243308651070),(2333,26267917517371),(2334,25953123993),(2338,24607800974),(2339,8883330574543013),(2340,57777865),(2341,131227),(2342,34409627278),(2344,14595554095751),(2345,24606225041),(2346,605636407630808374082574),(2347,34426684087),(2348,2124859045362284704406),(2349,17556546614959),(2350,8883537143490725),(2351,7048441742037636),(2352,1848031427286888640031),(2353,34139075191),(2358,40177799),(2359,9024756740372668),(2360,8883537142196428),(2361,16860475116164),(2362,1182384384255812207971460),(2364,6021283025603812881),(2365,33886689996),(2369,17350658479828),(2370,8949360035687976),(2371,34291155639),(2373,8883537142192308),(2374,17350658479796),(2375,16108462350986),(2376,33885114060),(2377,8883536067401928),(2379,34410428585),(2382,66959553),(2384,14539958843112507),(2385,25279153804),(2387,14664681465988),(2388,14455563440295),(2393,6132957785692806),(2394,19661703626254),(2395,4620569619845703859),(2396,4546044366290186777),(2397,295536007888346133676176406),(2398,151314436038833220786751550486),(2399,1737350825481132382346),(2400,4186072787429708452),(2401,32931145365),(2402,17069320000163),(2403,2182738192483231761),(2404,8741766572904598),(2406,17488084298902),(2412,16860475116173),(2413,2180937726360179251338),(2414,17350658451619),(2417,3507191623460580272700),(2418,2328765677407749621908),(2420,8950049647425088),(2421,17488635079360),(2423,6904026559683809368),(2424,55942801),(2426,2290824583544860213),(2427,7473132674032260),(2432,6767930576764985),(2433,25809682463),(2434,6767928966152249),(2438,5911824375046506504),(2439,8671807727021199),(2440,8316386023393420),(2442,55939729),(2443,106189),(2444,24201998485),(2445,7191378381820492),(2446,6849983638756688443),(2447,10066998415078414),(2448,17488635075264),(2451,17413589783185),(2452,14313150025777),(2453,8809037429290123),(2454,5678834495882040346),(2457,984044738856575691988105),(2459,55941777),(2461,24337789573),(2464,3811381663634455817759),(2465,6766960581055040),(2467,8316455412376204),(2468,14588969297037),(2474,1783540166091326698134),(2477,8669814325333654),(2478,66974428),(2479,67215049),(2481,4512205824620052),(2483,25543127694),(2484,54345361),(2488,34291968188),(2489,66974413),(2490,66955969),(2494,7049266503930420),(2495,28367202948),(2497,13357122403993),(2498,8949361646300724),(2499,4187445390393037476),(2501,129665),(2502,23666706056),(2504,67214993),(2505,4115038086702117524),(2508,3771846210603000457),(2509,7366887130083985),(2510,48050709),(2512,34417513105),(2516,17137102581401),(2518,14592727393417),(2519,14593138176658),(2523,17136699139222),(2524,17556939292313),(2525,24459375129),(2526,14595962014361),(2528,2153197032738893156502),(2531,6556824353924638),(2532,17205419656858),(2533,14179608895631),(2534,14039614823044),(2535,4511930544056857),(2536,47526547),(2537,27022144150),(2539,49901219),(2540,8671395410424470),(2541,17486880005263),(2543,1211254603625163225147572),(2545,106625),(2547,8636211038081174),(2552,9024343208465033),(2554,5119331438384654353),(2555,33470905520),(2556,33476143764),(2557,13080230441617),(2558,17546996429457),(2561,6838367380127385),(2566,22724555409)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30536,get4 s30536 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30536 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80c91a24699fa244391261dc87763448122885860e37684b251fa49280f948636d948112cd1d24768cd23f4904e12c45bb1cd954e165c8969eb80dd04fc3a2116804a064807e1728bda0118b6a3e8812a514942250187b20c88ec691d881246891b27e89dee42a87fa1dc813e17e93e60f38a45116c07e0ae8bf2305a11a7d083a20ae9e7e01f8bf23059f6e846845a3f99eba04a804606488ba5539422475940616e85f64f9a3ee16585b20fb947e719a49235c948516ec26201f87e63f9a11a2fc9fe25e78c15165c976501954e22e85f64f9a3ee33f85b20fb8cda718439f16e96e50aec39e0e882ba01f8bf24e79e0a565458b247898d0aec04601f91220e782ba3d28bb29b4804a06485ca2da8ad238d8fa2301812a54d920a55a95aa1ec83223b1a476204895a46891a646b91b24418db644990aa0ac959e7c18ac6162951e62f81ae55383761cd99060ca88e2541a302994458b04fa64e54142bb38d8fa2823a6d256a951e31b9f4a56741a301f8bf2068858a30682ba0119f4a01f9f72673804a064859617245df3b587e661a45a3840894669245977dc8bb22fc8c162ae8a9e782936a66b99eaa06a73225697526928cda3d1458b01f9f7227441a301f9f725bc40df9b3858a9c1407f0e480de01f96c9054e66609040db7f1a03501fc3a203680de068807e22e81923d2880a527407f037807e03781a2054a08e0e7a6d20128192172804603695ae55c83223b1a4764688db67d295a10dbcb6a3748915068c12a03781a20db859658592965db928e7ff4597068836e03780da3d2819222e8fca30696ca2eb8baa03688267d280463e8812a01282ca9b4a09e0dd82fa05d85967ae85a2825a05a7ff80ae4ca93324ce92924d345a361b981e619976a616459705da6d20368f4a04a804a01188ba22a85961f89869165c8267d28e363e8980a61b986661687362da8d7225f89de31b8cce29a984e25580f28af436f0378abd068c0de22b415342580df01180da01281921f380de172413f1d79509037c70a2309fb1036c39203780da06488ba04f81a25b2a7fa202413f03780da04a81a20548a4a03681a25b280de0dba05a037813e036804664987b255397ea66a87364d1a81a5d385b278499050dbcf960c1cc1a3088bae3bd41a30e880da52741535b6937a4df9ffe621413f0e480de036813e3f996c904fc12a03680de04f9eba5b69f1258e413f03780da0e8812a22e813e71796c904fd4ae5b6937a621888683340df22b80db0e480463e981520e8812a036813e06883060db80de177436f397889a0b49f9a907a8050c1c7ce0118fa63748bda04a83069fe954e38e87361a7859685487460999666223891e34f963217587e284d88bd0c1c0464f19c5e205954d068c0da054839e01183a2068939e62f94d5068d39e535a08e1d3413f03680463e9815237483a2064813e0db83060b4888a7d2a4a606899ce23495f90dbc8ba0db85f220296561689671202d2263f2a49517cd4d20dbd3d2512a2963f987361d1945d036c0463e9815217c80da0db880a29f85df1779665202c1520e885f2036836e0e7880a535881f39782e2857a07e2ee8b122d8480b39787ce0e780463e98dd24e0938a4e582e2227880a2a585fa1c3436f011836e207954e38e87361d19665207c0462f6954e3e98dd238e87365fca151205ce3a1cd8746514436f0e7874e01140db17c81520e783a204a80da4669c5e037df1258c40db1f3839e0118fa63748bda01281920369c5e037954e38e87360dba152099a17e57c85b2583436f3e98dd22da881e205960d037c192011804a0e787ce0369c5e4f140db3e98dd22da88c65358ee23e98dd22da88920cca6d27d2a3329e482fa46e925e7dd837e0b581962a082de2c68c0e5538e3a1cd89f216585ae2bc824603680de016941a10a836d27ccfa6207881654748c74e4938a2059e0620745f30118fa60e8815223185f204f888a06885de59c41a3011815204aa6d20be81a246490fa9ce9fd1068c0463e98dd298e81a24bc9ffd222d45e177e73a9b1413f23181520e7804637483a22f68b6a2b493aa04f95769b483223af85de56c91824648c025e2911643e99ce2768af62fb8ac605a8a4117cc7ce0118fa63748bda2da812a22e85f25ca88aa27c8e3a1cd881e8548746222826659c92f24bd82d621f49f3512965660392da83382d6600481f1cd881d231c0463e9815237483a22da812a06488ba0c18fca27488c63a1916277b8c1a2fb99ce47c94a21b5e2b266b430705480463e98dd20e886d627c9eba0b493d27d2830667388d31d788d27ef969d27cdeba04f48c7512965660392da84688870989801207de123a147c764199a91d3d56a55385a338e85a117cc0460e7a2825569576168c7361d1413f0e794e104ac39204f81290c1d5fa929965504fc0461d3804a0648fa238d807a172412b04f8bf204a83a2011874e01281927db9f723058f9617285a22b2807a3779f4a66ba4c667388d29299751) (ReplayFast.packedGroup 6 0x5f4803d0bac2d201187fe1e9965a582968a5a388b220f9a461d396869db8e4e17e87160ba8a96281848281b47a7011880a12187a663d99825ec8ec620fa4724689dee802a5d665b47a7121880a2048825121c7fe0b48e4e9058e7e2b5a0967a58c729d780564cb8aea09687124a188061e984866e0817295f8505209c0465eb98f220f88169759969205e2423168b2a6269181204ce6a1d38802036480b0b4804666298fa974880a6618e4e2b59e9665ca75e7b58aea0968b664a1a25e652480b011998a39a807e46490fa802a5d665c47471ef8046202953252e951654b954254f9f0e20f8bae0ca9ece54e874620485b9202c7be17c94d67c38bae57295c67b3880a570481336ea31e020480b1d3951e20f95691efd19a7ae96327ae82d208688561f69e9623d85e600a96ca23f8fc65b38be65b1873737587567a09d46463a1c2785912692c9c265ee8e81139c0465a0421b0119eba5a0412b04a821a1cd87be22d88123678816202964e5878fc636b890623f85ae1399325202c7be204881636788b620296363f18dae9e39d2d202d08e202966d205cd9e19d965258e908e1d3966d204d6da595961a58f96722f98b020c89c1e3758de61a796d51efd54e20487be2058826607987e4af92c20c89eae2cf9e9e9159ee69cd91a2099985a012942a403a7e9209d3d62f98eb685c91a24039fa27b69e823c38dba34f98160c8877612b8d367a7a0563f18eae09997561248356111814e239850d205d08e2059926202cbe6202a17202091a23798a3d205c2ca200884a827a6ce4a3926e8e948131ef82ca39aa59a55388124f598762f98eb616ea17236e8dd246880824039fa27b6a35a451a43a3c3826634f98160c887760d584ae053881623c85e64508515205c50e14483ba23aa705204d08e649908e37585ba21297951efd54e61e87be2049a0a64d937e4de8b3e7a7a0563f1a4567b985fe36ba7364cb805667594ae05c81566c448130b28be62028082379992a0c885fe426880220ba09e9b3928e4a6a3a5202dee634d47bf0b28e6a38e845a96680821ef9a051f3c3a274d47bf0b28bea824872a38e8be637587be64a83223af807e7fd9c1e4608b222c7880220b91169b382d65f3929a2778a665f647bf3758be61ca8e3a80f992a0c89ff67078b7220b97c51cdc12a1cd82191ecd4be53894ba42394c11cdd54e1cd95361d7d08e55a474f37585b91d1d52e49d953d1cdd5d6549955a55d95422f9832220b9c1e3758de6236869f7b98081086c046086869e591965a5a3908e589469f1ff88aa011a09e2eb8bc20ca862e1a7872f01198361c2c04622098ed1a7c8aa5ed984262b98fa20b9f15086c0465579532552908e564412b04a87da086a47a111869e5b144473f19d4a2429a5294b802a9549c46727844a1119d921249ab91a7d6ce1a7954e212960d1a7d6ca19dc5ba37596310e8c8ee734421b04a87da08683a253694ba3f19ee60f9dbf6020421b1f6885e8bb83e657295c23f1821a75f43e757283e6555952254f884a1ca9d350f9d5ca0f9808286790ed0f9d5ca2faa31e36e85ba086cc92547412b011968201185f279fa11a200812a9b4997a2f9997e3ad869e4689eda7a08f0e36e8d3e086867504ac046186812a65e9e7e20080462f98eb61a791a27b68f0e7a08d3e36e83e619dd83637999650f9c2ca8469e7e2fa9e2e82491467ca828624492e20f9a4922998c3a3a743e72faa09278b8ade18e8ace24ca7a617d83e504ae11a05d9e7e20082ca0cc80462fba64298b8c160bea7962a79e9e4a78ade35992b62d8812a2558eb219d97b25bf996119dc8022f9869e7ac86751a7e17255346777a08dba1cb461b011997d17cc04656145bb2f9867512cc046739984262b9972116c72a01e421b7d28ade2fa9e2e7caa62a18e822608692b90e8d4de52f94e252e94b62f98dd62128e7a85c433b71c83ee58341a30be81b238141930a0861a830413f39d9cf104ac2ca2b78bf65c0407f2f99fd9011c392011404b2f68be266f4047068813e01f8bf20128046064812a17296660c88ec691d91a20e89f4a5a88c1636da2c104ac45a068813e0118e363e8807e2fc812a0128192172963248d922e2da83a27829f4a5a496a230589222a78aba5ab895a31b960e0ce954e1ef969257c8d0278399050e8c1a204f83a24f1445b068813e2c242bb0999a4904fc2ba04f9f4a3d2807e2eca6d22fc9e0a116804a06485ca305804616e84b263f999666383223b18a3a91d45bb1d7a0569cd80ee49644b30ae813e7d28f4a01f8bb29b48bf2782845a01281921728bda0118b6a2b48c162a78fa212ca7f6a069226200831a0ca85ba3b1a47680c91a298d8cda36d973916ed2e6644990a5c3a1ae21f44b30118e363e88c06a0684b20c88ec691d881280c91a298d8cda44389de5ce44b3644990a31b979504fc45a012819201f82ba1728bda0118b6a2b48fa23018bf204f851e16e83a24779452475a8061ec83223b1a476204954e)) (q (ReplayFast.packedGroup 6 0x90e91463a7807230b924d0cae35a0bb8ade0b88bf23c98f1e8c7802200b832a1569e2e0b5837629b81d11a5c93a84946772b7879d0f2cfbe3b49bc10a2c0465a0826e0bb828a186860619d9a426ed85760a98bb699b9e2e1c2a6d22fc8ed60cc8bca947814631383ca3ce46770bb875a76c46073ef8ed20a99bd115dc0460fac39a51b428b1fa870a186403f000828a00f42eb357a3990a2c2ea0fa828a58c453302082a609c9bd10a2c2ea0fa96ca0ba83ea14c8eb60a2869d14ccfc60bb9ee602083e60a287da3af96710fac2ee7b980820a982720e683ea3f19ece2eb987a508a6d28b38d966fb84875d98d7261743eb3f19ee602082726f49ece2eb9f0e0fa87da1029a050facfc67b9808209c9bd22dba24243c8ebe25742eb0ba83ea58d963a58f8be6121808209c836d121c0122f143eb0ba83ea5b496da12c8082004839a4f343eb09b82ea0bb8be60fa80820a98e2214c8b6e24582765b543eb0ba8012252a11e0e693d10bac3ea61d8be60fa82ee1219eba0e682ea020827215d836e61c4577620a6c660842eb21a82d67f19eba004a31e509942e5058dba16e82ea20f93f5121c3ea1218be60e685760208b6e09c8f0224545770049421121d882603a70a1d09ff2020801256f43eb0fa848515ac4b653d44870e69a06121808267f84b338da79d121c0125274437511908e516440b1e2954d0feceb610243eb0e683ea7ae83fa0bb821a10d43eb0fa83fb3ada11e0a2808200494990facbe60bb83ea0fe801210dc0820a98e220a28276102cebe64c43fb52aa2965178b7a86343eb0bb87da08680820a99605086c012528403f00080465a0804660d804600f997a1868eb60a2812b011996500fc03e036c04665e403f18680da0e6803e2fa804604a9e0a51b412b3ad804651b995264fa6d27ae98be65798ee5ea883e41940df011946d036c61a3ad839a00f80461cb954e51b99529b4a62a823995e64fa0aa5ea403f011a66e51b400300f8001027cd722a9818292a403f7a480da02780de7de8046779803e04a98f2661983a4238596629412b7799f7a04a80464bf9306a01872d04ac0464c6931ea0184b100fdf7a18680464bf930600f872d027df7a011809e5a040df7de84e5027df7a02780de04a85ca01199765ea98ee60d8e3688e9f02802412b02780de0b28bf28248c162a79f7a01199765ea872e63b983638da23a46991aa44990e204a993e60ca62a80f995e51ba4f2654412b38d93064bf82ca3a3971e929946e7a5a0562608286032a1f6657409f7de80467ae80de02785ca65d8e36011a60201e9835027de7e2fc8c168469eba0cc8ed65fd82ca2b7a0920278611037df7a18640db7de85f1000c00204a403f22582ca7f1a09228b400300080de00f80da1748fc645340db393804603694c659696265a2968e0b4821a59f88162008751086c2d2011965a3938ade78089568259e961a19e2e02b881a26b8a9e59da3ea0fea41220085fa7949ce290e8ea6424891e33390be26540db5fb85f100fc0da219803e53582d27a5a0960fe8266015a6fe04c808214c82aa2f6825a1c38e3208696d258e95f61d5a151086cbda2b487b6460919243e8b7e7f4a2222c1966a3d896963af856a445a03e28096a504cde96825805621983fa900a7ae17482d22fa80125f49e2e0a1a16e10280428fa84ba80f89ba90ea40e945928204c850d00fc5d262f803e156831a08682ea02082a638883ea2f6953e57393a609fa26a8029ba243f820690843eb54d8de6890827e6e88b6a55b93a208185690bae48a07282fa21982d67f1803e0b885d28cfa31e37e91361c3a16e39585768ca890d086c03e57240db01180da59696265a2968601f919243ea00a12140db22580d9037c0028108219000c51e0ba867617483ea0008fc69159ee6241804a020880229480de58c843659488165904437423966e3ad8de63b0a171037d6725b69656598963d000c0020378436587962258e94e67ab91a27e8a78e7384437553908e599400314780de59c96da5959242491963e5b583223af85fe01f8be61ca8e3a37591824639ff61db9076422860641b8b222cb8b1e1de86961b98d0631a84363278001037c51e4348872072a04a03743eb1ec88729fb83e9167ca3a7ab43eb1d783ea1d18be63ad859e0208b6a971a242460952a898952d1d7c8da554474755c9556423953d167c8720b58bea8c78dba18b91827bf954e7ab875e54b43eb21c82d6575955a55d95425748be60c88ebe17fa282116872a01f9ff602091822cb8b722faa31e41d908a1b9959a870a51a1de83ea9248d8a16746770ba872e186462f2f99e810bac2ea8108fe61394487975967d0bac4b617c8ada21687da8c687920ba94be5388e3e7b394ba52f94da8c9845a02042eb8bb862d04ac12a1ef87460ba848600fa752588963a57f963e58d883e19d44870119812589983e610976220f848660e85ba9759b9d0bac2ea00f96ce5b2a7525b19a961d3403f0b4886a4048e2e) (ReplayFast.packedGroup 6 0x698456f391a17a15b8f851a4cf6a54c467b011971d153c0a29e045433209e4114dc6921509b3e14d9b51150c54e1509c51193c64a705864e6e1464b192867a6ea46936db9c8614e9cc107ac1ea0809a6d16fcd2e3298c8216f8d9118ec3ee55341f707d9b5516fcd860be83c2160869116ccdee3a84147051863a1b9458f3298cb63aa439f0e785b216f85b651b439f4f9839e5c7452f310a7bd149c49a894858e79145235ea8fa65fa41ff07f9b521489b3d07fc52614b41f307c9ab607f9a6d014c05212a477b369878e1a1476f5618f9e571475f51b94a23e7949d1d4dbe25ef98a23e99a05043c106206810d14ac20a5dd420f5c9852a1499b7507cc20e07c9b711d3c08608881051d1cc8a85345b322e85b216f47372d98b451cbc1ae228a4991c2cbae2ea88a27e044570b284551bbcd2234386e779884cd1b8cbde89b46bb34390051abc6ba1ad9f2d1a7c38e53646970e394dd1a1cd323bb468363c824a59646770c898ed19ac0462f88be665646670119975197d9820929689194c24a531462f0c88be67ab8836468900e7e89eda1eb835518adeae20d85e1189def22faa725014c052859460701186030e29681156d4aa0e396d5151c38a5a145331f39d4912fcc3662c440b212a1710f9c3ee6b7436f81491f1093c046654415b64f8922654403f0e394a1000c0020e2800200f9f7a056421b2b789a5056de9201181330e39976092946d00fc00200f815a08681327b980823f18446915824e0e3836e102942a602981e9c889f90dbc24e7b980827b38bce915831e0db94220f991a27ba954d0f9cfc617b89062008eb67b38bce2cf9fa27b6862e3c38dba34f98163ab8ea21dda16a12b84926d2436f3ad8ad20c78c0a09fa2423798b2a18ba25a46091927bf911640690fa7ba83562c18a026224133000813202083e67a5a09609980560aa825a0e384b20db99fe61d8e3601ea00a1d590ea7bfa0b6516a4a65c5436f2f6836e61ca2423798b2a2d9a25a64089ca51544b30b487da81088569aa43e70f9987602099fe38d845a55343e70e380822f683e612c84be27298723ad8e360db8b6a3748266199850385fa6f912fd496509943216e44b3020838e0f9987237485ba810884e85843e72f6827e8908de60db8b6618b91827bf9eea51089ca62d4133000813200483af0e3949d04cc0022f980122b783ae0e383e604c949a5088e361d38dd689688524ff43e77a582d200487da810885613885e600a949a1cd94210ebc0120e383ae8109432508874e51084be51543af0eb884e526874e50843af51094124fe88521d3421b00f821a3f19ee602082a60eb953e0f9827e1f687467d987ca38a8daa151a45613f850201d95a26b49be62839bdd0ebcfc60e3953602083e68908de61f68b2a2d9a25a558a2b24e5421b54d803e0e3821a0208e220a9827e0eb95ce89aa00a6f390ea1f69efe82d95710ebc27e2f6a242379899a0db8b2a89687da55b421b2fa80124e893a61d38802210885221393964e293921f685d212d8792189a3221aba32a142415b61e800200f815a3f1821a8d6838e0eb84470b48e4e82588de95b8c4680b43af3f1a35a0209f5e0938dae0eb98e652b99d664d85fe272a77a66c892274c43af3f1a35a0208c1a2f3831e37983ae17b8906200954e70799290ebd44a5179432707424f1f6a042111421b00f8fc6575838e4ea80127d2a2b202082a64f795a63799bf286f9bdd056c00200f815a093821a020827e38883ae7a5a09601582aa09684b26819a029b1992912cc7da215865e23d84d21e443af0209a02553a4c6116424f0e38001056c03e57495d60e393aa004808238882a64f7899a9b187da55d403f0119836011803e186824e17c997a0b4815a0e3804651b99667efa2422d9993d056c35a0568257011838e51b424f011861a3f282563ad8be60c78c0a011a35a6e78e22172862e695827e890918246491160db8b6640690fa65083562c19dda093432b8d685c9095d9820929cb9093ca02655415b1a1878100fc046056861a65e838e5538be60c782be7ba884e38f91a246991aa46b900e7b6907e438902e18b836a37986823728de2194824e0d586ee0eb803d056c61a056884e553418709f9b79056c04665e838e5538be60c782be7ba8e3e46891a646a91ae4039eda41f90e240b862e8cb86e20da8de619a8dca37886020d5803f011946e65993027d2a5e298a9952657993e05681868644003000803e0958fc21fda3be0bb8531095c04660d803e09580010a2d8ee64f995265797aa3b192a9095c28a09584e60bb804609b860665d8046186875a15da6d262f8d9675082db6578d725ea42570a280460ca968e095967e12c9e925a142578d680460bb92164868bf23c98f1e90ea31e4518072008802e0b6825618a867618486960e693c27829e2e3a78c2e947432b0a2832a1d683cb0119e9265d432b09b82ee01183ca186832a17284b265d432b2fc82ee2b7832a9b49e0a99ba35a3c98f1e))) (q (q (ReplayFast.packedGroup 6 0x26f80f27d2884e0af9eea38f8eb6659993e65491a24698ad22d9910e36d910a276995e2558aba2a246af22b888508ccfb2199405f9b482fa017806d08ac7b6046405f2b78bea76aa62a78b86ae40f822a08c86be90e8e9e0178c2e30e850e0e181963db81451c3c2ca1c3470346490fa5fc9fd1066d7f29b14153175819a054461739387027a582d218586be57b470f39397ee1c4a3de770468f011944d1a2c0464f04403393840101ee57201e46830e695c9197c38e5b346270e695c515ecbea0a5982a18945470e695cd101c38e51244037a582d21c34243301a121081c8c256141df9dd958501ed53e1ca955501bc07a3ef88ae011997a22f88ae01b807a1819f4a1ea8f963ec868a000407b01b82ee22b807a01181de0819eba1f8823735b9db1081c7e20e28759077c8be22b806e0778fae0bb807a01187fe081a6d210082fa08d873217a83ce15e849a8949e5a0b7838209083763dd8aca1a342370bb912a1ce98a5081c8ae22f806e0778fae1ff807a0118f961978682081824a1d9874247f95ea59185ca17a83ce6e68bea98a840612a42070118545077c07a0118f961ea8fca0008f2e1f99e0a7d286029b4997665f874238d954e62f828901bc8ae01188c622f806e22b8fbe011997a3ec9f4a1ea8f960008e6a22084e501bc8ae01188c622b88be01e80463e588d23eb820682588da1f892a601ba60a08d406f3b883160c482520b38b5217a806e9c68bea0a4975e208915a786406f17a83160c482520b3a09685a932e0aaa35e01b920e077a4b508dd8a660e87225c841df08d824642b81de2b2849a9888cfe323972209295e9236c316099865e1ff86821e685ca9b18665234c8ae3e587aa3f287fb1fe8001231e05656148bf22b804651b88ae22f804681588891d6d6861d69625230d9761d6983522fc8ae22ec04622148af3e58fba226c7ee1ea80011f2c38e5384653164949d15ac38e52644530e293c9082d4a60e396d1081c65256241fb07e9a5e5e341fb08281fa0819a590dfc0be3fe42f70a9827501ecf9601182f622687aa0008fae3ec807a0df87fe114856a1edcbea2b7824a99b8b265a0456b1559b9e388824a5a0a6d20cc9f7622482d60bea7920b7811a2bc834a6c744533e580460bd889a1ea80023eb8fb201e837e1ff958a1148bea2b7a66e2c98545114d83a562826e046437f1ff87aa0009c5e114866501ec2f622687aa3e580023eb87fe01188ae1ed807a1f2411b6e7811901ecfb23eb8f9601e939a8f09eba0cc9f7646e889250d837e0b78e3a7fc856901ecfb23eb8f960e3839a53195327ae83327dd91ba224954a0df82de38e807a15ac5ca78ba32629e85691edc8ae0bd889a1ea8f960008fb201187b515ac56a27a48af1ea80460bd889a3e580023eb87fe1ea80027178887221946d226c2f63e587aa225cfba00042f70bd87ee01187fa65e488b0e695851fce03e64f459b12684071018b35114c24a5a042f71fc87ee1148e6a3bc8fca0118f9622285ca2fa8ade2f98e6a092859a98a9e2e99b96822de993e2ae99521ab84022c9995e55398ee30089de2568e3a0ad8ebe0c8a57668382f602f9a165c786be17a8827209a439222c7f21fb845239a8ef23f280463e5824a16696827fc840238e954d221c38e5a047f31fb845201183ea1fc482712a849a26d8cb207647f30118f96166ce6a561a0960c5879a55382668a985c9164c38e5b2445301184521648fc63ef9979164c66611487f267f445311488261649f4a5264593011838e166a056164482701184523f18826166838e7d2946d209c0463f184527d2a05651b85930e68591114c4520118826220c0463e58fc63ec995265f838a164838e51ba09626f83165539966099828e7baa5ee468958264f487f1f898ed20bd6868159589114c046166a05616484521a288271fb99751a2c0463e58fc63ec997e18bc7e23ad868a5538e3e9b4995e65487aa63b83227ab91a236d812a2faa7f21aba62a099862e17582891a2e6d265799527ae98be0b898ee1e2882e0c8883e5469965166d6c63f19681164d5863f195c1114c4520118fc60fa457b22881ae209859a0599df1100e6d20be98be53282e222798c60ef8cbe164840215e82d636485ea0f38af21a2470f1a8870d20bce4e2b78bea4998e0e78b89aa770482706b9abd205cf0608d90da439817644390322ce40c70319081204e3ba678436f092865e59d967e59e8eb60db480b2b898550dbc36e1ef48072f799bd1fdcb6a3748bd624547eb79c8ff11f2c7ca51d47cf51d94923ada0d67ac87bd1edc7b651c47cb0e6958d1efcbd697147b70e695891ecd0b22a447af007a24d153c42e70f40a732080a6901454b368a4b9083d6ca0e295c507de3f2083854907cc1f207d9a99029ccb28f680a615347a7501948635c94a11e7ca524ec452b24b81d907bc1ee5e141f707d9ced07bc52a07b9b551e3c046500478b01197a907fc1fe88f4783016a4e51b9ce96817810d07ac1ea6b381ee) (ReplayFast.packedGroup 6 0x89c08e1ff87aa000804616e805e091983612fa6d28ac9eba82382da3658c228d69966122876e65e8456a0685a23798226088971e056993e6578dc274184726b044bf011808e1ea800260d85ba09187fe19a805e1d7815612f8c2211582ca3068fe62a78bea9ed99661a2827e65e8de6056993e2f490f643f90ce4078a162e583551a2c0462ada7a692882da17d8f8a0e79af912fc39a1db42470919959023c5ba19a804601b805e02384be26f868a1a9a7228ac99521a4d682659831e301804665e8eb65538e3e0af8ad264f869265746a702384be1a288b91a4cb6695e468b01b85ba0178c225d5845681581120888ace07287e222a44bf01184be561441f383841d12fc606023804616e805e08aa6d28aca35a561848b01199662db8ad23018046553815a64f995e38f82b682e898d107c5ba0178bea80496023ab4327017916a90e89b63ab40e705580dd023c06e0178e4e3aa8ea21a986be0c982f60b4a04e7a78712122808e30d841e28284be27080e63048ba21b9432701195860c98605197c0461b7432701b8e4e0178ea21a982e21c4822a9b4a2b26a8a6b50bdcc1a2e8a2b280b9f660b4a4a69f341130178111091cf9e65441133089e9e81586be9f8406f0919f7a0bd824604480120208ad216e804a017a2b201b83269c899fe1f999a62f490ea1f683fa67886ae64843271fb82450bdc5ba01b99c5044c06e044949909dc2be95d4247199806f06e806d062caee01182721a4406f01b85ba017865e1a2a2b2004808209d818a9c883266818dd267399ae3708e6e33683622039751062c276572865e1a2801202082f616e805e8ac827601b99ce01286d647c90f643390ea435892237482721fb85ee38882a66f6a19684082460628aba0c942f709d865e1a2801202095d61fb8e220bd988509dc65e1a2801202085ba017a2b201b8e363e68276308a7221c099aa2a799e625687ee61d8f0287e836233699c109dc06e3e695c6197868a004806e1fb82a63888f9a020827661d468b044a2ba01b465f1d4806d176c2a6388827501bc06e06ec05e7db406f1ea80021fb861a1ea80021fb81ba1ea85ba01780da01b805e0ca436f355882501bceb619a80462bb87f6971827246490fa176806e8ac836d176c04655f91f28ac957906ec7aa00087ee1ea804604485ba017866a51e946606e804651d8eb647291c62b48aee1fda5c637487ce09c918246488024e69efe43ea7064b48bd21a28d62518831e637978a51a45472778aa28764113017a35a1768546044870e11ac5ba01784560b2a34e0c44113176870e1ed86b61f6846a3bc873238887aa000865e05585460178c222a78c1a2eb808217682ca6d790120c281121ef87e628799a51f9cef23c047bf3be954e61c992217f9b0d1edc7321ad854617681e2017a6be1c38723017975611582ca21c929e0c2470f0e396c5197c5da16e99c5151c5da0e695c111ac5da1ad85ba1ea804a02085467de9a0a4dc99d24dd81561fb987e09f838e5b4a47a11a992e63882af0c882ae80a45471ad85da7de8545176c6b607887aa1c39f7a0208722374873238880023e6875a055865e0178c2202085ba5d584560b288720c283124a79bca8d38ab61769b291d6c5ba67347231ea873200086b61c380821c881567de875a91e987664983225b8475b0e386151ccc7ee1ad47237de85ba1ea99d61fb8702000470f1ad9f7a1c3839a15d470f22686b51c0cf9a67246b7199805e7db805e8d687521ea86b601187021f8838e172968265ea5d201b47031ea875200046b701188891abc3225e244bf7d98e4e0b486a61c4a41212f46a3393977919dcc0225e462f0119961185d6c65b28f9a5b34603391805e3aa45bb2fb805e30645775718f9a572450f0e394d5103cf9a16e44030e293c50c9d9e63e699e908ac04615d9585081cbd6201410376a9e76030c0c2040413364996ca67299e666a99f23b183262d9892236d90b9030c08a0249e01017c04622b805e3e587aa65e8fae1fe406f1c087bd017c06e39a8ef222b8f963f28132561805e030820660d826e0e6822a51b40c31f8805f22b81325618ef201b8e6a3f280c23e587fe63b91fe172840201783e9100c8ae08cd58699b83e904cc8ae3bc806e39a8fca0308f9671787fe63b90b6066996501bc7aa3e588ae08c8002030866665f806e561839a51b9f4a18b406f22b823265f8eb619993064bf87aa3e580022f980c201b80ae42d9ffe7a7996651ba70609986a21af88021c3954e85c91a246991aa4039fa27b690be438a26e04c995205583561f8867504cd97e2fba03e98b8c1664f995e2a78b662568982264878a3f998ee0c887763528355030c0c222b968239a88ae3e58131030c8ae3e587aa08c800203088ae18040c301b88ae1ab872222b823201b92fe561930619989be0b4a4a603c80c2393830a9e8840218586b61a886be7ed88b21c49dc217584ba2bc840e7c8850d1c8c60208c8f962f996825618666553997e302831e)) (q (ReplayFast.packedGroup 6 0x151887d095c256039430701185ba65440e739a805e0ca804603996820178306017a2b201ba0029b49f72111424f09c8e3a1d0824d111c04665e9586077954e657993e374827238e824f0ad8675039c0465a0806e16e805e08aa0562d38c22115a00209380e68d380464c192fe20aa3ee17d954e1e2971e0e783e50c9ce6a58a8326533441f01b805e7179f6e1ff4373011862e63599450c9c2ee2bb85d9089c0461c6418766f8dd2202413338e82be0d841130178c222aea2b216e806e1808e469ae8baa3e08d1a7a68ba2800808e3149dfe3648c2e33e85ea0f39039023c70a306406f16e805e1ea806e023837204c8c228d68a9e020804a089841e00099ce044831e0e281862ae9a0667a89222b489de5729eca36e8bd243a90f65e290ce28442470e394ad044c7aa01785ba02381120dc8132089841e673a35a0208ad20128c225b6963e09f9b7a43a90fe40787da59c8ebe0c8978a0d596b60558aba528422701781321b5818704c811200f96cd04cc37201b808e01787aa089841e0008c228d680820c984be0e281323ad846a2ae87da06195aa6179912111827e210824655341870c78ad22f885465e28186605446b1078226023806e017a35a020832612f838a11c8372508939e09f84466de954e43a908a1f6a02a51442471229b79061d0ea0614133089808e01b805e8d680820c984be0e2831e3088a9e1078be211c82460dc811216e846a2ae87da17b8131122c79643a4133301992667981321228ec621089de25680ae0538815122c9222d9848a571446b4e9942a111827e5119b7a43a908a80a846912fc3260c7808e017a35a0208ad230887aa10782262f88472091947e2ae85923ad9846665827e37984bd164c37209199a912fd78a40290ea46085920d54327023805e8d680822b48c2210782262f882463018372044969212f8aba5b296325ab827e2779b7a43a83261f6966512fc11211c93c5122deca36ea1e6679422711c8c060dc806e02385ba017862612f8226520801230880822ae8ad22d9838a672985256799b609f8de6111895a888954e18190e9089c4be0c7862611c8c060dc806e02385ba01787d608980820128ad22d98c220e2959e9d499ca3ad94822ae990a55399b62108489189c24616e998d181ce3e9a0448b38f82be2569112442a57640c91a6295a56911cc38e11c848a0dc811201b808e017a35a020839a10794d658c844609f954e6de90ea42287da80a966512fc11216e96a111cc38e09181125a443737a4806d091c24611c84be3ad808e01b805e8d680822b485ba012a6be308a2b204487aa4f19482521939e0c79fde5e28372099900a43a9182508835637985933c48a0e2c144bf017806e7a484728ac949d11cc48a11c8246301838e055808e01b805e8d680822b4a6be3088be604487aa5ab94d62779fde09987da59983220c9900a0d5448b04485ba0e396a111cc11201b9e9216443737f786be0abceae3a889c285a42470e68112017a2b210041c75a8838e520411301b808e01781c60dc811211c95c9044c2ae0dc81c6023806e7b38bae7c3805e8d680822cf8a9e7de8112122906210795ca81597561159e9e01580868fa88e629d96f63928e4209199ad122c112023806e017843e2cf41130dc81c604495c90c9cebe0c94113023805e5d5887201b84727a784568d68b3e2ad81124a74373071808e01b9ece2eb9f0e017a35a020837210787da553992a7b498790dcdf7a68142af1d681c7023806e7b38bae7c3805e8d68082071a2b210783720ab8472181954d11ccb3e815822211542af0dc81c6023841e01b82ae17b9ece2eba6d2017a2b27c3a35a020954e38f82b611c87366449fa661744736119fa663f437310781c6023806e7b38bae017a2b27c3a35a0209f7a16e84be107806e0239ece2eb9f0e16e82ae642978261442af071805e023806e2cf923a0dc9f59071c08e01b9ece2eb9f0e017a35a0208472071841e0ab848a508954e51fa5ea514448b02381c6122a47a4e7448b10781c6023806e7b38bae7c39422122954d11ac7da51642af16e9482071c472023806e7b38bae7c38bce2e8805e8d680822cf9f7a16e87aa107843e418839a12f8156553860691e84560b285a27a7846a36b8a7607182662d88e4a10982ae2489b1a6c286da6ba42af61182ae63f46075658ca254d9b7a43a908a80a87da55a44bf672954e614998e567827e379a47a888990a5f890e911cc08e01b9ece2eb9f0e017a35a2cf8ab611c841e1c89422553939e122dfa61f6945111cc08e01b8b3e2ad8c067b38bae7c3805e8d680822b48bce16e841e1c884723ad954e122839a54d95aa27787da55a8322996a029122c39a567447301b808e017a35a1078b3e2ad87227de8625107c7ee02343270c89115091deca3a58fde38a408f01b9e9202342273838326107408f011997e16e866a011806e01787aa0238002089824611c848a0bd8c1a308a7222fa8aca1a4448b181876d11cc75e0e384e5) (ReplayFast.packedGroup 6 0x649488755d90ee55c48838ac8f9655a8272553a2a6649487f55993ad214dfba3a247e71ee800101ccade2fe8dfe8eb9c0a3b393223cda31e98c80723548d5a87f82521b644531f787e61f080023e5928a11444430f7800e0128bea110879520bc38e59a47e7505945e51587d21f9445320b8f9a114482f0e293d1209c38a59c48232c08d9e5e8481750294462cc94a5203c38e530480b4ef838a4e54807516838e59b47ef1fb95411ffc38a58f47fb2188fba24047f74fa93da4fca11e4fb47ef02082a687547df4ea93a64e887de1f9cf9a00047e30e394ba1f494dd1f7d38e1f493a516dc5b654744cb28a84c91f5c38e4fc47cf185841b0e3a2b9028c41a1059e4a330a37e0289e011efd54e4e79406527875e52847b74fb80364f647ab4fe88524ee475f3cc884a421a17100dc7d2000402f469a229007c036007800e00b875d1e5c93604241cf0738e051e0c2d23978a063c6476f9e68d251d7c9d693a475b141851a1318d5d1d5d7d62cc973d1d1ccda63f411714685120f89179008c022045445b0b48e4e4cd87167a59e521169dc11cdcdd210345c701285c5016c28e0c5805a01585d9103c5a60d3840d1ccde161e083150e8c3a2752427b2498af909ac26a09e472b9a1993d1c8d4aa42394410fed92e60683fa7b5471b515945e16994591c3ccfe246a3569ec470b30e8c5e4928e265ff443710d942a1f0941510dc7d210d470330ba3991bae3ee495a5511b9c3c630e83ba3178e1a16e46df3109252192443710d94ad1b6ce4a25946d77e998e11b4cdd610346cf011955e1f0958d1b2c04665687c263a46c78dfa2511afc34e16946b7012a68d07dc1f607f46af1d987425c146a71cfa3951a4cebe91c91a21a2d00e7e89eda0c346775159eae510457715d95c1029c482029464b012a3850b0c04a48f41870b0818518bc66e19243a323a83a1189c04a5df45cf01285cd181c04a89e45b339085b1180c04a1b345db01286d116ec04a1b2459301286c5155ca361d14547012a6e1149e81a5b744ff2b08cc50a7c7de0a744bf0128ab1122de9634e447b1f08e990d9c04a0d9442316e842111ccaea2ef446b01596f5116d17e9014447392912d107c04a52243f3012a5c90f9c04a91943271f08a95013ca0e01341cb2fa9e55070c1ca0be81c1018c04a0f786d201885050c3ceb601283221f09ce27a0a26e1dd85fa36e8d3e12b919d0c1e3ee10582de7f942ef01288f5095d5ca212951d08dc04a465422b0f183c227a92dd02ec73e6418cda02e916e4108479071e23682c418738e873e0fc86e904cd6ea64197c1023d8ba63288ca630406f2b48bd6443405f09982969b18081012c06e7dc808e01b8132391a2c616e805e08d85565d1a17a23988768d69ece308a1ba3aa8d8201280822e88a9e36e8cce7a68e2a3138d922ae8ab629c9e422d88186095831602b81c6268822a5a442570b1a50e0c08f3e149418704c808e017806e08d97467b38ba23918c22155a17a3aa9e9a21da35a86e8d8238a8c4e3648ab67908a7a2ae88e69439eaa16e8d1a8b1818614984fe07e818b06293c5061c7ae50f849296d413301b9f7202382ee0048082017a2b201ba2c616e8236155a50e06181329c885562b496c661c8f02669954e6788c0a09f8b662f482be25698d643a9d6e440413301785ba01b808e0bb823606185569438012020a2b28b1a7220958f0255396ca66a813267942570bb805e01b808e9c885ba08d8186155a50e00480828aca2c655385ee1f6825638e82be9308736617a2f6644418767185569438012020a2b28b183060c3a636061973661698c21d5a085061c04a0619852553827e1ca896d0c3c30e69343070c183250dcce3a11643070e2959d0bbc05e7db806e02382ee526a2c61c342ef023805e8d6823601ba4ae020a2c61f682ee0c1942255394528bd93c50c1d42a516a2e651142ef02387da01ba2c6553838e095d6328b9966508dc7ee023422b0e3947d06ec92266a41130628112535418b0e3838a4e741130e693c5039c38e471408f06e806e023855601185ba01787fe79a80e649781125d1a17a33988023588c1a9c8a2b23088bea2a796820c7818a659804660d993e3d9995d089c04660f996e09f8371062d89e653993a4cf97a5046c04698184e5044d25e79a8046306a7228ac8bea6e785ca5a09976654993e553813265740e701b808e1ff80e62ab88b9039c08e1ff806e01780e610788b9039de6a01182360ca80462bb818a046408f0179f6e039806e01781120238c1a8ac8baa199860285ea1ba3609e421afa17d023c112039806e16e805e023822686e8d8237c86be46f80460e38c1a30891c64728baa2b3a20285e408f044804601b808e86e86be7a79681023c2ee039804601b85ba01799564c294725a1930e20b8156023a002308845620aa3e22b997ae17d98a68d383e65c8411387b822a039804665d81125a040e70178e6a0ca806e7dc80e6011805e0c182569c8a2b209280da64f995e)))) (q (q (q (ReplayFast.packedGroup 6 0x23f8f9600680920178651024c01a07d9665006e7ae7f18019009c0265d2804a009802a2428fba3e588f62008092007833a7a783765d3805f1f0805d0ddc01e009970d0ced5e657d95fa2f987c21a48001009d54e00780920ce96c60b2a2c6966802621c86ea2949e9e01283ee64883761f099fd0ddda2271c870e723846e1189c5a6ff88ee78584ee7279c9a39c9c910cec01e0ce82ca8b1a59a009887229486ea0dd954d017c05e000437781582ca7a7804a1cf83ee6879c721c3835271e9ae233681d280f98fe1f099a9074e09a8d38375009de9e81580560b2804a827a70623da6ce79e8bae00985d218c81d10ced54e00780920ef8e3a1cf96660ce861622d85d25b287c248783a2000433b00780920ef9666012a53a21d8ba295496ca1cf87c20ce43bf01288f6174954e59996ca1cf804a18187c2690a5520ef409302484150ebc38e4f8409302485690d2d4a651594aa19d87222f991a21a29425024c04a007809217488f6242880221d8f960eb88860d2808205b84050ebc04a02485d22428f9623d8876200801e0eb80820d2c34a000838e10d43af0eb873e38e921e05b84b30e3945d0e8c34a020409300780923e58c1a2e8a55255381f60e3804a527873e1f08c9a50141f70e39451024d54e0d683a222d804a07d80822b7a55202441f71cf8e3a12c8832487838e07d94ad12cc35a22d882274d838e0d387190e8c35a10e85ae012a53a1818fba9ba8ba2020a552553873e0e89c820d3838e0fba2a6502443b01288f62428fba22d442f2f9869100bc73e1f08531007c7da810a47a0078ade00b88567ce878223f8f9610b80025b287d258c442f000838e52787d2508441b0758ab61d3402f2a3801e91e802e185841a00a95f60d28036577441b91e802e5b1a47a2a3802e0078ade810a35a05fa5520d788ee55383bf583873e8e596cd0d7cbea0d2842a1cc856500bca8e00787da00b802a2428f960d2838e1ed434b0a5857a1109e7686c417f2fa817e78b402f8108a8e00b417f2468cfe1df89b6580879a3879f29024c09200fc38e501402f15a838e55394062cc907e528802e527401f007855e82584b27a586229d6401f91e801e5b1801e020a47a810803e00a8a8e0d796cd00fc01e81087da23d8862200a47a57c80825b3817e05b9615007c56a91e801e020a0421f6803e2a3841a00a834a0ef838e10e434b091840638e873e89c834a0d39b1505bc16e297403f02088f6200886200f84170e393e500fc03e0efc38e55381f71cf8a5e527416f1cf954d024c73e0fb884671d401f020a47a810809200a801e05b81f60ef96ce5b1a47a0d7d60e05fd54e1cf884a29796c905bc01e91e816e5b1808291e8bda2a386165b38e3680f8d0286c82660d78dd25b2401f05f856a810a47a02484ea3f8841607d83be95984d6020841a0ef802a91ea0421f6801e20088ee711834e0e3842e169949d10bc81a091401f0078eb210b838e10ea47246891a677b9eda41f9f8a205443b21387a910bc246206834e0e3853650343ff6da9b4e10b9b350efc7da2188ee200741f776ba2e20c5417f02484d600a808291ea0421f689f605b8a8e7d7a03e23ba62e86c8792075a58615a8cfe2da831e0e388820ff8dd205f94ad024c7da0248c3a31283be0ee86e65c68cf610a8709024c7da2428f9623d8862200808291ea04202481f65b396c63f8a56610e889a0c5826676b85a657c93c627b96aa963969910ece364f187365aa961602796b107dc09202081f615aa0423f8841691ea5661f688f620087d622683160999dae16989ee33f843a198489b41289ee8b847d738da0421f6890a3e588f621888021f58266169817a0c788860af836a40c91b23d7838e1e948870e394451f5c7da23da042200830a0ac87360c7817a0da902641f974e0e3881507dc7da23d886249c80921f6890a3e588f6218808207d826609187d6206cb6a3749fd277b916280e840507de0423f8a47a95987da2428f9623d88620c5a2e2130838e07d94ae4fc944a1cfa2a507dc34e0e381f6503431b38d8dd2977a0d5024c16e27d87da2428f9623d8862200808291ea04280f8cfe86c826622e80920c4843a0b38415024c9f680fa62e05ba1b209988ba2fb8c162a78cfe02ba4be008a3ea8d7809210a889a0c68bba2068e3222188ae1698b6a5b2817f66a954e679817e52748bb22e8662169974922ec55a9428885226c2663658cfe073814e0f886aa1378eea1e88cca3ac8e322218f5646991aa41f8fee22688af15a96c5226c5a65b2974e205817a4808211221da062f5855a374835e340838e4fc8883336948280f947d19fcf9647f974d0dfcad20ad867e0df99b25a68ec69b48a526668f3236d907919fd9925aa80be9b482fe66e9f963fd459f004a2b2782a03e3e58ba619f954e47f859e672467f2b29de219fa1a5167d1fe0c89a066798ec6167485321485768a0921e57148533eea2b230795c65538dd2565959e21491f116ac8821d1888655385aa) (ReplayFast.packedGroup 6 0xf3836633aa38276b875903ec3ce01285e603e9c4a03a81069c3885a12da2d64be85c5041cc2a4949a360f940fb0f3804a17987fa0d9a37e033a252216a2d6498894d033cce201289b203a9a360a889e25d682522d840cb1ff87ed00fc01a179804a2428f961fe88f621780ba00f800102ec04a00685e61fea47a810890a0738f96016809200087d2508838e58c40a34d985a661e40930f3826299da25203ea58a01084c214285063e3a526948a70d016c0ca936404f8f4801900bc01a0f385e61928b0e93d84bd00ac5da09685b9009c01a17984e1002c00a371401f0a58489006c04a007802600a801a23d886a53f4027012801e0098f9600688fe21a8111009c026007801a012a4020139eba21a82e27f19f0e0bb83827b38bba00b8e3230587ea9ed870617e805a1a0839a571951e0249569016c05a5279406514809320f85e288e405b50393aa51794ae52a87c21d99c7274d8552750404f006804e0e6850d013c01a062403f1f48f4100bca061c54027007886e181401f006804a007802a008890a23d8f963ee8802009802e0e687f64fb93e24fc842e4fa402f006801e00a804a23d885e53f4027200950e4e194ee5448be685c91a24039fa27b6838e52c885e53c908e0c394e9007c04a006801e009802e174802224288f63e5880221c809200f804e0169555024c02e01285d223d8872200890a3e58022009801e00680920e6949e0d28e3a028915e47b9422514842e52840a37bf838a85c93d1024c04e1a5805b20387ca1f0800210b869d013d3964ea93a61f7842e0d2402f553802e009801e012801a1ce805a3e5a35a23f893e0fb804e0e68091013c04a9159ece5bb804d024e2ba526405b00b801e006839a1ef402f5538026007804a006802e3e585764e7a35a23f890a9159ece24f8ba295483ee013956a571959e1f081566b984ea3f8a0826a3404f71c83520d39ae244c9b9100bc04a4e785b601395c255a95c6095802d013c04a7b98fc69159ece23f8ba2954893e0fb9c9e0d4834e6bc91326e54027006801e8108026012804e3e588fe217839a100404f006801e81080260e6801a007a0421ef40270138026553404f0128f96013402701280263f1804f23f885e4174027417885e48e83060bb85ae4e7802657086a6547402701295d2549873e0fb80ba71c959a0d4834e80f9ae28f39b91007c04a006a2c62a38fba9ba8b9e007802600fc39a0e293b9009c08209c804a23f873a0e2839a012880a4f3879e1f083ee71c80a26ed401f8b1905d006c01a007802a008c04a400401f006804a3f188fe00788569d4401f012801a3f1890a17485ae23f8b3e2a79ece2f38ba2915a55207d801e22d893e7a782ca815845607480ae015808605da7b6041a6be0ab94f636e9e161458d3e008949e67281560848fea4328a1a27799e5008c02200981560848fea4329eda2868b823c489de1f09911009c63a64299ce66d87c235c9c95008d54e0fb94521e987c2725401f0069ee607d9ece2e8804a3f1890a174a55223f8bae2ea8ba62cfa45691e81ce009802225da6be7f782ae34aa5861e884d6136801e0ce803e5aa96525ac93ce05583ee0609ac500fcd96221824605e83ee4739b466d09ac635a804d007cfc691e81f6012890a174801e583890a174803d007c04a3f1890a7b38bae2ea8b3e7f782ae96187a2136801e9af85d291e81ce0098ba2954805a0824023012843e00880cd009c04a7b780261068091008c04a902810e96187a213180222d68b5e1d28a9a7908ea9008c31211180560089f1e0b9410f3a88eae2d58e4a33e8d8e2a640cf81c83160c28ea213d810e1d29c41016c04a3f1890a174a47a0739ece2eb8baa9028ba29548ba62cfa456033a6be7f781d6007817e93d84fa136814a1e8825a9618636016804105fc38e05f401f134a3f6007417f91e890a17481d67f781ce902818e27083023ab844696187a21319f1e05f418f24285d291e81d6073a16a0c480923a882c68ed817f0b3818e05f42cf507943a71a948d07ddece2e8804a3f1890a174a5522cf8baa9158d828b18fda3eda17a3469e9a33e9fca9af9fde2709e1607d82ce0ced6160e394090b3d6ca221817a0fb9b3a6cb845e69941f707d803e58341f707d820b4f196ae060817d07dc38e07d817f0ff863a05f41f7063948505fdb463bf9b3d043e7a281c9fde043865a41284f618983de44fa52214540939e8a40a0c5a16a0c4828e3a882ce010a58699540274d79ede10682e60c5401f1cc8eae3a8849285a401b006974a006802a009801e0bb880221a886e0129e962428f960ce950201783ad006c026007804a9008092006886a22b401b7a5a09601282d2181801a05f820a1f0855a07d884220f961107ddd36691869a1c19c8620e854d05fc82e51540930099e96007809221a886e05f808207d86520d7c7ce01741f7024886e21a88027a5826620185a612c967105fc026012a40282582d22b7a35a05f869a23b835d024de960128606)) (q (ReplayFast.packedGroup 6 0x2ec9f4a17b88f620081aa254885a098915a0108af2130850614483e29488eea35786aa347830a05282b205d819e5b1831e0da902a43889c500bc02a00285ee00488f6020880200b8856023820e0189276169827255a406301895c9023c00a17b88f600b885600480822f68b6a200802a2549f4a7a5826602396ca681992682d91a277b8afa06e99c9023c26601785a664a408b002955655c873e214406347f8825014e28255d9222556402f00b800a00485ee23d880200a820e0208dd2103927a5b3403f942970a54487427fc402f002801202085ee23d880200386e600a8bb22549f4a0318cfe00b88b600f9a065d396ca9de805282d91a644987c655340531d198960cd873e757403f00280121b98bb2031808200f970e05b992900fc00a004808237484f27d286e62ec85ee01783260c2831617e82c67ed841e1808af212ea4f662a402f00284f200486e62ec80c606a9f4a2548b6a2b485ee23d8802216826245680422bc84c214185120f88d3e9488d5e3ba8d1e1aa814a0c2817606782b200ba2a25b28c0a0c7836a409902a449907e44290e202381321d58b32256972d00bcbda374911e5b3831e0da902277b9eda2619fd100ac00e0028fba917400f00285ee242800a17b8f960048fba23d808200a802e61f963600087c2606885600391a20e2834e77b953a2549f4a6129b7a615402f00a987600280123e58fba02085ee23d880200a802e00086be032402f2da800a254987a169831a099850100acfba3e5801e00d99fd007c00a004808217b88f600087ba0dc80365538856649401b6e9862e19c86466df400b7de8009003d87e58d98067ba9881002c01a179802200685e6002823600f400b006800a0f3804a179801e00a802e8b1a45a23d88720138ade003844278ba03e98b836e962805285982fa1eba0da32b402f006800a179a45a00a801e006800a0f385e6018802e00384423858109013c3ce01286de014a70e0d980ce1b1402b007802a002401f006800a0f3804a17982ee007a47a42d82ca21c86de9e98051007c01a179800a91683ce013801e041404f00685e6002a45a3ee805a012a0420738091009cf96225400b009800a00685e6012890a3ee8f9600098761ee9925009c01a179802600fc00a19440270128b49002c03e8d6801a00983ce179800a08d803e2b78fba3f18442003861e0138856219801e0739e2e80f808a962a166459a591013c04a8f4402700fa35a00685e60028236012a4023f18fba00f8bea2b7800a012801a17981ce00980a28cf804e02e8bb6030a2da0f583d245980ea76b8d2614486ba13340eb80fa62e84ea59203e40bb78b81ca3108e5602e83d204080ea2ada54d040def22fa8ade79da62e14a810203ec6fe129404f012804d030cbea00380c284e859a12a40bb4518bea00380c20408d55028c0263f18fba00f800a012801a179a0967a582d201682920a1a25e23d9e2e962804202283d611f80a2794854a1c440a378b8bea2b7804a90e8e9e28a8a2298b816214481422f286863108e5625c8469022cfba00f8bea2b7804a00685e60038162132850689da43a1de86ed00fc01a179803e916801a179800a08d808a012a401022cfc6022801a00f83ce009800a01285e623d80a2941899e0fca4e28dfa03e8448d55028c5da16e9a361be86f61bc8056828408b3ee8fc60068026020800a01285e67a588f6099880202285a622b408b156835e64a403f012801a179890a3f18fba3e58026002804a00685e623d880221a808a00f839a114408b3f18fba3e580827a5826600d80a1009c026002403f00087e21f7400b02e800a00685e6916400b00f80ba00683ce002801e2b785e63f18442003861e03e9e2e80f836e484a592022a111042c10a03e402f00685e61108fc60f3801e90e864a00b8c420769211042c61e2b783ce1799e2e80f836e48485c296440fb2b783ce16482c279d825e9649211007c04a007400b00680ba179a45a00680ba0f3803e01285e63f186de04288f621c80529c3a03e0d9800a03e410b02e803e018c10600683ce3f186de01285e610e88f6042a37e8e0810e8449e2235585720189a35043c01a1798fc601288f6042a03e03e9dae0f68572173410b0f385c60d9a581041cfc61b9801a0f3804a179a676122843a016828203ea62e0be80423e384ba17340fb00683ce17984be93da4e219240bb012801a17980ba24240eb2fa8ade01281ca4518c4e369a4f6051821a144400f2fa804a03e800e1e540d31f0887e60685a660840bb3ee8f9600f803602e40c32b7804a79d8b0e2eda51a903a2da1338a268e640bb00087c260540539c38cf231d870100fc01a179802202e803e00ac01a0f385e603a802a2fa84424848b3632a8cb2030849900ac01a0f385e600a9c4a034805284483f25f2402b0f38366842a37e00aa1129a4894e89440eb00683ce17980ea110a03e03ecbea01289e61db810903ac01a0f3804a17980fa23e9dda0439c4a9c380ea041410f) (ReplayFast.packedGroup 6 0x2180d9015c046017807e0158fba71798ed015c2ca3e580623ef8fc665f92fe03698ee7ae9e7e3f9a44a55388025ea8e3e83491aa4388086098830a024a05601580de058995e02789821fc9951021cf9600dc03602240630b28f96002997665f8fca63b8e362fc83327ae9e7e3f9a44a3b58c16553880205d8a9e018808a0dc99662b7861229b89da65782da8558a61018cfe65ea9e7e2008bf20b2a44a7ae83324bf804a1778262037a0567a7808601580620588f3a657a5860279dd2356995101fc046016405f0118006016c00a5a040073e580063ee8fae3ec9976036805a0229e9e42d82669b185c9016cebe4bf82ca01f9182464908a43ea00a6598bea82481420e1954e44e97a9001cf9600187e602240070b283223e580063ef8fc626f830a9e8997e4bf80da8158092054996609980563018ec62f987c203788022b4805a468900e7e89eda44383561dd8f0e276814e05584ae34f8422654405b4bfa1728348f5a5538e325fb81320b640070b28f96001997e6808fc2681805e0c240070c8876a3e58ec6001800a65d92fe3f28b1617280965539eae46891a644980ae64f990601640af60ca03e6578db665440972c585ca2f6800a65d8b6a2fc8c162a78e364bf82ca064a0967a5810a02480ae09980565ea80de044a23a19e85f60e7877e46891aa77b8fee2bf8dba0259a321a6835210a9c620849af6137853a05b409739d872a60ca03e02582da73740073b1804a3e580067ce81928259e9604185ca165826601599764bf8fca2da8bda5ea8e360248bf220f8f5630591a20449dee17d839e1df813e2bf40073b18c060c8876a3e5954e20d9eae46891a67e89dee449907e0ec87761dc860e182800a65d92fe3f28b161728ad22f6910e0488d12001805b19e805a22a8151001cbda2da9302061990680ea02264f8dda335a03e001826a09e9951016c2ca038830a01682820709f4e00e413f04f9cd105bdcb672a8e7672c411734b804100fc03e045416300f81bd054c03e9c1414700f8151050c03e0cb413300f9185044c03e149410f00f84fd042c03ea01410700f9011031c03e031410300f81a503ec03e0a740ef00f882903ac03e2bc40e700f8cdd034c03e06540cf00fa201032c03e7c740bb00f9fb5028c03e394409300f9ffd023c03e3ba404300f8c6100ec03e010402707a80dd003c046003800a4a8808e471809200e800a01292a20f18fae3ec93124c2a5ba1f48dd65ff9d265c6838e00992164b185fe08a409300291c60e691f9023c00e00292a27d29f7202e803a98a8fb25fe400f00280464a8804a0f083c600392160238f9600087d21ee93124b783323ce408f00292a200ee35a02e400f002804600e930a02880924a8800e4c48bf20cf80e500ec00a01192a2012803a005808e5ff82e67a48f9600d9311023c08e00280464a88bea37f93127fa8035030c17214540bb01283ba00e80160f182aa02383f5028c00a02840930028092028c0464c6409300f83c20f1804a20087920028c5e315803a005803230e80464b7883610492c5006c01a193408f3178c3a38a9e92389408b011800a60d408330aa33501ec04a2249eed018c03e0f0a245014c22e145403f002803d013c48e3aa403f011930500bca32775402739782d239f9f9a22780464c292160e391c6008cbea0cf401f01192fd003c7d21b4400b7de804a00285ee008802667f800a004808200f82722db85ee003a2aa21e887221a885e068806200b80a20098022242801e0139a060d68e361ab80520c8867e167837e636405300f800a003a2aa21a85ee21e887221781a2018802e0288022004890a007804e00986ae02085aa5c5403f00285ee003a2aa21e887221781a2018802e0288022004890a21a801e013802602095ce022950d007c026002801202085ee00380222428f968aa886a217887a00f8b6e014801e0fe86d661f401f014800a004808200f827217b800e8aa885e21c887a068806200b80a20a980269b48d962428f9621a801e01e84866ee4053009800a17b800e008890a3e5a2aa21e808d00fc02600285ee003a2aa217887221e81a2018802e02880220248909009c00a17b800e8aa885e21c887a068806200b80a20048082008a6d22428f962008a5221a8bd6009804e014827200f8eb616980ba1a291a220440bb624875e5c4403f00280120208026003a2aa21e885e21c886a20085ee2428f960088062068802e028804e0148272680803e9b1876616a405301495c205b927653c40535748052544402700285ee003a2aa217887221e81a2018802e028801202080220098909028de9e81582ca7ffa73603b935a085857d024cf96573801e54f408f682801e62140637d28009009cf96200802600d80d100bcc3a0ee8c560ba400f003800a17b802100ac31e98f400f00285ee899802e609802e00a800e00285ee25480122ec9f4a02086e6031a77a01899fe5d28cfe64887c266999c62489cea74e846e761406300284f200486e6))) (q (q (ReplayFast.packedGroup 6 0x2e8800a00c804a01d8512023c58277f808e07e80dd024c4923aa408f1608a8604e914901dcfb23918eaa9ae8bee00c80520198172049a1ba01b80822fa8f522ea804a2eb84de1e8807601e8d6200284921208cee0238d862b39d62011809207c806276040931b28db21f48225023e6ba2fa8bee00c80520198172049a1ba01b80823d48baa0128bae13787a23ec9f56002806a9dc8046001839a005c0161a3406b22986a2197405301b80829ae8baa01e8bea3ec80727d58bee002803286e804a146850a014812e01aa2e23f885828e69dfe79a8962109808e31e849a790408f10c84a219e408301280ad01be6ba2ea935201e40330ed800a3ec8c1e7a48d1a027a1ba391804a01b8aae8ac872e9b4a6ba2ea807a396808238a808e3aa83ce00c408f014a39901bcfb23079e92346809e012806e023850a9ae8baa7d5858201e408f3ec806e86e800e32581020238582026408f86e8c963ec806e3079e92346809e003804a144808e37c898a026408f019806e06d9e923eca1ba391a48e96c8c42057811a8aca17e11c809101bc06e3eca72101bd3163ec8c1e7a48d1a027a1ba0038e46012811a0bd8c1a2298bae3668e5a0208eaa163806e1428f52023409f3ec8c1e0279e9234640af2fc8ec9027cfb23088fb2391804a08b8aca2aea6ba2ea807a15b8e5a0208eaa163806e60b8515026e36201e405334b8d1614240333ec804a7d5807a7909f261508c2e14285828e6402f1f09979005d4761e387c207f400f00383c20ee8fb20128c66005a546142802e34640170038c660f083ba3ec804a0058c1e3088d1a01440170038c663ec804a9b983c20ee801600c8d1a030407b3eca179008cee201e40130048021025c00a092406f0f0806d010c3c636a8041024c00e03e40872f9847901cccb614b406f3298115018d4925188922519403f026a30d00ac04a24a400700285f1000c00a00f8002001802a2fb839600d403f0018bee0028002222838e00dc0563064007002800200180da011888a0e3803d00ac3a617c400700a80460028002001803665481565a0801e078839a56180567a78c229e884568f3828e03b81c20e785f66bf402b0e38001001c38e186802a5a080069c58751001c0062f68ad23e5861a007839a7a48c2230695860368ba22fb84560b297563ad995205580628158aee0129bca8d39b22056a7a61b689c219e81366c99ae61129b15018cf963068bee65484563088a9e1f087d23bf834263b808a5dc82627a7828e058995d001cf9601b400300280023e58006037861a018806f8d68129018cf9600a96820189f6e1d440633e5a2b264f8b669b4995e2568c1e65489de2f68c062b49e9230680da2eb8eb60d18f4e0b6a08e62f922663b954e17c83220ada57500acf9e3e883ca03640071868f96037a0a604a8006307802a0368eb63e782060c7a1ee30799522b48c0a9c8a2b20bd995e64f954e277895a2d98e3e09d402b7a480071d486662fc833d000c00600280de011802a00285f2012997e018808a000826e1ee87d263b997a2fc8fbe83ea74230780726eb8a9e2ae993e654996634f8f7a65740630189e9265e40631908062553806e7d2995101bc38a5a0a6d26578be63ad8c0639a804a277806e5eaa08e06b98ee0c887c27ab862a20d91a21839fa27b6910e7b187768bf86e2684811e1c7406f0e296829b4995e3ad875e82a840a19e993e468a62a2b280f677b99661629df9018c0626598bea01ba62a499406f018a66e65940633ad9f4a654838a5a0a6d27ae98be65798ee1e2832220f951900ac00a0129e927d280da007804665f99523ad866a00d89be9e8809265984f25a08ad20c7802a5538e4e8259e9692980d603c826664f9b7a43a978a6578aba051810e22c845900ac31e65f8eb63019f4a654884e38f82be7ba91a246b8db601b902e65789da00a8aba2a2817603a8c1608e823e25a87b22eb80ba1759e6e05240070028006037403f0159f6d001c0622fc800a78286660928086011968265f993e00fa6d23018e362dc995e25680961728ad2001878a0b6809e05a8289025c24a5a0a6d2657814e4bf8bf2782804a99b9e2e384a3066548a9e90e80d22f8891e155880277a9dd2431a54263b403f199824a2fc9e0a5a0997e64fa6d23018e362dc995e256803e1728ad22f680061e282da025809f7ae85de55385f20ad884a44191ae3d7409730198ee0a283223b1a23a2b191a24438d5a2ff400782398be63b954e09095860019f6d00fe6d24bf8bf2782804a99b8e122e4872690e8e9e0a6a1fe30a8c320349dd2145828a158803d021c00a199824a2fc9e0a02280465a0997e64fa6d238d800265787ba63b9de67ae878a0b6954e2128f5e0dc91aa17290e299ba192654406300280da3f280de199861a018824a0ca85f230884e65d5845620082220ae85a5018ce368ac8c1e092832a37480629b48046654815a64f995e7fc836225682f22a8a0bd018d6925a096a21d89f19017cfc63ef8fb2) (ReplayFast.packedGroup 5 0x3e5803a30684562d38ba22fb803e1688052248807a199800a9f18dd2148808255383ee38880ee0194037003801a172801606680a9006c35a2fa80360028bea00587c22f98ebe0c8804600380268d68f96012804e010946e9b4801a0018666654995e5538b7602f80b20778c0225689de0ad81c638e80667fda57637385ea02280721c983aa0234043010804f002804a8d68f962fa8016011800e009800619999522dd801a55381de0ad81c60e68dba51b9f2a7cba6d22478266657a61a3ff82fd006c2e22278019012c00a0118231010c02602d800500ec00a4bf402322782e25d5801b63183820108379005c0460028022006946e00e9f72005401b002822a008804a2249e7e0e6800a563801a127404b002803b7dc98f5008c02202b402b00298ed008c0220119c5e001800a0fa40233bc80ae005c892026802a01283323b8a6d24979f4a8239eba7dd89ce46e80d20b5a33205982de0138586396803a948802202786b6087801601940af002804663b40ab00380a70028665009c046002993d006c88e3eb801a1518c8600940432ee8041028c00a03640273b88025012c04a3e4409f0128519026c04a27540930129ae5023c04a68640830129d8901ec04a72240770129bcd01cc04a68b401b0128bf2006406f00280dd01ac05630840670028679018c046014c00a654404f06c81ae8ce8fb2365402f011802e63b40170059a8601380aa69f404f119844d00ec63e18d84c20f78039005da861188015010cf72987403309f85c9009ddde3e18d16028401b3eba4dd005c44a11d9a71003c00a3ec8c223918fb20038032005806e17d806601e806a36080ce16ca3723aa8cee250a1ba35d8d7e0328042013805229e808a012801a4cb9dae009807201d865669f9ada70e806270b40776c09aa67449d1a018c202235806101cc64619b9a7a7089ad67069b3207988ce018401b0069ba501bc0163eca36215b406b3ec803200585f63918c22881843d019ce463b68ede0398ea9014c4963aa401700ca1ba0038fb2391804a002806e020a6ba2e88baa2eb8bee2fa9f5601e805237c8e0a26280ce01c8f521b080163aa85be02985121e8806659281720f3806a7a780fe07b839a1b34073146850a04b878676b8591005ce463d48eaa16f80a614487a2592804600540539ae8baa01e8fb27d58bea2e8806e020800a00ca1ba391804a01c8052024807696c808e1ac40773918fb201480929ae8bea01b80822ea807a01c9f56)) (q (ReplayFast.packedGroup 4 0x118006000802e0028022228835a0159755002c002002851e00b8a7e001400b00680020028016007400b006838e000800e001802600681820048c02293851e011805a01582ca7178c227db8c1a5d59dda115a35a00a800a2a780a22e88802018964a17283223af803e27781562b48db60248086436853e8b74027001804600d802600c8ab600b835a01a40370008976005802f006801f0e3807d001c01a0e68005006c06e004c0027dc8002028801201f80160068f960158006003881e78280a65538bea1d08e3a7fc8039006c002004807e8ac8015004c01a0e280a200080120038f96010401300080aa00183927d280620078c229c8a2b20048a9e00b802600e895a3f580c600d401b0e49f4a012801a018404b3e5805e010c096029402f0118031002c00a00b403b0028129007c00a0074037002a68500cc00a657402300297a9006c00a27d808a8d6a2b20099f6e00080da00387d200c8e226e785ca01d89222518081005c00a7dc804665e800a005800e006802200d866600385ca47f800500dc00a008800e00685ca01180263e5800602a8dd20e6946e800a6d2553824e6574023002800e00685ca00587c20119f7200982ca0088036) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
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
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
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
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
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
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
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
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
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
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  intro h14 h16 h56 h78 h86 h92 h108 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s30536 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 11 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z970,(zp true [7,22,31] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1572,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,18,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z189,(zb 42 0 (by decide)),Z189,Z189⟩,⟨(R u86 Z1139 86),(zp true [11,19,41] [] 0 0 (by decide)),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R Z1675 u80 80),(zp true [28,35,59] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2680 u120 120),(zp false [23,30,57] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u16 Z364 16),(zp true [11,37] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1257,(zp true [14,22,26] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨Z1950,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z1950,Z1950⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨Z593,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),Z593,Z593⟩,⟨Z1404,(zp true [19,26,59] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨Z2179,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2179,Z2179⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 19 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(zp true [7,26,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1588,(zp true [25,31,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1162,(zp true [11,25,62] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1778,(zp true [31,35,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2742,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z2742,Z2742⟩⟩,⟨⟨(R Z404 u80 80),(zp true [14,62] [16] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,(zp true [14,26,28] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z1991,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1991,Z1991⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1423,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,18,33] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1019,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1019,Z1019⟩,⟨Z1610,(zp true [25,59,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z310,(zb 61 0 (by decide)),Z310,Z310⟩,⟨Z1189,(zp true [11,31,41] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1843,(zp true [31,59,61] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨Z2831,(zp false [29,33,39] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z488,(zp true [22,41] [16] 1 0 (by decide)),Z488,Z488⟩,⟨Z1323,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1323,Z1323⟩,⟨Z2038,(zp false [3,17,51] [] 0 0 (by decide)),Z2038,Z2038⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [7,11,14] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1493,(zp true [22,26,59] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩⟩,⟨⟨⟨Z172,(zb 35 3 (by decide)),Z172,Z172⟩,⟨(R u86 Z1076 86),(zp true [11,14,28] [] 0 0 (by decide)),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R u16 Z1631 16),(zp true [26,37,61] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z343,(zp true [7,28] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z1882,(zp true [37,41,59] [] 0 0 (by decide)),Z1882,Z1882⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [25,61] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1353,(zp true [14,41,61] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2088,(zp false [3,33,54] [] 0 0 (by decide)),Z2088,Z2088⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,14,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u14 Z1529 14),(zp true [22,35,61] [] 0 0 (by decide)),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 13 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z982,(zp true [7,25,26] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1576,(zp true [25,28,31] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u112 (R (R Z2482 u108 108) u111 111) 112),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2482 u108 108) u111 111) 112),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩⟩,⟨⟨Z193,(zb 42 4 (by decide)),Z193,Z193⟩,⟨(R u86 Z1145 86),(zp true [11,19,62] [] 0 0 (by decide)),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.2.1,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z376,(zp true [11,61] [32] 0 1 (by decide)),Z376,Z376⟩,⟨Z1279,(zp true [14,22,59] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z1964,(zp false [6,29] [40] 0 0 (by decide)),Z1964,Z1964⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(zp true [31,61] [16] 1 0 (by decide)),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R Z1410 u92 92),(zp true [19,28,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2203 u108 108),(zp false [5,24,63] [] 0 0 (by decide)),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 20 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1000,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1000,Z1000⟩,⟨Z1592,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1592,Z1592⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u14 Z256 14),(zb 56 0 (by decide)),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1166,(zp true [11,26,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1782,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1782,Z1782⟩,⟨(R u86 Z2769 86),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [19,28] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1311,(zp true [14,26,61] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2008,(zp false [29,63] [40] 1 0 (by decide)),Z2008,Z2008⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(zp true [41,61] [32] 0 1 (by decide)),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1427,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1427,Z1427⟩,⟨bk107.1.2.2.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 28 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1031,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1031,Z1031⟩,⟨Z1614,(zp true [26,28,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.1.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z321,(zb 61 4 (by decide)),Z321,Z321⟩,⟨Z1193,(zp true [11,31,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1859,(zp true [35,37,61] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R Z2836 u120 120),(zp false [29,51,63] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z500,(zp true [22,59] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1327,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2046 u111 111),(zp false [3,18,51] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(zp true [7,11,26] [] 0 0 (by decide)),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1513,(zp true [22,28,41] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨Z177,(zb 37 4 (by decide)),Z177,Z177⟩,⟨(R u86 Z1122 86),(zp true [11,14,38] [] 0 0 (by decide)),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u16 Z1639 16),(zp true [26,41,61] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2636,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z2636,Z2636⟩⟩,⟨⟨Z349,(R (R (zp true [7,55] [16] 0 0 (by decide)) u56 56) u120 120),Z349,Z349⟩,⟨(R u86 Z1229 86),(zp true [11,59,62] [] 0 0 (by decide)),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R Z1888 u108 108),(zp true [37,59,61] [] 0 0 (by decide)),(R Z1888 u108 108),(R Z1888 u108 108)⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1359 u92 92),(zp true [14,59,61] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,9,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u86 Z921 86),(zp true [7,14,62] [] 0 0 (by decide)),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u14 Z1538 14),(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk45.2.1.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z986,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z986,Z986⟩,⟨Z1580,(zp true [25,28,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(zp false [17,24,63] [] 0 0 (by decide)),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 44 2 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1149,(zp true [11,22,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1742,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1742,Z1742⟩,⟨bk113.2.2.1.1.1,(zp false [24,29,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z386,(zp true [14,37] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1292,(zp true [14,25,28] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z1970,(zp false [18,29] [40] 1 0 (by decide)),Z1970,Z1970⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [35,41] [32] 0 1 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1415,(zp true [19,31,59] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.1.2.2.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 23 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1004,(zp true [7,31,35] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1602,(zp true [25,38,59] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u113 Z2521 113),(zp false [18,23,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u86 Z283 86),(zb 59 1 (by decide)),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1176,(zp true [11,28,35] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,38,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2787,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z455,(zp true [19,59] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1315,(zp true [14,28,41] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2020,(zp false [3,5,29] [] 0 0 (by decide)),Z2020,Z2020⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u16 Z730 16),(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1432,(zp true [22,25,31] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1038,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1038,Z1038⟩,⟨Z1618,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1618,Z1618⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,39,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z331,(zb 62 1 (by decide)),Z331,Z331⟩,⟨Z1197,(zp true [11,37,61] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1863,(zp true [35,41,61] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.2.1.2.2,(zp false [30,57,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zp true [25,31] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1339,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1339,Z1339⟩,⟨Z2050,(zp false [3,23,51] [] 0 0 (by decide)),Z2050,Z2050⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u108 108)⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(zp true [7,11,59] [] 0 0 (by decide)),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1517,(zp true [22,28,62] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 63 0 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z181,(zb 38 3 (by decide)),Z181,Z181⟩,⟨(R u86 Z1129 86),(zp true [11,14,62] [] 0 0 (by decide)),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1647,(zp true [26,59,61] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨Z2664,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),Z2664,Z2664⟩⟩,⟨⟨Z353,(zp true [7,59] [16] 1 0 (by decide)),Z353,Z353⟩,⟨Z1235,(zp true [14,19,26] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 57 0 [61,49,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1383,(zp true [19,22,28] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u86 Z927 86),(zp true [7,19,28] [] 0 0 (by decide)),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u86 Z1550 86),(zp true [22,41,61] [] 0 0 (by decide)),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u45 (R u14 Z2338 14) 45),(zp false [9,51,54] [] 0 0 (by decide)),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 14 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z992,(zp true [7,26,28] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1584,(zp true [25,31,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 10 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1158,(zp true [11,25,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1771,(zp true [28,59,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,33,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z398,(R (R (zp true [14,55] [32] 0 0 (by decide)) u56 56) u120 120),Z398,Z398⟩,⟨Z1302,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1302,Z1302⟩,⟨Z1985,(zp false [23,51] [40] 1 0 (by decide)),Z1985,Z1985⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [37,61] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1419,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1419,Z1419⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 25 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1008,(zp true [7,31,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1606,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1606,Z1606⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 59 4 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1185,(zp true [11,28,61] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1833,(zp true [31,41,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2807,(zp false [29,30,33] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u14 Z472 14),(zp true [22,28] [32] 0 1 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1319,(zp true [14,28,62] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2028,(zp false [3,17,18] [] 0 0 (by decide)),Z2028,Z2028⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨Z767,(zp true [59,61] [16] 1 0 (by decide)),Z767,Z767⟩,⟨Z1489,(zp true [22,25,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨Z156,(zb 33 2 (by decide)),Z156,Z156⟩,⟨(R Z1065 u22 22),(zp true [11,14,19] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1622,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1622,Z1622⟩,⟨bk113.2.1.2.1.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z335,(zb 62 5 (by decide)),Z335,Z335⟩,⟨Z1206,(zp true [11,38,62] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1873,(zp true [35,61,62] [] 0 0 (by decide)),Z1873,Z1873⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z512,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),Z512,Z512⟩,⟨Z1343,(zp true [14,38,61] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R u112 Z2077 112),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,14,22] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u14 Z1522 14),(zp true [22,31,61] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,24,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u112 (zu 63 1 [62,59,47] (by decide)) 112)⟩⟩,⟨⟨⟨Z185,(zb 41 2 (by decide)),Z185,Z185⟩,⟨(R u86 Z1135 86),(zp true [11,19,28] [] 0 0 (by decide)),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1666,(zp true [28,31,59] [] 0 0 (by decide)),Z1666,Z1666⟩,⟨(R Z2675 u120 120),(zp false [23,29,51] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z359,(zp true [11,25] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1244,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1244,Z1244⟩,⟨Z1939,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1939,Z1939⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z573,(zp true [28,62] [16] 1 0 (by decide)),Z573,Z573⟩,⟨Z1397,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1397,Z1397⟩,⟨Z2175,(zp false [5,18,63] [] 0 0 (by decide)),Z2175,Z2175⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z944,(zp true [7,19,62] [] 0 0 (by decide)),Z944,Z944⟩,⟨Z1558,(zp true [22,59,62] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [9,57,63] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,(zb 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 11 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z971,Z971⟩,⟨Z1573,(zp true [25,26,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z190,(zb 42 1 (by decide)),Z190,Z190⟩,⟨(R u86 Z1142 86),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [28,35,61] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,33,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z367 16),(zp true [11,41] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1258,(zp true [14,22,28] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z1953,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120),Z1953,Z1953⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1407 u92 92),(zp true [19,26,61] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2180,(zp false [5,24,29] [] 0 0 (by decide)),Z2180,Z2180⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 20 0 (by decide)),Z35,Z35⟩,⟨Z997,(zp true [7,26,61] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1589,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1589,Z1589⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,29,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 53 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1163,(zp true [11,26,28] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1779,(zp true [31,35,61] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2751,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2751,Z2751⟩⟩,⟨⟨(R Z405 u80 80),(zp true [14,62] [32] 0 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1308,(zp true [14,26,31] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z1993,(zp false [29,30] [40] 1 0 (by decide)),Z1993,Z1993⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R u14 Z676 14),(R (R (zp true [41,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1424,(zp true [19,41,61] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨(R u43 Z2225 43),(zp false [6,18,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 26 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1021,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1021,Z1021⟩,⟨Z1611,(zp true [25,61,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z315,(zb 61 1 (by decide)),Z315,Z315⟩,⟨Z1190,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1190,Z1190⟩,⟨Z1847,(zp true [31,59,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2833,(zp false [29,33,51] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z489,(zp true [22,41] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1324,(zp true [14,31,59] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2041,(zp false [3,18,23] [] 0 0 (by decide)),Z2041,Z2041⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [7,11,19] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1503,(zp true [22,26,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨Z173,(zb 37 0 (by decide)),Z173,Z173⟩,⟨(R u86 Z1077 86),(zp true [11,14,31] [] 0 0 (by decide)),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R u16 Z1633 16),(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z344,(zp true [7,31] [16] 1 0 (by decide)),Z344,Z344⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨(R Z1884 u108 108),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [26,31] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1354 u92 92),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u112 Z2090 112),(zp false [5,6,18] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u14 Z1531 14),(zp true [22,35,62] [] 0 0 (by decide)),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk109.2.1.2.1.1,(zp false [9,29,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u112 (zu 63 1 [59,47,31] (by decide)) 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 13 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z983,(zp true [7,25,28] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1577,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1577,Z1577⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(zp false [17,24,29] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 42 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u86 Z1146 86),(zp true [11,22,25] [] 0 0 (by decide)),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z380,(zp true [14,31] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1281,(zp true [14,22,61] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z1965,(R (zp false [9,27] [40] 0 0 (by decide)) u92 92),Z1965,Z1965⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(zp true [31,61] [32] 0 1 (by decide)),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1411 u92 92),(zp true [19,28,61] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2204 u108 108),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 22 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1001,(zp true [7,28,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1599,(zp true [25,37,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u14 Z262 14),(zb 57 0 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1167,(zp true [11,26,61] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1784,(zp true [31,37,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u86 Z2778 86),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [19,41] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1312,(zp true [14,26,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2012,(zp false [57,63] [40] 0 0 (by decide)),Z2012,Z2012⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u14 Z696 14),(zp true [41,62] [32] 0 1 (by decide)),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1428,(zp true [19,61,62] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 28 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1034,(zp true [7,41,59] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1615,(zp true [26,28,61] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z328,(zb 61 5 (by decide)),Z328,Z328⟩,⟨Z1194,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1194,Z1194⟩,⟨Z1860,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1860,Z1860⟩,⟨(R Z2837 u120 120),(zp false [30,33,54] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z501,(zp true [22,61] [16] 1 0 (by decide)),Z501,Z501⟩,⟨Z1329,(zp true [14,35,59] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨(R Z2047 u111 111),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u16 Z785 16),(zp true [7,11,28] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1514,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1514,Z1514⟩,⟨bk45.1.2.1.2.1,(zp false [9,18,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 38 0 (by decide)),Z178,Z178⟩,⟨(R u86 Z1124 86),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u16 Z1641 16),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2637,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z2637,Z2637⟩⟩,⟨⟨Z350,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z350,Z350⟩,⟨(R u86 Z1230 86),(zp true [11,61,62] [] 0 0 (by decide)),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R Z1889 u108 108),(zp true [37,61,62] [] 0 0 (by decide)),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1360,(zp true [14,59,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [5,17,24] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u86 Z922 86),(zp true [7,19,22] [] 0 0 (by decide)),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1546,(zp true [22,38,61] [] 0 0 (by decide)),Z1546,Z1546⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z988,(zp true [7,25,59] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1581,(zp true [25,31,35] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u49 Z2505 49),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 44 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1151,(zp true [11,22,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1749,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1749,Z1749⟩,⟨bk113.2.2.2.1.1,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z389,(zp true [14,41] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1293,(zp true [14,25,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z1979,(zp false [18,51] [40] 0 0 (by decide)),Z1979,Z1979⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1416,(zp true [19,31,61] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,29,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 61 1 [63,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1005,(zp true [7,31,37] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1603,(zp true [25,38,61] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk49.1.2.2.1.1,(zp false [18,23,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u86 Z285 86),(zb 59 2 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1177,(zp true [11,28,41] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2801,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z2801,Z2801⟩⟩,⟨⟨Z459,(zp true [19,62] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1316,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1316,Z1316⟩,⟨Z2021,(zp false [3,6,18] [] 0 0 (by decide)),Z2021,Z2021⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1433,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1433,Z1433⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 62 1 [63,60,58] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 31 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1040 u92 92),(zp true [7,59,61] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1619,(zp true [26,31,59] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,53,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z332,(zb 62 2 (by decide)),Z332,Z332⟩,⟨Z1198,(zp true [11,37,62] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1867,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1867,Z1867⟩,⟨bk113.2.2.2.2.1.1,(zp false [33,51,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z508 u78 78),(zp true [25,31] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1340,(zp true [14,37,59] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨Z2053,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),Z2053,Z2053⟩,(R (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) u108 108)⟩,⟨⟨(R u16 Z794 16),(zp true [7,11,61] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1518,(zp true [22,31,37] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 63 0 [61,59,31] (by decide))⟩⟩,⟨⟨⟨Z182,(zb 38 5 (by decide)),Z182,Z182⟩,⟨(R u86 Z1132 86),(zp true [11,19,22] [] 0 0 (by decide)),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1653,(zp true [26,61,62] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨Z2669,(zp false [23,29,30] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z354,(zp true [7,59] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u86 Z1238 86),(zp true [14,19,28] [] 0 0 (by decide)),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1384,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1384,Z1384⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,18,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z933,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z933,Z933⟩,⟨Z1552,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1552,Z1552⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp false [9,53,63] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(zb 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z993,(zp true [7,26,31] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1585,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1585,Z1585⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 48 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1159,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1159,Z1159⟩,⟨Z1772,(zp true [28,61,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1304,(zp true [14,25,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z1988,(zp false [24,29] [40] 0 0 (by decide)),Z1988,Z1988⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1420,(zp true [19,37,61] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,17,63] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 26 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1009,(zp true [7,31,61] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1607,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1607,Z1607⟩,⟨bk113.1.2.2.1.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z300,(zb 59 5 (by decide)),Z300,Z300⟩,⟨Z1186,(zp true [11,28,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1837,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1837,Z1837⟩,⟨Z2827,(zp false [29,30,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z475,(zp true [22,35] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1320,(zp true [14,31,35] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2029,(zp false [3,17,23] [] 0 0 (by decide)),Z2029,Z2029⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [59,61] [32] 0 1 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1490,(zp true [22,26,28] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 35 0 (by decide)),Z159,Z159⟩,⟨(R u86 Z1070 86),(zp true [11,14,22] [] 0 0 (by decide)),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1624,(zp true [26,35,59] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z336,(zp true [7,11] [16] 1 0 (by decide)),Z336,Z336⟩,⟨Z1207,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1207,Z1207⟩,⟨Z1875,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1875,Z1875⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [25,59] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1350,(zp true [14,38,62] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨(R u112 Z2080 112),(zp false [3,29,39] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,14,25] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1523,(zp true [22,31,62] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z186,(zb 41 3 (by decide)),Z186,Z186⟩,⟨(R u86 Z1136 86),(zp true [11,19,31] [] 0 0 (by decide)),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R (R Z1672 u80 80) u92 92),(zp true [28,31,61] [] 0 0 (by decide)),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R Z2676 u120 120),(zp false [23,29,54] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z360,(zp true [11,26] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R Z1252 u120 120),(zp true [14,19,61] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1943,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1943,Z1943⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [28,62] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1398,(zp true [19,26,28] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2176,(zp false [5,23,51] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 61 0 [60,63,53] (by decide))⟩,⟨⟨Z959,(zp true [7,22,25] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u86 Z1560 86),(zp true [22,61,62] [] 0 0 (by decide)),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨bk109.2.1.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 13 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z979,(zp true [7,22,61] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1574,(zp true [25,26,61] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,23,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z191,(zb 42 2 (by decide)),Z191,Z191⟩,⟨(R u86 Z1143 86),(zp true [11,19,59] [] 0 0 (by decide)),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R (R Z1677 u80 80) u92 92),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨bk49.2.2.1.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1266,(zp true [14,22,31] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z1959,(zp true [59,61,62] [] 0 0 (by decide)),Z1959,Z1959⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(zp true [31,59] [16] 1 0 (by decide)),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1408 u92 92),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2201,(zp false [5,24,33] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z998,(zp true [7,26,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1590,(zp true [25,35,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.1.1,(zp false [17,30,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z244,(zb 53 2 (by decide)),Z244,Z244⟩,⟨Z1164,(zp true [11,26,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1780,(zp true [31,35,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R (R Z2757 u22 22) u56 56),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,25] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1309,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1309,Z1309⟩,⟨Z1994,(zp false [29,57] [40] 0 0 (by decide)),Z1994,Z1994⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1425,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1425,Z1425⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1025,(zp true [7,38,61] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1612,(zp true [26,28,37] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.2.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z318,(m.conC 7 (by decide)),Z318,Z318⟩,⟨Z1191,(zp true [11,31,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1853,(zp true [31,61,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2834 u120 120),(zp false [29,33,57] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z495,(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u120 120),Z495,Z495⟩,⟨Z1325,(zp true [14,31,61] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R Z2043 u111 111),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(zp true [7,11,22] [] 0 0 (by decide)),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1506,(zp true [22,26,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨Z175,(zb 37 1 (by decide)),Z175,Z175⟩,⟨Z1082,(zp true [11,14,35] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨(R u16 Z1637 16),(zp true [26,38,61] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2626,(zp false [20,29,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z346,(zp true [7,31] [32] 0 1 (by decide)),Z346,Z346⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R Z1885 u108 108),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(zu 57 0 [56,61,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,31] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1355 u92 92),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u112 Z2093 112),(zp false [5,6,23] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R Z906 u22 22),(zp true [7,14,59] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1532,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1532,Z1532⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [9,29,53] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 13 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z984,(zp true [7,25,31] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1578,(zp true [25,28,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(zp false [17,24,33] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 44 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u86 Z1147 86),(zp true [11,22,26] [] 0 0 (by decide)),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,41,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z383,(zp true [14,31] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1283,(zp true [14,22,62] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z1967,(zp false [17,29] [40] 0 0 (by decide)),Z1967,Z1967⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z618,(zp true [31,62] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1412,(zp true [19,28,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R Z2205 u108 108),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R Z2205 u108 108),(R Z2205 u108 108)⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1002,(zp true [7,28,61] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1600,(zp true [25,37,61] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u14 Z265 14),(m.conC 2 (by decide)),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1173,(zp true [11,26,62] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨bk43.1.1.2.1.2.2,(zp true [31,37,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u86 Z2780 86),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1313,(zp true [14,28,31] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2017,(zp false [3,5,6] [] 0 0 (by decide)),Z2017,Z2017⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z724,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z724,Z724⟩,⟨Z1429,(zp true [22,25,26] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 28 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1036 u92 92),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1616,(zp true [26,28,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.2.1.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z329,(zb 62 0 (by decide)),Z329,Z329⟩,⟨Z1195,(zp true [11,35,62] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z1861,(zp true [35,38,61] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨(R Z2838 u120 120),(zp false [30,33,57] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z505,(zp true [22,62] [16] 1 0 (by decide)),Z505,Z505⟩,⟨Z1330,(zp true [14,35,61] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨(R Z2048 u111 111),(zp false [3,23,29] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(zp true [7,11,31] [] 0 0 (by decide)),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1515,(zp true [22,28,59] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 63 0 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z179,(zb 38 1 (by decide)),Z179,Z179⟩,⟨(R u86 Z1125 86),(zp true [11,14,59] [] 0 0 (by decide)),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u16 Z1642 16),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2648,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩⟩,⟨⟨Z351,(R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u120 120),Z351,Z351⟩,⟨Z1232,(zp true [14,19,22] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z1890,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1890,Z1890⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,62] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1362,(zp true [14,61,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z923,(zp true [7,19,25] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R u86 Z1547 86),(zp true [22,38,62] [] 0 0 (by decide)),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp false [9,33,57] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(zb 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 14 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z990,(zp true [7,25,61] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1582,(zp true [25,31,37] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 44 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1152,(zp true [11,25,26] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1754,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1754,Z1754⟩,⟨bk113.2.2.1.2.2.2,(zp false [24,30,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z392,(R (R (zp true [14,55] [16] 0 0 (by decide)) u56 56) u120 120),Z392,Z392⟩,⟨Z1296,(zp true [14,25,37] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z1981,(zp false [23,24] [40] 0 0 (by decide)),Z1981,Z1981⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [35,61] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1417,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1417,Z1417⟩,⟨bk43.2.1.1.1.1,(zp false [5,33,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 61 1 [63,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 25 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1006,(zp true [7,31,38] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1604,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1604,Z1604⟩,⟨bk49.1.2.1.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u86 Z289 86),(m.conC 8 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1180,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1180,Z1180⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2802,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u14 Z466 14),(zp true [22,25] [32] 0 1 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1317,(zp true [14,28,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2022,(zp false [3,6,23] [] 0 0 (by decide)),Z2022,Z2022⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z750,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),Z750,Z750⟩,⟨Z1466,(zp true [22,25,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 31 5 (by decide)),Z139,Z139⟩,⟨(R Z1041 u92 92),(zp true [7,59,62] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1620,(zp true [26,31,61] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.2.1.2.2.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z333,(zb 62 3 (by decide)),Z333,Z333⟩,⟨Z1199,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1199,Z1199⟩,⟨Z1869,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1869,Z1869⟩,⟨bk113.2.2.2.1.2.1,(zp false [33,57,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z510 u78 78),(zp true [25,41] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,(zp true [14,37,61] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2056,(zp false [3,24,29] [] 0 0 (by decide)),Z2056,Z2056⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u108 108)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,11,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1519,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1519,Z1519⟩,⟨bk109.2.1.1.1.1,(zp false [9,24,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z183,(zb 41 0 (by decide)),Z183,Z183⟩,⟨(R u86 Z1133 86),(zp true [11,19,25] [] 0 0 (by decide)),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1655,(zp true [28,31,37] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨Z2670,(zp false [23,29,33] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R u16 Z355 16),(zp true [7,61] [16] 1 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u86 Z1239 86),(zp true [14,19,31] [] 0 0 (by decide)),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z559,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z559,Z559⟩,⟨Z1385,(zp true [19,22,61] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,18,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk109.2.2.1.2.1⟩,⟨⟨Z936,(zp true [7,19,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u86 Z1554 86),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [9,54,57] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zb 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z994,(zp true [7,26,38] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1586,(zp true [25,31,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 48 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1160,(zp true [11,25,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1774,(zp true [31,35,37] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2731,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z401 u80 80),(zp true [14,61] [16] 1 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1305,(zp true [14,25,61] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z1989,(zp false [24,29] [46] 0 0 (by decide)),Z1989,Z1989⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [38,61] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1421,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1421,Z1421⟩,⟨bk43.1.2.2.1.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨Z87,(zb 26 1 (by decide)),Z87,Z87⟩,⟨Z1014,(zp true [7,31,62] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨Z1608,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1608,Z1608⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z308,(m.conC 0 (by decide)),Z308,Z308⟩,⟨Z1187,(zp true [11,31,35] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1840,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1840,Z1840⟩,⟨Z2828,(zp false [29,30,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u14 Z477 14),(zp true [22,37] [32] 0 1 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1321,(zp true [14,31,37] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2032,(zp false [3,17,24] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [61,62] [16] 1 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1491,(zp true [22,26,31] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk43.2.2.1.1.1,(zp false [6,51,57] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 35 1 (by decide)),Z160,Z160⟩,⟨(R u86 Z1071 86),(zp true [11,14,25] [] 0 0 (by decide)),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1625,(zp true [26,35,61] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.1.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z340,(zp true [7,11] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1209,(zp true [11,41,61] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1876,(zp true [37,38,61] [] 0 0 (by decide)),Z1876,Z1876⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [25,59] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1351,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1351,Z1351⟩,⟨(R u112 Z2084 112),(zp false [3,29,63] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,bk45.2.2.2.1.2.2⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,14,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u14 Z1525 14),(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨Z187,(zb 41 4 (by decide)),Z187,Z187⟩,⟨(R u86 Z1137 86),(zp true [11,19,35] [] 0 0 (by decide)),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R Z1673 u92 92),(zp true [28,31,62] [] 0 0 (by decide)),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R Z2677 u120 120),(zp false [23,29,57] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [11,31] [16] 1 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1254,(zp true [14,19,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1946,(zp true [41,61,62] [] 0 0 (by decide)),Z1946,Z1946⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1399,(zp true [19,26,31] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2177,(zp false [5,23,54] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z967,(zp true [7,22,26] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u86 Z1563 86),(zp true [25,26,28] [] 0 0 (by decide)),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 13 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z980,(zp true [7,22,62] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1575,(zp true [25,26,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u112 Z2475 112),(zp false [17,23,51] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z192,(zb 42 3 (by decide)),Z192,Z192⟩,⟨(R u86 Z1144 86),(zp true [11,19,61] [] 0 0 (by decide)),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,37,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.2.2.2.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨Z372,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z372,Z372⟩,⟨Z1267,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1267,Z1267⟩,⟨Z1962,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),Z1962,Z1962⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R (R Z615 u92 92) u108 108),(zp true [31,59] [32] 0 1 (by decide)),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1409 u92 92),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2202 u108 108),(zp false [5,24,57] [] 0 0 (by decide)),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z999,(zp true [7,28,31] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1591,(zp true [25,35,61] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.1.1,(zp false [17,30,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z247,(m.conC 9 (by decide)),Z247,Z247⟩,⟨Z1165,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1165,Z1165⟩,⟨Z1781,(zp true [31,37,38] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2759 u22 22),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z429,(zp true [19,26] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1310,(zp true [14,26,59] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z1996,(zp false [29,57] [46] 0 0 (by decide)),Z1996,Z1996⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(zp true [41,61] [16] 1 0 (by decide)),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1426,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1426,Z1426⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,18,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 62 0 [63,58,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1028,(zp true [7,38,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1613,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1613,Z1613⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z320,(zb 61 2 (by decide)),Z320,Z320⟩,⟨Z1192,(zp true [11,31,61] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1858,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1858,Z1858⟩,⟨(R Z2835 u120 120),(zp false [29,51,54] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z499,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z499,Z499⟩,⟨Z1326,(zp true [14,31,62] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R Z2044 u111 111),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(zp true [7,11,25] [] 0 0 (by decide)),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1507,(zp true [22,28,31] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨Z176,(zb 37 3 (by decide)),Z176,Z176⟩,⟨Z1094,(zp true [11,14,37] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1638,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1638,Z1638⟩,⟨Z2628,(zp false [23,24,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z347,(zp true [7,37] [32] 0 1 (by decide)),Z347,Z347⟩,⟨(R u86 Z1228 86),(zp true [11,59,61] [] 0 0 (by decide)),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R Z1887 u108 108),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1356 u92 92),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2098 u120 120),(zp false [5,6,29] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u86 Z920 86),(zp true [7,14,61] [] 0 0 (by decide)),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u14 Z1535 14),(zp true [22,37,62] [] 0 0 (by decide)),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨Z2329,(zp false [9,29,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 13 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z985,(zp true [7,25,38] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1579,(zp true [25,28,61] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [17,24,57] [] 0 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 44 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1148,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1148,Z1148⟩,⟨Z1731,(zp true [28,41,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.2.1.1.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z385,(zp true [14,35] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1286,(zp true [14,25,26] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z1969,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1969,Z1969⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(zp true [31,62] [32] 0 1 (by decide)),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1414,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1414,Z1414⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zu 61 1 [60,63,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1003,(zp true [7,28,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1601,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1601,Z1601⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u86 Z276 86),(zb 59 0 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1175,(zp true [11,28,31] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R Z2781 u120 120),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1314,(zp true [14,28,35] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2018,(zp false [3,5,23] [] 0 0 (by decide)),Z2018,Z2018⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1431,(zp true [22,25,28] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,24,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 31 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1037 u92 92),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1617,(zp true [26,31,37] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,29,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z330,(m.conC 6 (by decide)),Z330,Z330⟩,⟨Z1196,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1196,Z1196⟩,⟨Z1862,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1862,Z1862⟩,⟨Z2916,(zp false [30,51,57] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R Z506 u78 78),(zp true [22,62] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1333,(zp true [14,35,62] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2049,(zp false [3,23,30] [] 0 0 (by decide)),Z2049,Z2049⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u108 108)⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1516,(zp true [22,28,61] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨(R u45 Z2312 45),(zp false [9,23,30] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z180,(zb 38 2 (by decide)),Z180,Z180⟩,⟨(R u86 Z1127 86),(zp true [11,14,61] [] 0 0 (by decide)),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u16 Z1645 16),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2663,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z352,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z352,Z352⟩,⟨Z1233,(zp true [14,19,25] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨bk45.1.1.2.2.1,(zp true [38,41,61] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,31] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1371,(zp true [19,22,26] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u86 Z926 86),(zp true [7,19,26] [] 0 0 (by decide)),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1549,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1549,Z1549⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,33,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 14 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z991,(zp true [7,25,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1583,(zp true [25,31,38] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1154,(zp true [11,25,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1768,(zp true [28,59,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,30,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z395,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z395,Z395⟩,⟨Z1301,(zp true [14,25,41] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z1982,(zp false [23,29] [40] 0 0 (by decide)),Z1982,Z1982⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1418,(zp true [19,35,61] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,17,18] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 61 1 [63,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 25 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1007,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1007,Z1007⟩,⟨Z1605,(zp true [25,41,61] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.2.2.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u86 Z292 86),(zb 59 3 (by decide)),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1183,(zp true [11,28,59] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,41,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2804,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u14 Z471 14),(zp true [22,28] [16] 1 0 (by decide)),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1318,(zp true [14,28,61] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2026,(zp false [3,6,29] [] 0 0 (by decide)),Z2026,Z2026⟩,(zu 59 0 [58,63,51] (by decide))⟩,⟨⟨Z764,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z764,Z764⟩,⟨Z1477,(zp true [22,25,61] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.1.1,(zp false [6,29,30] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 11 (by decide)),Z141,Z141⟩,⟨Z1042,(zp true [7,61,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1621,(zp true [26,31,62] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z334,(zb 62 4 (by decide)),Z334,Z334⟩,⟨Z1201,(zp true [11,38,61] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1870,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1870,Z1870⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1342,Z1342⟩,⟨Z2062,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2062,Z2062⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u108 108)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,14,19] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1520,(zp true [22,31,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk109.1.2.2.1.2,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩⟩,⟨⟨⟨Z184,(zb 41 1 (by decide)),Z184,Z184⟩,⟨(R u86 Z1134 86),(zp true [11,19,26] [] 0 0 (by decide)),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1660,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1660,Z1660⟩,⟨Z2674,(zp false [23,29,39] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R u16 Z358 16),(zp true [7,61] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u86 Z1241 86),(zp true [14,19,41] [] 0 0 (by decide)),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z565,(zp true [28,61] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1386,(zp true [19,22,62] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨Z2155,(zp false [5,18,54] [] 0 0 (by decide)),Z2155,Z2155⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨Z941,(zp true [7,19,61] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u86 Z1556 86),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(zp false [9,54,63] [] 0 0 (by decide)),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩,(zb 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 18 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z995,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z995,Z995⟩,⟨Z1587,(zp true [25,31,61] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1161,(zp true [11,25,61] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1775,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1775,Z1775⟩,⟨Z2734,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z403 u80 80),(zp true [14,61] [32] 0 1 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1306,(zp true [14,25,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z1990,(R (zp false [27,29] [40] 0 0 (by decide)) u92 92),Z1990,Z1990⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [41,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1422,(zp true [19,38,61] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1018,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨Z1609,(zp true [25,59,61] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z309,(m.conC 1 (by decide)),Z309,Z309⟩,⟨Z1188,(zp true [11,31,37] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1841,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1841,Z1841⟩,⟨Z2830,(zp false [29,30,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u14 Z478 14),(zp true [22,38] [32] 0 1 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1322,(zp true [14,31,41] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2035,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2035,Z2035⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [61,62] [32] 0 1 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1492,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1492,Z1492⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zu 62 1 [60,58,30] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 35 2 (by decide)),Z161,Z161⟩,⟨(R u86 Z1072 86),(zp true [11,14,26] [] 0 0 (by decide)),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨(R u16 Z1628 16),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z341,(zp true [7,14] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1218,(zp true [11,41,62] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1879,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1879,Z1879⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [25,61] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1352,(zp true [14,41,59] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨(R u112 Z2086 112),(zp false [3,33,39] [] 0 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,14,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1526,(zp true [22,35,59] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u112 (zu 63 1 [61,59,47] (by decide)) 112)⟩⟩,⟨⟨⟨Z188,(zb 41 5 (by decide)),Z188,Z188⟩,⟨(R u86 Z1138 86),(zp true [11,19,37] [] 0 0 (by decide)),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R Z2679 u120 120),(zp false [23,30,33] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z363,(zp true [11,31] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1255,(zp true [14,22,25] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z1949,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),Z1949,Z1949⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z589,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z589,Z589⟩,⟨Z1403,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1403,Z1403⟩,⟨Z2178,(zp false [5,23,63] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨Z968,(zp true [7,22,28] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R Z1568 u78 78),(zp true [25,26,31] [] 0 0 (by decide)),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨bk109.2.1.2.1.2,(zp false [17,18,29] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 11 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
