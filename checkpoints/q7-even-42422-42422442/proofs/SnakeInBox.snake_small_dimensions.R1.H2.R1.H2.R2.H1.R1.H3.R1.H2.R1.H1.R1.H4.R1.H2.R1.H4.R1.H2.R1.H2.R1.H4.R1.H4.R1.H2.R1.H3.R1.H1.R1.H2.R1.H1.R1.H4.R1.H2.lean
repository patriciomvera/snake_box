import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 8707800042780114944038) (lf 57349)) (node (lf 1053936882281627786) (lf 94568200896536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 900814489111822380) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144046262788374758) (lf 828737103797354504) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 756688309476966532) (lf 3539325) (lf 140753461706862) (lf 756688309476966532)) (node (lf 34638307680295) (lf 1116976278525345816) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544182333624451366932) (lf 109956263641134) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147507) (lf 8560117987306438590472) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282224791) (lf 1597486) (lf 1153055660595642472) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 7084387480700872769566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 17046683724) (lf 1990891) (lf 1990891)) (node (lf 141304358887615) (lf 1044939574134423564) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30239724216359) (lf 107214866972730) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 864783493069537320) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474212521) (lf 1144016568390221882) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260709) (lf 114361021104148) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3490145) (lf 936842186350624810) (lf 1597579)) (node (lf 130303739125925) (lf 83567984361496) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124497688531386380) (lf 1080958476085788716) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192107217) (lf 140746615259144) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887797121270128132100) (lf 900827138058944536) (lf 1153049060304551992) (lf 9887797121270128132100)) (node (lf 100617327796375) (lf 7084306415907579953182) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 8322285614) (lf 1630359) (lf 1630359)) (node (lf 9372063017957968363702) (lf 1153025967338799112) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14563877001) (lf 12214362166) (lf 14563877001) (lf 14563877001)) (node (lf 35738356244535) (lf 1116979577060163614) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906709733) (lf 136355548954736) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 1117002671837872200) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 1144006672785342504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 1116998268757999680) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 8707628904894762926116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 1044936280431722552) (lf 13221798021)) (node (lf 61027123585039) (lf 136349643374616) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071971074416623758) (lf 12885426222) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014928) (lf 792723703497785352) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113260302033034) (lf 819741998096760862) (lf 140753058463804) (lf 113260302033034)) (node (lf 66524279021593) (lf 9150359766565317345310) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711884953) (lf 105565599039546) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238713) (lf 11811323916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12819095695) (lf 786467) (lf 12819095695) (lf 12819095695)) (node (lf 34638307647519) (lf 774711499985092648) (lf 34638307647519) (lf 34638307647519)) (node (lf 6912794663) (lf 900819987475267638) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 96766553194510) (lf 3293449) (lf 3293449))) (node (node (lf 128104984289447) (lf 136350381572192) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 1144008871808188460) (lf 15503843527) (lf 15503843527)) (node (lf 110016382146554406048989228) (lf 1080973869248675912) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277117) (lf 140748494700580) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 936856486444400708) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 864774696439644184) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510223437) (lf 100063880069166) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415253) (lf 828759097586679816) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46730922074131) (lf 11543085091) (lf 1153055657777070142) (lf 46730922074131)) (node (lf 1116998273120780456) (lf 10603823134) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1585320401457315920) (lf 136352327729216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8523833403) (lf 1062942977795899404) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689374) (lf 11274977320) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 66528037642281) (lf 9150485882748046737466) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 7674728318260832927758) (lf 3293461) (lf 3293461))) (node (node (lf 8560118005452542083208) (lf 7379409281792660979736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 819749695819005996) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574767) (lf 1080977167783559246) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342661) (lf 801737501835673638) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 1153052357631524902) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 7600833261072361553944) (lf 33538124898341) (lf 33538124898341)) (node (lf 7181295691) (lf 900814491796176940) (lf 7181295691) (lf 7181295691)) (node (lf 1144045712696983758) (lf 140749837066296) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 900812294652502148) (lf 3441023) (lf 7674701316454277955634) (lf 900812294652502148)) (node (lf 105015777091763) (lf 83571205996568) (lf 105015777091763) (lf 105015777091763)) (node (lf 729111) (lf 6443073582) (lf 729111) (lf 729111)) (node (lf 8523800691) (lf 1153022668803866632) (lf 8523800691) (lf 8523800691))) (node (node (lf 13745439023113) (lf 107215269134382) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752216234) (lf 7379562407478526738462) (lf 12752216234) (lf 12752216234)) (node (lf 1597603) (lf 136353267253326) (lf 1597603) (lf 1597603)) (node (lf 140754603065534) (lf 1062957271447273484) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 88859811084653856798556166) (lf 107215269298240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 927847081589702720) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211559) (lf 1062963868517138452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3195235) (lf 8707718980185845383210) (lf 872488965)) (node (lf 129754184655018) (lf 1116976278525034520) (lf 129754184655018) (lf 129754184655018)) (node (lf 100949364644900102929465414) (lf 1080958476085887020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 792711608869699592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080497671) (lf 1080971123154092056) (lf 936853181466918972) (lf 2080497671)) (node (lf 9076626847213796245654) (lf 756691607138664478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 139646433460270) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466164280) (lf 8560226073697495678984) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2080595979) (lf 12482797626) (lf 2080595979) (lf 2080595979)) (node (lf 35738356211759) (lf 9150512888952648220702) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443613413) (lf 139654620758136) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 8707601871202370748430) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999399) (lf 13087014988) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026930679425286276) (lf 11543101484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1116998269026631744) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 855780697230000164) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 104465416306748) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 819738700165857304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412365) (lf 688174) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818463007429755056) (lf 8707601867903835865096) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5435940873) (lf 107212987531294) (lf 140753461166140) (lf 5435940873)) (node (lf 94300641436780481776779288) (lf 819741997224280094) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1007691) (lf 12482936890) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812360920) (lf 90163980304396) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1581215) (lf 16107044899) (lf 1581215) (lf 1581215)) (node (lf 96114251527134608856891438) (lf 864783491727212584) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15638257831) (lf 927841585239539766) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 1062946278613024782) (lf 3293453) (lf 3293453))) (node (node (lf 101716705222821) (lf 1117024662070427760) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874311) (lf 109962706092076) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957302051044) (lf 9150666034429723279432) (lf 131957302051044) (lf 131957302051044)) (node (lf 3375425) (lf 1153025969217847332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899020807) (lf 3408249) (lf 140750643134532) (lf 4899020807)) (node (lf 133603213598867) (lf 864774699660869656) (lf 133603213598867) (lf 133603213598867)) (node (lf 7583965257) (lf 102260219002926) (lf 7583965257) (lf 7583965257)) (node (lf 68727329300565) (lf 936845488643768328) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1243039678253408260) (lf 837764092583575587) (lf 1153049061109858372) (lf 1243039678253408260)) (node (lf 1116998273120665752) (lf 131951999451166) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 876647) (lf 13422461000) (lf 876647) (lf 876647)) (node (lf 1711436586065756268) (lf 107763951239180) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10773348921001831055364) (lf 900827140072210486) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260921) (lf 11275305000) (lf 35738356260921) (lf 35738356260921)) (node (lf 108807456308923179341512744) (lf 1080966172667117626) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490073) (lf 8707800029585975410702) (lf 3490073) (lf 3490073))) (node (node (lf 32438747504683) (lf 8855148807692109463576) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 819749698503360556) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438094895) (lf 1144027563506499662) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424585) (lf 936845490657034278) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 855780697632653354) (lf 1335429)) (node (lf 59927477723179) (lf 9150359763266782461976) (lf 59927477723179) (lf 59927477723179)) (node (lf 42336231399437) (lf 94564443062316) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 140751447777360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885787659) (lf 734173610880778264) (lf 855785088431390776) (lf 2885787659)) (node (lf 105015777091751) (lf 9372026936926361485336) (lf 105015777091751) (lf 105015777091751)) (node (lf 974919) (lf 113255335444526) (lf 974919) (lf 974919)) (node (lf 17114800375) (lf 1044909887320457224) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573011789929414664) (lf 13087014958) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723570860077) (lf 864777998195752990) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852597349) (lf 16107044948) (lf 7852597349) (lf 7852597349)) (node (lf 141304358969537) (lf 140751447654412) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 127005875314855) (lf 105561438289955) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 92365419806760) (lf 1613893) (lf 1613893)) (node (lf 9150666052579047833768) (lf 105561438388288) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162411) (lf 792724804888477732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1153049059365027882) (lf 1409392645)) (node (lf 25841409253391) (lf 102264782405656) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 9150666019036560490540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347177) (lf 7231763262812585050120) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5301985295) (lf 774706001822973982) (lf 1044942872669356092) (lf 5301985295)) (node (lf 35737953558569) (lf 6715389548831227346974) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288969) (lf 12214435894) (lf 6510288969) (lf 6510288969)) (node (lf 13872496542763149099064) (lf 1153035862943596552) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 34636696870935) (lf 13423370312) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823350956079) (lf 1116979577060327454) (lf 69823350956079) (lf 69823350956079)) (node (lf 16443547813) (lf 837769594571014198) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 7010510423617259749390) (lf 3318163) (lf 3318163))) (node (node (lf 57727112224777) (lf 139651063988300) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 900814488306303020) (lf 5302198343) (lf 5302198343)) (node (lf 62129722662989) (lf 109956800544840) (lf 62129722662989) (lf 62129722662989)) (node (lf 3178809) (lf 140749300858916) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 129754184122428) (lf 9597689991)) (node (lf 132504104607913) (lf 819738703387082776) (lf 132504104607913) (lf 132504104607913)) (node (lf 5436465225) (lf 1015854) (lf 5436465225) (lf 5436465225)) (node (lf 111830139851395719213236274) (lf 7010510420318724866056) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 149538950201352) (lf 107212987924510) (lf 1153029269497610302) (lf 149538950201352)) (node (lf 101717107875993) (lf 86867861422110) (lf 101717107875993) (lf 101717107875993)) (node (lf 794719) (lf 12483264570) (lf 794719) (lf 794719)) (node (lf 9445854497302006923448) (lf 140748494503948) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 303139) (lf 16644333688) (lf 303139) (lf 303139)) (node (lf 140200686117047) (lf 92367298609192) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577781927) (lf 100063880413238) (lf 16577781927) (lf 16577781927)) (node (lf 3408145) (lf 7674674275065304383502) (lf 3408145) (lf 3408145))) (node (node (lf 128105521160357) (lf 1144050657881211000) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 131952938975276) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307833233580) (lf 1117005965339246668) (lf 130307833233580) (lf 130307833233580)) (node (lf 3506497) (lf 1153035864822644772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899151881) (lf 3539321) (lf 1098992670099800144) (lf 4899151881)) (node (lf 1089973376418857106) (lf 1080947480969445400) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16107839694) (lf 1144016568389681198) (lf 16107839694) (lf 16107839694)) (node (lf 13724936103172250566740) (lf 6789203534629336137736) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2080563207) (lf 94568939356204) (lf 8707908152260916215888) (lf 2080563207)) (node (lf 34638710399003) (lf 6863008537417445982238) (lf 34638710399003) (lf 34638710399003)) (node (lf 1925349) (lf 13422788680) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 17181310988) (lf 2089087) (lf 2089087))) (node (node (lf 125905424130181) (lf 107214598537270) (lf 125905424130181) (lf 125905424130181)) (node (lf 175926223028280) (lf 819747497601056808) (lf 175926223028280) (lf 175926223028280)) (node (lf 136904835915977) (lf 1144016568389894202) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408159) (lf 8781695092272004923406) (lf 3408159) (lf 3408159))) (node (node (lf 90068884532266470469812234) (lf 756688303369289752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595131529) (lf 837764094328520748) (lf 128106595131529) (lf 128106595131529)) (node (lf 110621361574202983892762670) (lf 131949717749844) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539277) (lf 7674674288259443916838) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 8707664936990316838954) (lf 1335431)) (node (lf 59926403915789) (lf 819738698689396760) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1144008871808434220) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657386792662171728) (lf 828737101985054728) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11409670283) (lf 10939990040) (lf 9002866893062316474424) (lf 11409670283)) (node (lf 135802102669479) (lf 756691601904173086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777863) (lf 8322187310) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 7674701293364533772296) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893321) (lf 13087244334) (lf 10268893321) (lf 10268893321)) (node (lf 11658900736126696767532) (lf 8855337962174994251806) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315693605) (lf 16107044960) (lf 7315693605) (lf 7315693605)) (node (lf 141304291852480) (lf 140753461166092) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 1035920284480454790) (lf 109956263641123) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042086981) (lf 92367298920488) (lf 55531042086981) (lf 55531042086981)) (node (lf 8255283307) (lf 105559559405632) (lf 8255283307) (lf 8255283307)) (node (lf 3326251) (lf 792727003911766052) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 936846590839750706) (lf 4630683653)) (node (lf 61026049810447) (lf 113259898847256) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 9372062976718496792620) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057660081) (lf 96766150213640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113810124955783) (lf 10603749406) (lf 1062963868517138492) (lf 113810124955783)) (node (lf 66524279136281) (lf 7600833264370896437278) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 131953610063926) (lf 5973286937) (lf 5973286937)) (node (lf 141303956299961) (lf 765690004797243404) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10551960982613777367054) (lf 13826023502) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705591) (lf 9372062969021915398174) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449944167) (lf 864791190456238134) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 7674611224670521081870) (lf 3514795) (lf 3514795))) (node (node (lf 92919941079177) (lf 13087244372) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 94564442816556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792429645) (lf 1144024264971223112) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391803) (lf 1153022670682914852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 3391859) (lf 1062953977476120638) (lf 10134610055)) (node (lf 131954281685164) (lf 837753100017549336) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750395977) (lf 100060658843694) (lf 53331750395977) (lf 53331750395977)) (node (lf 135256306770098) (lf 6789167505832317108232) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 3422724115) (lf 878301994170105896) (lf 1153035866567475262) (lf 3422724115)) (node (lf 136902151184553) (lf 100066161770526) (lf 136902151184553) (lf 136902151184553)) (node (lf 1585320401457315920) (lf 113262583201856) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8389615723) (lf 96768432095244) (lf 8389615723) (lf 8389615723))) (node (node (lf 1351843) (lf 1015875) (lf 1351843) (lf 1351843)) (node (lf 140200551866527) (lf 105564391079976) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642343) (lf 1144014369366966326) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 7674701296663068655630) (lf 3178773) (lf 3178773))) (node (node (lf 128104984289417) (lf 86871619387416) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135164195684672269221896) (lf 6863008545114027376684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856929871) (lf 139646433230924) (lf 62129856929871) (lf 62129856929871)) (node (lf 3195205) (lf 1153052357497307172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001325703) (lf 3391869) (lf 140753059053672) (lf 92919001325703)) (node (lf 31339772796967) (lf 927825092565123096) (lf 31339772796967) (lf 31339772796967)) (node (lf 942163) (lf 105559559241774) (lf 942163) (lf 942163)) (node (lf 136355885498596) (lf 828737102253850632) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10268893319) (lf 1144008871808360492) (lf 1153051260938453072) (lf 10268893319)) (node (lf 67624059232307) (lf 819742000042917918) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 786508) (lf 1925351) (lf 1925351)) (node (lf 14093884494345342271550) (lf 114354578489356) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8412490009117514285188) (lf 107214866579514) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575601) (lf 7084387486198430908456) (lf 12953575601) (lf 12953575601)) (node (lf 132506789388489) (lf 1144016568389992506) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522847) (lf 96768432095252) (lf 3522847) (lf 3522847))) (node (node (lf 129204227498123) (lf 756688306724732952) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443769540) (lf 837764097012875308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203907735759) (lf 136347764326496) (lf 140203907735759) (lf 140203907735759)) (node (lf 3490127) (lf 140748628918310) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3473749) (lf 1153035864956862502) (lf 90119)) (node (lf 8633913990596238000266) (lf 6715389545532692463640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 900814489917128748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080995317913796814) (lf 828737104602660872) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 900803497552822404) (lf 3359103) (lf 140753864360052) (lf 900803497552822404)) (node (lf 93696104730989123407855638) (lf 1143997876692221976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308436063486623764) (lf 109957605818414) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523817079) (lf 8707691939896383438856) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282159239) (lf 107214597963822) (lf 1153052362329145452) (lf 12282159239)) (node (lf 105015911276715) (lf 837756397210255390) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925315) (lf 13825114190) (lf 1925315) (lf 1925315)) (node (lf 140204310388927) (lf 1062953972912341004) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 56628540203047) (lf 1144021520219095098) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248559289) (lf 864783493874843688) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803273) (lf 900825483691229248) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 129754184122388) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1062942977796046890) (lf 1597587)) (node (lf 130304007577765) (lf 83568521232408) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531337228) (lf 1116987273641623596) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192107185) (lf 639585915219591176) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171471) (lf 107212584878104) (lf 1153051259327840312) (lf 1171471)) (node (lf 135801968418983) (lf 7379454321087469649950) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 139646433230894) (lf 2023575) (lf 2023575)) (node (lf 2039929) (lf 7674728314962298044424) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 13087719478) (lf 14564139161) (lf 14564139161)) (node (lf 35738356244527) (lf 86869740716062) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443580645) (lf 16107143280) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 6272631653468280750094) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 109964250021960) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 1116985074887098408) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726059) (lf 105561438552128) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 1153014974101405732) (lf 3227955) (lf 3227955)))) (node (node (node (lf 107763146489989) (lf 3309933) (lf 1062950678941237304) (lf 107763146489989)) (node (lf 11142112669538808283150) (lf 10201563160) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130855776862350) (lf 13422362670) (lf 130855776862350) (lf 130855776862350)) (node (lf 9445818464107210014896) (lf 6789140484234552836104) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 113260302033030) (lf 878301993499017246) (lf 1071986461069115452) (lf 113260302033030)) (node (lf 11511056563710617518104) (lf 774706005648179230) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 136354006106264) (lf 109963645616186) (lf 136354006106264) (lf 136354006106264)) (node (lf 136905641107641) (lf 17180033036) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 105014031999119) (lf 1335392) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672815) (lf 11274666024) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040927463) (lf 100062001201206) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 855780695753605134) (lf 3326217) (lf 3326217))) (node (node (lf 101716168335497) (lf 136352529055840) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 100067101294636) (lf 13893165191) (lf 13893165191)) (node (lf 110016824868412175078228012) (lf 1117002666804510792) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3309885) (lf 7674701308757696561188) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1122313) (lf 3309941) (lf 1044942877501489220) (lf 1122313)) (node (lf 102816619585683) (lf 864774696976515096) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965261) (lf 1144014369366392878) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867109) (lf 96766150541320) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46730922074117) (lf 11543273516) (lf 8707800059272789360708) (lf 46730922074117)) (node (lf 1116998273120780440) (lf 113260301500446) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 843877) (lf 12885917760) (lf 843877) (lf 843877)) (node (lf 68727732084797) (lf 101166881374220) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10773096719422698307588) (lf 17047249022) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1144019871287656606) (lf 11275075624) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 62129453998121) (lf 900822188377571386) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375385) (lf 8781532962685419290638) (lf 3375385) (lf 3375385))) (node (node (lf 8560118009301034123400) (lf 711652309108768792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 110514274869385) (lf 819749696624312364) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856700463) (lf 1117005965339394126) (lf 62129856700463) (lf 62129856700463)) (node (lf 3211591) (lf 828759099599945766) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1153055656166457382) (lf 1106053)) (node (lf 24741897609229) (lf 774702704428941336) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 9371846803936382615596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 17180549180) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 3473791) (lf 8707718984583891894322) (lf 1138699)) (node (lf 101717107957927) (lf 1143997876692320280) (lf 101717107957927) (lf 101717107957927)) (node (lf 680007) (lf 131948912148526) (lf 680007) (lf 680007)) (node (lf 8523800679) (lf 855758700152324104) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759301653) (lf 109964249595950) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550815914) (lf 864777995511398430) (lf 12550815914) (lf 12550815914)) (node (lf 8929278100447367282850) (lf 13825441870) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153061708850118846) (lf 140750642249740) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88859811120682653817520134) (lf 107215269396544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 900812289551695912) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 105559559340096) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227943) (lf 140751447654420) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1153025969620500522) (lf 1409359877)) (node (lf 129753983303844) (lf 83571205586968) (lf 129753983303844) (lf 129753983303844)) (node (lf 100948774286038799349235726) (lf 1116987273641721900) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363537) (lf 6567680476157833232392) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3154239495) (lf 107212585271320) (lf 1062953972912341052) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 9371702681051725103134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 102266795671606) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466033208) (lf 8707800026287440527368) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959676955) (lf 13087752250) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 927828392979054622) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676933) (lf 17046683772) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 1153011674090078222) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241161) (lf 131954482479180) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026930679425286276) (lf 819749693805674540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930667) (lf 9372062987713613070400) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 936845490522816548) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 107763951239228) (lf 4764803079)) (node (lf 106114751766697) (lf 819738700702728216) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434573) (lf 786478) (lf 62127843434573) (lf 62127843434573)) (node (lf 1990771) (lf 1153011673687425032) (lf 1990771) (lf 1990771))) (node (node (lf 5435924489) (lf 107212987596830) (lf 140753863868476) (lf 5435924489)) (node (lf 106115288719529) (lf 837756396002197534) (lf 106115288719529) (lf 106115288719529)) (node (lf 614427) (lf 12483035194) (lf 614427) (lf 614427)) (node (lf 9445854497302812360888) (lf 855774093314916364) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12953313433) (lf 16107462768) (lf 12953313433) (lf 12953313433)) (node (lf 106115691405495) (lf 900812289283047464) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577847527) (lf 927841587118587958) (lf 16577847527) (lf 16577847527)) (node (lf 3326221) (lf 1098975075632054286) (lf 3326221) (lf 3326221))) (node (node (lf 97318121808009) (lf 131954482577520) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 11543347244) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218402152620) (lf 9372062992111659581512) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3408193) (lf 1153029267752779812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1677795333) (lf 3424633) (lf 1044949474571255888) (lf 1677795333)) (node (lf 837769598262853778) (lf 900803494800850968) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7584096337) (lf 102261024309294) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250681444) (lf 1044931879700856840) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 837764099630121004) (lf 1153051260133146692) (lf 1237015)) (node (lf 1531963) (lf 136350046027806) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 13422559304) (lf 942187) (lf 942187)) (node (lf 1711436586065756220) (lf 114361021104140) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10773348923200854310916) (lf 107214598144054) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 139649252048936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751456828358694338600) (lf 102262903504954) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522841) (lf 8781587005880947834894) (lf 3522841) (lf 3522841))) (node (node (lf 90067113590792198824411146) (lf 9150296712871999160344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 9371765739143089799212) (lf 114912455598217) (lf 114912455598217)) (node (lf 110621361578709332567834702) (lf 136347495694420) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3457353) (lf 1044931881714122790) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 936845490925469738) (lf 1597573)) (node (lf 59926403964941) (lf 774702707113295896) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 1080958476085723180) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722695761) (lf 140753058463827) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033271307) (lf 878288798956634136) (lf 936849882932019256) (lf 5033271307)) (node (lf 105015777091735) (lf 1116976278794076184) (lf 105015777091735) (lf 105015777091735)) (node (lf 581655) (lf 113256140750894) (lf 581655) (lf 581655)) (node (lf 16712130791) (lf 1062924286098374664) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560988180) (lf 131954482479150) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723839311917) (lf 9371810767442782191646) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 16643981396) (lf 7047258181) (lf 7047258181)) (node (lf 141304358904001) (lf 140753058463756) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 127005875298439) (lf 105561438314560) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 927833888658145320) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150666052578913616040) (lf 927847081992372288) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195179) (lf 7010510435711887654948) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 1153051258388316202) (lf 2483134469)) (node (lf 61026049810471) (lf 105563317338136) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 1080958476891324460) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856689) (lf 7674485120582419595272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 43433863667727) (lf 107212987285534) (lf 1062957271447273532) (lf 43433863667727)) (node (lf 35737953558553) (lf 6862963501421172195358) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967257) (lf 113261912113206) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 1153049057083326472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960965571011592206) (lf 622627) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956063) (lf 86869740879902) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 9371783759039157452854) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 7674593210272011567118) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999369) (lf 13087014996) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912811079) (lf 94563100639276) (lf 6912811079) (lf 6912811079)) (node (lf 68727060930637) (lf 109957605851208) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211577) (lf 8781451909986754379812) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 134152230699068) (lf 10134560903)) (node (lf 105564995944616) (lf 9371765728147973521432) (lf 105564995944616) (lf 105564995944616)) (node (lf 62128917192783) (lf 17046683694) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 7674593206973476683784) (lf 16577896691) (lf 16577896691))) (node (node (lf 149538950184968) (lf 1144021518340046878) (lf 8560226103384309628990) (lf 149538950184968)) (node (lf 136901614297257) (lf 1116979577059917854) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 139650460008506) (lf 778319) (lf 778319)) (node (lf 9445854496202495295672) (lf 855775192826560524) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 319523) (lf 16644595832) (lf 319523) (lf 319523)) (node (lf 140200686117023) (lf 1144006672784932904) (lf 140200686117023) (lf 140200686117023)) (node (lf 15503777959) (lf 1144014369366736950) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 936826793187835918) (lf 3457297) (lf 3457297))) (node (node (lf 128104447385737) (lf 139651063988348) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 136350985551916) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302001836) (lf 131948912312396) (lf 131957302001836) (lf 131957302001836)) (node (lf 3522881) (lf 1153049058962374692) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899282953) (lf 3187075) (lf 140751448440912) (lf 4899282953)) (node (lf 8929061901273685835922) (lf 1116976278525280280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131955422773448) (lf 105558217064494) (lf 131955422773448) (lf 131955422773448)) (node (lf 136355885498596) (lf 7010564463514253410312) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3691241495) (lf 107213927055404) (lf 1153049061915164752) (lf 3691241495)) (node (lf 67624193466427) (lf 7084369466302363254814) (lf 67624193466427) (lf 67624193466427)) (node (lf 1990885) (lf 139651399532616) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 140749434142732) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905692565637) (lf 1144021519950659638) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223011896) (lf 9150404808059149271080) (lf 175926223011896) (lf 175926223011896)) (node (lf 136904835915945) (lf 1080966172667281466) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 1153049057485979662) (lf 3440927) (lf 3440927))) (node (node (lf 90068884532267569981440010) (lf 92369177608216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668971721) (lf 837764095133827116) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203907735787) (lf 136347764326484) (lf 140203907735787) (lf 140203907735787)) (node (lf 3359055) (lf 1153022670817132582) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1153019372550635562) (lf 1597575)) (node (lf 59927477723149) (lf 837753097467314200) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 927836087681400876) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662138960) (lf 855758700151930888) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5167489035) (lf 13087473688) (lf 1153029269094957112) (lf 5167489035)) (node (lf 105015642841255) (lf 92369580261406) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 139646433132590) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 8560145008904202862600) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 139651063988270) (lf 12416393367) (lf 12416393367)) (node (lf 1423205656064114732) (lf 900806795214782494) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7852564549) (lf 16643981408) (lf 7852564549) (lf 7852564549)) (node (lf 141304291786944) (lf 140753863868428) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 8486322021408760414342) (lf 109964249628744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128261) (lf 1080956277062631464) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315742795) (lf 1116998268757901376) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 765702100633337892) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 101166881407032) (lf 4630814725)) (node (lf 34637770711055) (lf 10201235480) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855844044998) (lf 1144008871808827436) (lf 130855844044998) (lf 130855844044998)) (node (lf 141303419314353) (lf 828737101985120264) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 86871016292486) (lf 13087522846) (lf 1071971067906097212) (lf 86871016292486)) (node (lf 35737953443865) (lf 774706002963824670) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 136351656640566) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 936826793187459084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572064459407374) (lf 688163) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576082975) (lf 1144001175227432990) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047274567) (lf 9150449851752004452406) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 8707628892800135020558) (lf 3547567) (lf 3547567))) (node (node (lf 128104447402149) (lf 139648916504660) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 1080958476085477420) (lf 13893181639) (lf 13893181639)) (node (lf 68726792233005) (lf 927851480844189768) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178813) (lf 936838887815741476) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 1071961176730878014) (lf 11208351879)) (node (lf 131954281685160) (lf 9150422813661565763608) (lf 131954281685160) (lf 131954281685160)) (node (lf 62127843418185) (lf 100061195714606) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 765686707470549000) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 900827139132686376) (lf 1153049060707205182) (lf 1812127763)) (node (lf 136902151184537) (lf 102265185058846) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457315920) (lf 12885590080) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8389615675) (lf 93462515236876) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 1597564) (lf 1368227) (lf 1368227)) (node (lf 140200551833759) (lf 109962437656616) (lf 140200551833759) (lf 140200551833759)) (node (lf 66528037642341) (lf 864793389479493690) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 8560145012202737745934) (lf 3195157) (lf 3195157))) (node (node (lf 6789194545579406164104) (lf 6715326495137909162008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877768) (lf 7379517379178834346028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856929839) (lf 131949717749836) (lf 62129856929839) (lf 62129856929839)) (node (lf 3227973) (lf 1153055656032239652) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 1071986465498316908) (lf 110512261111943)) (node (lf 34638441930791) (lf 9150512885654113337368) (lf 34638441930791) (lf 34638441930791)) (node (lf 679955) (lf 1116998268757737518) (lf 679955) (lf 679955)) (node (lf 16443654372) (lf 7010591485112017682440) (lf 16443654372) (lf 16443654372))) (node (node (lf 12282175639) (lf 376867) (lf 1153052360450097232) (lf 12282175639)) (node (lf 33539064422427) (lf 9150404802561591132190) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 16107044940) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 129749620326412) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026913085091496068) (lf 107214866645050) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744817) (lf 837761894768394280) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789388457) (lf 1080966173472718906) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178789) (lf 140748897206292) (lf 3178789) (lf 3178789))) (node (node (lf 129205167022219) (lf 9150341748868272947224) (lf 129205167022219) (lf 129205167022219)) (node (lf 7969930299079227113608) (lf 9371783753541599313964) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773485263) (lf 1144050653250650208) (lf 140203773485263) (lf 140203773485263)) (node (lf 3539279) (lf 1153025969352065062) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155655) (lf 3490133) (lf 1153049059096592422) (lf 155655)) (node (lf 1053944578863022218) (lf 6862963498122637312024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 8855337969871575646252) (lf 5302231115) (lf 5302231115)) (node (lf 1144046262788374734) (lf 936823494854443016) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 900812293645844612) (lf 3383707) (lf 1062947375842558002) (lf 900812293645844612)) (node (lf 93696104703966975552176150) (lf 1080947480969609240) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729159) (lf 1117002666804314158) (lf 729159) (lf 729159)) (node (lf 8121147495) (lf 8781478916191355863048) (lf 8121147495) (lf 8121147495))) (node (node (lf 6715326495144419672198) (lf 102259078152238) (lf 1153055660864077932) (lf 6715326495144419672198)) (node (lf 104466155454634) (lf 837756397747126302) (lf 104466155454634) (lf 104466155454634)) (node (lf 1925283) (lf 13825212494) (lf 1925283) (lf 1925283)) (node (lf 140754603131118) (lf 140750239547404) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559281) (lf 9150449844055423057960) (lf 17248559281) (lf 17248559281)) (node (lf 136905372803241) (lf 900825485033406528) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 17181310996) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 140748897353770) (lf 7158066364012550996100)) (node (lf 96768634470564) (lf 83569326538776) (lf 96768634470564) (lf 96768634470564)) (node (lf 1695823) (lf 94566322176044) (lf 1695823) (lf 1695823)) (node (lf 141303419363561) (lf 6124958618387998687240) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080497675) (lf 107212584943640) (lf 1153052358839484472) (lf 2080497675)) (node (lf 105015642742935) (lf 756691605259616286) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254427353238) (lf 136347764326446) (lf 135254427353238) (lf 135254427353238)) (node (lf 66528306077753) (lf 8781532959386884407304) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972878684850667656) (lf 12482723875) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244511) (lf 1144001175227039774) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241477) (lf 139654083887216) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 7010501416418004992014) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 1144024269602144328) (lf 57727112241189) (lf 57727112241189)) (node (lf 125357748953282) (lf 9372062974519473537064) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040943787) (lf 1144019866924875840) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 828759099465728036) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3342701) (lf 1098979475960266808) (lf 1105927)) (node (lf 11142328842320922066958) (lf 139648178307096) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1712209) (lf 622638) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 7010501413119470108680) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1006739465) (lf 878304192522305566) (lf 1099008059235991612) (lf 1006739465)) (node (lf 11511308769138242404392) (lf 9371720695450234617886) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 680011) (lf 12482871354) (lf 680011) (lf 680011)) (node (lf 141303956185273) (lf 765702099425329164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 104464276177038) (lf 786499) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823216672799) (lf 819747494782418984) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577798375) (lf 1116992771199696950) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 882802293517877262) (lf 3178765) (lf 3178765))) (node (node (lf 128105521160359) (lf 13087244384) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 102266124582956) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 109959485063240) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244351) (lf 8707718976887310499876) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1677795335) (lf 3252619) (lf 1062957276011003972) (lf 1677795335)) (node (lf 133603213631667) (lf 864774697781821464) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192777) (lf 864793387331960878) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867093) (lf 855780695350951944) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243006692703223812) (lf 819749693805658147) (lf 9002947964452679057476) (lf 1243006692703223812)) (node (lf 1116994424628641944) (lf 10603888670) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 876645) (lf 139650862661696) (lf 876645) (lf 876645)) (node (lf 68727732019261) (lf 11811651596) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10773348923201055662114) (lf 878304194132918326) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1144019321196298398) (lf 131952670539816) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108807751488355205487820872) (lf 927843783054819386) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408153) (lf 1153029266276384782) (lf 3408153) (lf 3408153))) (node (node (lf 8560118009301034107016) (lf 7600770210677578252312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035271) (lf 8855256905078282829868) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324271) (lf 113258019946574) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293511) (lf 96768163807270) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 828759099868381226) (lf 1138821)) (node (lf 59926403964965) (lf 774702705234247704) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921925) (lf 927836086473424940) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946281) (lf 17180647484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1006739467) (lf 3506559) (lf 1153025970157371442) (lf 1006739467)) (node (lf 101717107957911) (lf 9150666008041444212760) (lf 101717107957911) (lf 101717107957911)) (node (lf 974931) (lf 136347495530542) (lf 974931) (lf 974931)) (node (lf 8523800631) (lf 882780298319200264) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759285257) (lf 13086851118) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026797) (lf 864777996316704798) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 139651802185806) (lf 1876069) (lf 1876069)) (node (lf 140204243271870) (lf 1062963868517138444) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88859811120685952352403462) (lf 1080971125838446656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 900812290893873192) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063144) (lf 1080969471202000960) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309863) (lf 140753326931988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 1153029268155433002) (lf 2483101701)) (node (lf 129754184655012) (lf 1143997876691910680) (lf 129754184655012) (lf 129754184655012)) (node (lf 100949364644900102929465358) (lf 94566322274348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363505) (lf 6789041405042750504968) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3154370575) (lf 1144021517937393688) (lf 140750239547452) (lf 3154370575)) (node (lf 9076653868811560468630) (lf 774706000413687838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 105565330604086) (lf 8120901717) (lf 8120901717)) (node (lf 113643491687329514818043960) (lf 8781587002582412951560) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10404224882845061103626) (lf 12886237248) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 86867861733406) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676901) (lf 7084387493895012302902) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 6272640660667535507470) (lf 3285391) (lf 3285391))) (node (node (lf 31338833158153) (lf 136352529055820) (lf 31338833158153) (lf 31338833158153)) (node (lf 125357547602052) (lf 837764092583591980) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792478797) (lf 1144019866925105216) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506487) (lf 1044931881579905060) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 114361021104188) (lf 2617368583)) (node (lf 132503030833321) (lf 819738701508034584) (lf 132503030833321) (lf 132503030833321)) (node (lf 5436465229) (lf 16107044910) (lf 5436465229) (lf 5436465229)) (node (lf 8255348851) (lf 792724803009429512) (lf 8255348851) (lf 8255348851))) (node (node (lf 1225023080049508360) (lf 107212987695134) (lf 7674728344649111994430) (lf 1225023080049508360)) (node (lf 106115288719513) (lf 864777994169073694) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007643) (lf 131953878499386) (lf 1007643) (lf 1007643)) (node (lf 9445854497302812229816) (lf 936838887815544844) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1581209) (lf 16107044931) (lf 1581209) (lf 1581209)) (node (lf 106115691405471) (lf 92365419561000) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040911047) (lf 100062001266742) (lf 16040911047) (lf 16040911047)) (node (lf 3162383) (lf 140749300678670) (lf 3162383) (lf 3162383))) (node (node (lf 128104984289445) (lf 1144046259834699888) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 11543412780) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152620) (lf 113256140750924) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440961) (lf 8560226089090658467876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 1062963873080770640) (lf 40133852209157)) (node (lf 1089973376620322978) (lf 9371846792941266337816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 1116994970222805038) (lf 132505178595529) (lf 132505178595529)) (node (lf 13724918087124272316500) (lf 1098975075229401096) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080579607) (lf 837764093187670060) (lf 1153052359644790852) (lf 2080579607)) (node (lf 34638710399027) (lf 10604216350) (lf 34638710399027) (lf 34638710399027)) (node (lf 106994141370981130044981282) (lf 131954818023496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436586065690684) (lf 129754184122380) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 95119098552453) (lf 107214598209590) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 6863008542915004121128) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136905372803303) (lf 927843784262795322) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293467) (lf 9002947934765865107470) (lf 3293467) (lf 3293467))) (node (node (lf 90068884532267570048622626) (lf 711652312329994264) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668906181) (lf 7379535393577343860780) (lf 128107668906181) (lf 128107668906181)) (node (lf 110621361578709332567834670) (lf 8322285652) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3342667) (lf 1062946280223637542) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1062946280492073002) (lf 1138823)) (node (lf 33538124849165) (lf 9371720692151699734552) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162629) (lf 1116987273641558060) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657386792662171752) (lf 140753058463839) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885804043) (lf 878294296514854936) (lf 1062950674377441336) (lf 2885804043)) (node (lf 135802505339063) (lf 9372062965723380514840) (lf 135802505339063) (lf 135802505339063)) (node (lf 974871) (lf 113258019799086) (lf 974871) (lf 974871)) (node (lf 16712130743) (lf 140746615652360) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988168) (lf 136352529055790) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1423172670715281452) (lf 900806791993557022) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7047258149) (lf 1015892) (lf 7047258149) (lf 7047258149)) (node (lf 141303956250817) (lf 1099008059235991564) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 819747502366670982) (lf 107215269625920) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 42336097181701) (lf 9150512894450206359592) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925227) (lf 927847082797678656) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 7674593222366639472676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 1153052357899960362) (lf 4630618117)) (node (lf 34637770743823) (lf 109961363914776) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 9372026947921477763116) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 8781289765007005958152) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 81605370723245044522893318) (lf 10603487262) (lf 140750642249788) (lf 81605370723245044522893318)) (node (lf 66524816023607) (lf 7379472335485979164702) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288921) (lf 12214501430) (lf 6510288921) (lf 6510288921)) (node (lf 136905775554745) (lf 1153051256106614792) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960982613777399830) (lf 622659) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148527) (lf 1144001175227203614) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041038983332) (lf 864791189114060854) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 1153012773601722382) (lf 3350935) (lf 3350935))) (node (node (lf 97318121824421) (lf 131954482479188) (lf 97318121824421) (lf 97318121824421)) (node (lf 6912860231) (lf 927836086473179180) (lf 6912860231) (lf 6912860231)) (node (lf 68727060930605) (lf 1080973869248512072) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227961) (lf 1153019372147982372) (lf 3227961) (lf 3227961)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 17181311036) (lf 11208302727)) (node (lf 1080969475564863656) (lf 837753098675372056) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510223439) (lf 864791188308672558) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 1153012773199069192) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 107213658374184) (lf 8707800055974254477374) (lf 1204243)) (node (lf 136901614297241) (lf 86869740470302) (lf 136901614297241) (lf 136901614297241)) (node (lf 1040479) (lf 109964048269376) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 936839987327189004) (lf 8523849851) (lf 8523849851))) (node (node (lf 352291) (lf 1015843) (lf 352291) (lf 352291)) (node (lf 105015911309471) (lf 100066832859176) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266164902) (lf 1116992771468492854) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 1062927584633257998) (lf 3490065) (lf 3490065))) (node (node (lf 101716705222793) (lf 6346391613663047041048) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874249) (lf 11543740460) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 136347495694412) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 1153051257985663012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 1062977067220303976) (lf 40134926082057)) (node (lf 1499191) (lf 83571205832728) (lf 1499191) (lf 1499191)) (node (lf 16107839688) (lf 927847081589604398) (lf 16107839688) (lf 16107839688)) (node (lf 136355885498596) (lf 7674647250169005228040) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10268893331) (lf 1080971124496269356) (lf 8781713142954398154832) (lf 10268893331)) (node (lf 33539064487979) (lf 7379517371482252951582) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 13825065036) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 140749836845068) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 774711505958748292) (lf 878307492936286266) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691389105) (lf 819747499480105000) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608430249) (lf 1116994970223116346) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473695) (lf 1153051256509267982) (lf 3473695) (lf 3473695))) (node (node (lf 102815948431499) (lf 6715371531134182948888) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013001) (lf 8855274919476792344620) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203907735783) (lf 1117024657037197408) (lf 140203907735783) (lf 140203907735783)) (node (lf 3440975) (lf 936839987327369254) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 828755793951522858) (lf 1204363)) (node (lf 97318390292645) (lf 864774695634190360) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 9150512896649229615148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657386792527921232) (lf 936823494652559368) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5167489029) (lf 878301993096364056) (lf 8707800052675719594040) (lf 5167489029)) (node (lf 105015642841239) (lf 6715371534432717832222) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777815) (lf 131948912312366) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 8707718961494147710984) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462601) (lf 12214255651) (lf 101715094462601) (lf 101715094462601)) (node (lf 1423205656265465900) (lf 86867861667870) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 7852564517) (lf 1015904) (lf 7852564517) (lf 7852564517)) (node (lf 1157564758855909568) (lf 96766552866830) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 1035927981061849222) (lf 109964249694280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 1116985074618466344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 105561438453824) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 7010528450110397169700) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 882806693846089784) (lf 11074084997)) (node (lf 61027123585063) (lf 10201333784) (lf 61027123585063) (lf 61027123585063)) (node (lf 114363102445710) (lf 12214255662) (lf 114363102445710) (lf 114363102445710)) (node (lf 132506789224625) (lf 855758700151996424) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927828394254614662) (lf 819741997224189982) (lf 140751447654460) (lf 927828394254614662)) (node (lf 66524816023593) (lf 774706003769131038) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 12214829110) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 1071934784021839884) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10671546511) (lf 688195) (lf 10671546511) (lf 10671546511)) (node (lf 69823216705583) (lf 774711497971826728) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047274535) (lf 864791192335286326) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 801737500225060878) (lf 3178761) (lf 3178761))) (node (node (lf 101716705222823) (lf 139651063988308) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503794375) (lf 1116987273641312300) (lf 15503794375) (lf 15503794375)) (node (lf 110016824881924623630630988) (lf 109957605916744) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195197) (lf 1062939679261163556) (lf 3195197) (lf 3195197)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 1098982774495150142) (lf 13355835527)) (node (lf 1466419) (lf 837753101896597528) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 100062001020974) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867123) (lf 7231889363602151653384) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 107213658783784) (lf 1153051259730493502) (lf 12013723795)) (node (lf 136901614182553) (lf 105563719991326) (lf 136901614182553) (lf 136901614182553)) (node (lf 193520556818520) (lf 12885688384) (lf 193520556818520) (lf 193520556818520)) (node (lf 8523833459) (lf 855777391849848844) (lf 8523833459) (lf 8523833459))) (node (node (lf 1400995) (lf 17046683683) (lf 1400995) (lf 1400995)) (node (lf 864796144299327646) (lf 11274911784) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 62129454227529) (lf 9150449853951027707962) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227925) (lf 8707718964792682594318) (lf 3227925) (lf 3227925))) (node (node (lf 8560118009301034123428) (lf 6862900447727854010392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485861384) (lf 819749695282135084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574823) (lf 136347764326476) (lf 69826572574823) (lf 69826572574823)) (node (lf 3260741) (lf 792727004045983782) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110512261111941) (lf 3473789) (lf 1099008063262589036) (lf 110512261111941)) (node (lf 31339772698647) (lf 927825094444171288) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 105561438289966) (lf 64327135043605) (lf 64327135043605)) (node (lf 16645005540) (lf 7231952413996934955016) (lf 16645005540) (lf 16645005540))) (node (node (lf 10671546515) (lf 1335342) (lf 1153055658985029712) (lf 10671546515)) (node (lf 67624059232299) (lf 819742001921966110) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 16643981388) (lf 1892547) (lf 1892547)) (node (lf 141304358953199) (lf 17180360716) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1026915284114751620) (lf 1080971125435793466) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17248559295) (lf 7379562412976084877352) (lf 17248559295) (lf 17248559295)) (node (lf 136904835899593) (lf 1116994970491748410) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 101166881374228) (lf 3195173) (lf 3195173))) (node (node (lf 837764100167843978) (lf 756688308603781144) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560226109437932765320) (lf 864785691555921964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773452495) (lf 139646433460320) (lf 140203773452495) (lf 140203773452495)) (node (lf 3375445) (lf 1153029267886997542) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155659) (lf 3539285) (lf 1153051258119880742) (lf 155659)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 9150485875051465343020) (lf 7181279307) (lf 7181279307)) (node (lf 1144046262788341966) (lf 936823495659749384) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 900812294652502150) (lf 3408255) (lf 140749434224690) (lf 900812294652502150)) (node (lf 93696104730989123407757334) (lf 1116976278525444120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 109959484866606) (lf 974937) (lf 974937)) (node (lf 8121147447) (lf 9002839845076273135624) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 107214866432046) (lf 1153055660998295662) (lf 1253401)) (node (lf 12752216242) (lf 837756398552432670) (lf 12752216242) (lf 12752216242)) (node (lf 1990851) (lf 131955220676686) (lf 1990851) (lf 1990851)) (node (lf 140754603131070) (lf 936856480001851404) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 88859811120685952419553314) (lf 107215269232704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231119024) (lf 864783495753891880) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789159081) (lf 9150485886046581620800) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162407) (lf 129749620326420) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3162467) (lf 7674701312056231444522) (lf 1089541)) (node (lf 1062946280693907620) (lf 1080947480969199640) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 61028197523471) (lf 1144008871808499756) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074449) (lf 6272532570977943535624) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3154239499) (lf 107212585041944) (lf 1153055657374416952) (lf 3154239499)) (node (lf 9076653869361651925142) (lf 9150341752166807830558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1144050653250650158) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 1153029265873731592) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080595987) (lf 12483584058) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956091) (lf 927828391100006430) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638241445) (lf 16644014200) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 7674584203072756809742) (lf 3227907) (lf 3227907))) (node (node (lf 31338833174537) (lf 13086916684) (lf 31338833174537) (lf 31338833174537)) (node (lf 109964384813188) (lf 1144006672785571880) (lf 109964384813188) (lf 109964384813188)) (node (lf 130857723322538) (lf 1080969472007602240) (lf 130857723322538) (lf 130857723322538)) (node (lf 3359031) (lf 96768029589540) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 140749837828152) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 6863008534118911098904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523156041) (lf 13825065006) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818464106941382832) (lf 7674584199774221926408) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5435940877) (lf 878307491057238046) (lf 140753326932028) (lf 5435940877)) (node (lf 11511308765289750265880) (lf 10603577374) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 679963) (lf 113262180548666) (lf 679963) (lf 679963)) (node (lf 141303956054201) (lf 96768029392908) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302681) (lf 1597536) (lf 1302681) (lf 1302681)) (node (lf 69823216607263) (lf 837761893560336424) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257863) (lf 100063880249398) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 936845489046421518) (lf 3244301) (lf 3244301))) (node (node (lf 128104447402121) (lf 139651063988320) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 1144024264971386952) (lf 132507057823917) (lf 132507057823917)) (node (lf 3350935) (lf 8781505953182282924068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751537159) (lf 3375481) (lf 1098986073030033476) (lf 2751537159)) (node (lf 133602945163411) (lf 9150449835259330035736) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223433) (lf 102259682132014) (lf 6510223433) (lf 6510223433)) (node (lf 66528306045013) (lf 882802293115224072) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1243039678052057092) (lf 819749694678155308) (lf 1153035866970128452) (lf 1243039678052057092)) (node (lf 9150449853405433495704) (lf 10603986974) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 942181) (lf 13422395464) (lf 942181) (lf 942181)) (node (lf 68727329366077) (lf 104465416306700) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88255274378863047984037892) (lf 878307492667850806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 136350717116456) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820840) (lf 102261024456762) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424537) (lf 8560226076996030562318) (lf 3424537) (lf 3424537))) (node (node (lf 1400875) (lf 711652310450946072) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 9150404810258172526636) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438291503) (lf 1144027563506270286) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342663) (lf 855780697364217894) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 96768432242730) (lf 1204357)) (node (lf 33538124898317) (lf 8855211858086892765208) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551710789) (lf 94563637755948) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946257) (lf 140751447679056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812045835) (lf 3539327) (lf 1153035865762168882) (lf 1812045835)) (node (lf 135802102669491) (lf 1080947481775046680) (lf 135802102669491) (lf 135802102669491)) (node (lf 778263) (lf 8322121774) (lf 778263) (lf 778263)) (node (lf 16712130803) (lf 936823494652952584) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 13086916654) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 9150449838557864919070) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 786516) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969585) (lf 1071971067906097164) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 100616656707719) (lf 1116999922857476160) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 900812292772921384) (lf 1630403) (lf 1630403)) (node (lf 8855486620552901755048) (lf 1116998268757835840) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326247) (lf 6272640672762163413028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 1153035865225297962) (lf 4630585349)) (node (lf 34637770743847) (lf 100065759117336) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 1144008871808598060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191877809) (lf 7010402333927667777544) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5301854223) (lf 774706000279396382) (lf 936856480001851452) (lf 5301854223)) (node (lf 1515577) (lf 94568603549726) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 109963377180726) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543862660726840) (lf 9002947931467330224136) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 35738356146207) (lf 1080950779504492574) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443547845) (lf 837769592691966006) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 747675607495917582) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999397) (lf 13087244364) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 864785690750468140) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 927851479636213832) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 1062946280089419812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 127555160834108) (lf 4765048839)) (node (lf 132504104607917) (lf 9150404799263056248856) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412361) (lf 16643981358) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 6789149491433807593480) (lf 7852679219) (lf 7852679219))) (node (node (lf 149538950201356) (lf 1080971123556745246) (lf 8560172060188781084734) (lf 149538950201356)) (node (lf 136902151184567) (lf 86866519244830) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844098957338) (lf 136351925076026) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 9187586568371679461560) (lf 1062939679260966924) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12886196376) (lf 16107724912) (lf 12886196376) (lf 12886196376)) (node (lf 140200686117051) (lf 1116985074618056744) (lf 140200686117051) (lf 140200686117051)) (node (lf 16040911015) (lf 1116992771199860790) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 1153019370671587342) (lf 3375377) (lf 3375377))) (node (node (lf 101716168319113) (lf 136352529088632) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 11543511084) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957302050988) (lf 1080977167783411788) (lf 131957302050988) (lf 131957302050988)) (node (lf 3473729) (lf 8707800041680603316260) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2751668233) (lf 3506553) (lf 1071971072335528016) (lf 2751668233)) (node (lf 1089971177395601554) (lf 83569326784536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14027440328) (lf 102262903357486) (lf 14027440328) (lf 14027440328)) (node (lf 13724936101522781798484) (lf 140749300629512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 94563100622883) (lf 1153055658179723332) (lf 3691192343)) (node (lf 34638710399019) (lf 139648580960286) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892581) (lf 136352864600136) (lf 1892581) (lf 1892581)) (node (lf 1711436585663037500) (lf 134152230699020) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 125905692598437) (lf 107214598307894) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 7084369471799921393704) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506789404841) (lf 927843786141843514) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 1153035863346249742) (lf 3359007) (lf 3359007))) (node (node (lf 90068884478223274941366282) (lf 9371657641756916432920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 7600896322462261133356) (lf 119310502109321) (lf 119310502109321)) (node (lf 110620845065368920025317422) (lf 139646433230932) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391821) (lf 140749300875302) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 140749300908074) (lf 1204359)) (node (lf 59927477723173) (lf 10200924184) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388872717) (lf 94566322110508) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 96766150148104) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476787339) (lf 107212584632344) (lf 140749836877880) (lf 11476787339)) (node (lf 101717107859607) (lf 1143997876692549656) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038938879508502) (lf 6443139118) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 7231979435594699227144) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560971784) (lf 10939760686) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1423205656265465914) (lf 900806793335734302) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315693637) (lf 17046683732) (lf 7315693637) (lf 7315693637)) (node (lf 141304291852528) (lf 140753326931980) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1035927981128999074) (lf 1144021520621748288) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 55531042054213) (lf 92365419872296) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449976939) (lf 927847084676726848) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 1153012775078117412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 1153055656434892842) (lf 2483200005)) (node (lf 61027123585067) (lf 10201169944) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 1116987273910353964) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347121) (lf 9002650693891923230728) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113810124955787) (lf 10940039198) (lf 1044949469739221052) (lf 113810124955787)) (node (lf 31339772715033) (lf 774706002426953758) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901705) (lf 12214599734) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300009) (lf 1153055654153191432) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10551960982613777399822) (lf 1597516) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 1116979577328959518) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 864791189650931766) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 792727002435371022) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335525) (lf 136352529055828) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302181895) (lf 94563637510188) (lf 5302181895) (lf 5302181895)) (node (lf 62129722466349) (lf 1117002666804346952) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277113) (lf 7674674287159932289060) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 936853187909517374) (lf 13355786375)) (node (lf 131953275011240) (lf 7600896311467144855576) (lf 131953275011240) (lf 131953275011240)) (node (lf 7583965263) (lf 900819985864507438) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 792727002032717832) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 11275624488) (lf 9002947961154144174142) (lf 1812111379)) (node (lf 106115288604825) (lf 1144001175226794014) (lf 106115288604825) (lf 106115288604825)) (node (lf 778271) (lf 12885524544) (lf 778271) (lf 778271)) (node (lf 8389615731) (lf 140748628738060) (lf 8389615731) (lf 8389615731))) (node (node (lf 417827) (lf 1335420) (lf 417827) (lf 417827)) (node (lf 140200551866551) (lf 102265856147496) (lf 140200551866551) (lf 140200551866551)) (node (lf 1908841) (lf 9372062982216054931510) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 140747018305550) (lf 3522833) (lf 3522833))) (node (node (lf 128105521225897) (lf 711652307095502872) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485877828) (lf 139649520484396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826572574827) (lf 8322285644) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178821) (lf 9003083054849314373668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 1071984266475061352) (lf 79791760605869319544422404)) (node (lf 34638441930803) (lf 1143997876692156440) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 105558753935406) (lf 696403) (lf 696403)) (node (lf 16645005554) (lf 1153019370268934152) (lf 16645005554) (lf 16645005554))) (node (node (lf 10671562903) (lf 1144008871808172067) (lf 9003074071839315427408) (lf 10671562903)) (node (lf 33539064487963) (lf 819741998700740638) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876131) (lf 688204) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 104457765879820) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026915284316102818) (lf 900827140340645946) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575609) (lf 9371765736944066543656) (lf 12953575609) (lf 12953575609)) (node (lf 136905372803301) (lf 102262903668794) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 1153055654555844622) (lf 3490079) (lf 3490079))) (node (node (lf 129205167038635) (lf 7084306412609045069848) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 9150422824656682041388) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192058063) (lf 131949717749856) (lf 132507192058063) (lf 132507192058063)) (node (lf 3457359) (lf 1062940778772791334) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 855777391849996330) (lf 1335435)) (node (lf 130304007577771) (lf 900803493190025240) (lf 130304007577771) (lf 130304007577771)) (node (lf 12248998395249496195084) (lf 94564443127852) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419363565) (lf 1098953083653816328) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5167751181) (lf 878304192119652376) (lf 1153035866164822072) (lf 5167751181)) (node (lf 135802505322675) (lf 6862945487022662680606) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 136347495694382) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 9002866866674037407752) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 12215148598) (lf 12416393353) (lf 12416393353)) (node (lf 1564735) (lf 1080950779504328734) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 17046683744) (lf 6778560549) (lf 6778560549)) (node (lf 141303889133760) (lf 936826793187508238) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1384489) (lf 109964249792584) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 92367299018792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960491) (lf 1080969471202164800) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 7674611236765148987428) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 936849889374634040) (lf 13221568645)) (node (lf 61026049777679) (lf 131951596797976) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855844044942) (lf 12482723886) (lf 130855844044942) (lf 130855844044942)) (node (lf 141303419117745) (lf 936823494652624904) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113259295359110) (lf 819744752982736926) (lf 1062977062656868412) (lf 113259295359110)) (node (lf 66524816023577) (lf 8855211861385427648542) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 139650191573046) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283577) (lf 140747017928716) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12819095703) (lf 1597524) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705567) (lf 94569274638376) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449927719) (lf 9371810780636921724982) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 828759097989333006) (lf 3211529) (lf 3211529))) (node (node (lf 97318121824393) (lf 131954482479200) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512007) (lf 94566321864748) (lf 13490512007) (lf 13490512007)) (node (lf 110016824881924623630630956) (lf 1117002666804412488) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244349) (lf 1071946878650122276) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11208417415) (lf 3228021) (lf 140750240481342) (lf 11208417415)) (node (lf 11289920815357227327522) (lf 9371783742546483036184) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62128917192781) (lf 1116992771199516718) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528306159701) (lf 7674611221371986198536) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11946606739) (lf 1144021519011135528) (lf 1153052359242137662) (lf 11946606739)) (node (lf 864792845495894168) (lf 109961766567966) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 193520556818512) (lf 131954281152576) (lf 193520556818512) (lf 193520556818512)) (node (lf 8523833451) (lf 936842186350477324) (lf 8523833451) (lf 8523833451))) (node (node (lf 1466531) (lf 17046986878) (lf 1466531) (lf 1466531)) (node (lf 1144019871287689398) (lf 113260972589096) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 66528037642313) (lf 900822186498523194) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 1153025967741452302) (lf 3277077) (lf 3277077))) (node (node (lf 8560081976655523119240) (lf 7084261376612771282968) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614661) (lf 7600878308063751618604) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574799) (lf 113256140800078) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293509) (lf 765703200144965670) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 140753327489132) (lf 110512261243017)) (node (lf 65424767508519) (lf 83569326850072) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308436063486623812) (lf 1144019866924613678) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 7674674271766769500168) (lf 2023543) (lf 2023543))) (node (node (lf 10671546503) (lf 548910) (lf 1153051262549065832) (lf 10671546503)) (node (lf 34638576115755) (lf 9371765731446508404766) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892515) (lf 1015884) (lf 1892515) (lf 1892515)) (node (lf 141304358953151) (lf 936853181466918924) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368103) (lf 1116999922454822970) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 864783492532666408) (lf 12953526449) (lf 12953526449)) (node (lf 136904835899561) (lf 9372062984415078187066) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 11811651604) (lf 3227941) (lf 3227941))) (node (node (lf 1053944578930204834) (lf 774702701878804504) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262138234951729288) (lf 7600959372857044434988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9372026984762366017742) (lf 1144050653250683000) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3391829) (lf 8560226090190170095654) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p34340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f41d68ea2981b01842524baf8e02180259ec7dd1092218255bc05b033123be0ca8197002a13e4102485d8a923aa242dc53102ef05640bb47358e6a211241bc8730f0d1fd68b881f08f170564020853302f51cde35e858c8e5b1ca43c547258c021c0475841938a1600940c9850b004a1a7c081c10305551c8e00e81f504e1193635f8eb082eb1e2443a8792800b00140da81748be306d40ac85f102f213bc278916e8be3002c006819909f208020bad15511de3a8c0ac8177181a05d21e8ceab1cbe09562d18200800b001474741fb845e0f4472f4005a2aa394c12a8e5f000a3abc0fd9155000a3abc298817d82b200340be41fb82b214c410085a303f50f4611e823b22a509568aa8ab71cfe095474c83691ca6054c11782ef1c3a0244107831503d645c43dd4255a2aa09547558e8f07a2397c10885f1008245b470e45f1800a3abc29891550b2705640be43d1800a3abc12a8e8f0a62394c8aa815903f705f47558159001a01041008e1d1d46169420d821b03f63ab21d0d15f1c6509fe31b8eb084fb2ebc1288b3c84ab3ac48aa827e800b394c71f9155156e39fc002827b1d323a3c13e8ea9039a23bc751847d181e18cc758837b04a909f68aa8ab71cfe09ec74c8e8f04fa1b9c7558eb104ff0dec41b427da2aa2adc73f81a90a7a1a942888e3f0e4a15ac1e2885d0ce2216c391878722aa2adc73f86a50a2238fc0d4853d0e4a15ac1e2885d0ce2218439687dd0ace09fc13e827b1c0e38143b08ea3071200e41e883c70742125c40587370fea22242c98bcd0b6e3aaa2c9c847104e182c29e851102a6381c29685cd0b2a16842d184ed1d5a397c2c9864d229e1bd42f884050855217623e8ea30ec30e34020853307551c968aa8ab71cfe1a942888e3f02b220cc392885d0ec219c241bc63704b1001671f915502b200143b0c47d0ec10016729915502b200143b0cea3008244ea002c761039a3aa429e9155156e39fc3528511033e054c71f8039106e182c2b3883110661c8c39287870eb6100c00280e6906f38fc01c839107121d840e68ea90a7a455455b8e7f0d4a14440cf815322ea1c8c3c3818722f21ecc3db87250e5a1f6442e8837073e19c48bb8566a2f339fc162836704b145de8aa91771d5616d45e651778a5a172c2d085a30b2545d61c485110fae20c442d83a10ace19c42d991768ec3455455b8e7f11de3a8c28d91751d521a943b051778b9e3aaa3b0ce7f035214f412b860b0ace20dc39687b7058a0d9c12947318e621d828bad15522e705642938176981f38747518eab0836086c607517190e61e428b7c199002a08028b6cea308362f2a8aec49d05554556111821d1d563a3c70e8e5f22ba4554751916b8a6645928b4c6550cf5459e2e180a110861d2640b8748a2cb0e341d651638e8e1f6e43287daa2ab387401a82231d56106c28b83891d1e087472f915d0b3a081c0ac915502f614c475786e70b86210439487db074211f471f51559c3a00d41118eab0836087472f8091040e05640cf81b5039a394c754853d22c61c8c8aa51639d56387428b8389012216740aa8e8f0f0e1e44413914f03de07c42768e33045e0bac17a864b1d3239d4138801722c300748afc14101754576048859d02aa081c0ac800f004e01047518e3f0712145c20d80a10e8a1d1c39187290f221f6c0f883a105d60bd423e8e751d5e456632a8270956f07240ac88ef1d462adc0bb8c0d9c7e3874013800d07120564278850d0a5a14c47558eaf083611f41d087db0e521d1c1008e5f1683024410980a0956f0724478c15902e923be0ac80410a6605e241ec37904b107ee5d988f1046608fc72f8e3303f6025c0fe41fb8b4a3ab42d18eab0b2a07ec5d98ab7107a394c11e8e691d320c0c73a88ef17ba0d5c8ac8c1900ba17a421d8c0c91df23bc13c81811cfe2d040e481d71c8e3aa428c860d0b8205948adc84117fb21943bf483d8b4a2ecc55b81fb1d5a168c755859509f223c402d819d0332456c74c8e69036a07047238ea90a32183429c85c1182620f41288723017e2ff44238425066217aa8adc05b22b30d5405d4ab79d5a38cc21f8241181a3a642f480b318320d6455b51578a3200dc0b551558e8a0282415c729105613b28a9ce331d5a454604b85d38b4a08022e7c5cf09e2174a8a7c155009a08c40c4514d8e9e030e442876e8183030400a80c293eb0af415a82bf13e9452e84f90bd06d243628a3d14722014526024853d0311451e882860d220d162e2c581cd0a4208aa752c0970b46081272ec37110d621b43e647eb90a61faa2c9c59304663ab41e68ea48b27397c1e68e5c8b23164c2778590a28b18fc12d514387da0f8425251418b4a180a89fc30304e6140410244038a7a062a1fec40309320ff289ec159227714cc0be51398dfe1c7289bc4bf024944d640d913390f61ffa3fcc87b1035107e202841e8e731ce43fc448f892a123c37a513187761102303c5a50409181630384f90c0944be08a912d8ede22143b1512b8d3a0d82894c6f5224f1ddc411888ca24b03f40a2512380fe0ffa890c95312a2142a88fc4bb05721aaa88ec32b2229446e26884a909b9446623084dea22f290467082b3197544560798134a227118420f511189a211ac886510f89a21184886c4b509b1392601d802f1c91442e0aa823705de07b2884c15102cd) (ReplayFast.packedGroup 6 0xde48bb4e07975e078470351778282053a8b7c05909491f0642487c085430a8470e5143812a08c40f7513f846614fc8bb4e078c5a0dec12d473782be0a6c0cb42a18b2a09fc72f8207000a391c0a8803301221cdc75585a11d1e3ab4150877b10e61e440f881ef22160bac1198e991ca6303e14d91808543081c0fd8e7f000a391c0a8816b02c614540d08ea90542394a430c14106b91cde002827f0b5208aa337c6950c9712f42c486ce84ff081c0af821f1d1e3aac70e827f1c7e192c1d0826c8c97001472381510a3200cc0b58781109221840af84f30a02141c3258655040a3abc00686e7181e19ba1d0c15f0e4609d470e8e8f03f639fc0028e4702a2081c10f8eab0a3200cc0b5877b10e61e1c3be88750f66057c102860709e213e428185951d5a381c3738eaf1d620e8474c8369227e067c0d78ea90c761cda89fc1fb1cfe0b143518672874309d40028e4703f639fc0a8829b1ca6068429f8187031608fc02283a09c0f001472381510a3200cc0fd8e7f1d1e05ac3bf88650f7e210418e85c309fe0da420d8ea91d323a8c14e829f0d67450c1d2467982be0a6c139913f09f600540ce43d182a2068411e818684ff001472381510a3200cc0fd8e7f02d61dfc43287bf05d60c0c74c83690629099e04b820083f709fc1458e5305123a64133826304ca09d4734815f23221acc72f8e8f05d60f443bd877f10e621943c387bf03f63abc33c8375843e381a0fdc0051c8e05441ba8ea9034a14f40c3818b03f6011410f81f522de009402188638a5e19ea1e8c0051c8e38fc01b815107a11ace0028e471c7e00dc747815104120634439877b07a305ac359851d1d520dd4757418d8f0e1e440c643ab8a3219321bac523075509fe0028e4704fe3aac1ba82171d1d0dd674780051c8e3874019827f1d560dd43fa8eaf0a3a099c17581510dce0f42422d1710ef51fd60af865504dd1f7e40b87de8f33001472382151d1d09fe13382eb1cd20014723815104fe081c10f83091cbe387404887f50f3207c42ca859f1d5a172427787248f33001472380330f2a1e6443287c70efe21143598ea91cd2075c747837502be09bc32a91891d5d1fd610f8e5f1c3a02440028e470066081c0a886330c463aa475686b30b3e1fd43bd47a1906e1dea359c0050da6391a326c15102d50f460b583ad8efe21943df831a84ff0dd4734815f04de13cc280827f0b990dd600e83751d1e081c0af80051c8e082410b83d086eb38fc133826901aa008c00783751d560eb475784038a5219ea1d6c0051c8e00dc0a8851d02d61e04424875f075a039a1bac0051d1e38fc13382eb1c8e05448ab877f10ca1efc1ba87a11d5d0dd671f80d51cd2057c3268403020e0b8c1728375037a092c74c8e530cf307ec5d44403800a391c0a891570f0221243af803701c90eb623e8ea30a560eb21d5c6c10cf1099e734826707023ac2133c3ab0516394c1448e9904ea4644734815f000a391c0a8826704e24564757851d0806218c0b544038a02001472381510ef621cc3c391791d5214f40d28403030e01341178e330d66397a8bcc4fb09e6075c8bc863b1d61099e1d5828b1ca60a2474c827523220014723800f004603541338e3f006e465c757918d0c9a19e28c6c0051c8e0544278850d0a4605ac754877b0a7a069443987872319465e0028e47006e054428e816b0ef61e0443988490f0e1d7c073847d1d460eb427885251d5214f40d2918da31a061c1178e5e87574644734815f000a391c0a8826d04d613cc2838655001e03547578e3f0a3a00dc0b5877d0f0221d442488330ebe039c072847d020e3a8c17182df07561a8c0cf81d7037a0f147548e53232b14f42b55193867e2b728c8ce8f231f001472382151c39063611782ef03da07ac2748003031946360af80051c8e0544102801d012e09cc7198275009a062a27fc60d09fd462e04880a0a31313ec279918922f345e42c65189800a391c28e860b0c5218cc7568eab0dce13fa8c3c38908fa0e7a8c2c15f002e09ba8c1c603025e109405a518182be13e4280819d002e09ca8bfcead1d32442e2cf910aa2fb057c00a801d033a13ec139517b800a391c0a88163000a391c431c0371c7d1ca60a8851d02c91ace04b820489ff165c2df43e190c63ac2146c77f10ca1efc18a42818c16172212fc091000a391c74c815104be07ac1778e8e84bf1dec0028e4700663a640a887950e521e8c3598e5302d6058c273850d0a32147428a851f033e06847558eaf1d523a8c7348e7f0d8218cc2c8858d1d1e0f841f684fb09fe151417784a5051a39d4140825e851b0a3406e826ea2f31b1475846b38ef6001472380331d3245e4754917b1cea0a862a4815b000a391c0a8816b02c6143428c851d0a3e067c7558eaf1d4619541c6850b0b8a16342c786b322860a8402f819aa2f71dec0028e470066054417f816b09ce098406c8e3ea2f31dec0028e4700661b4e0a8851502d500160028e688d971b2c24d86d2906b219441a517782aa1e1c3c88189000607ba8bac5010c011c863908008a2df3874755838d1d46106c49b4baf8a8618945d7516d8a5a172a3aec75d22ab21943df5153812e02ea89dc1430175381e75587a18dce0c6a3b5c8730f411cee08a873b0ed5218e380835e8e6319bc073873110c505ee0ac852702f538160ac817a981f)) (q (ReplayFast.packedGroup 6 0x46b636a8e1ca357124c08851a980e204428d3c4b108ce136a8c4c7c90fa22214411876f1042462409a4e079c0e03b441281350ef31f543bc47a990da1ea28d2c113234720748d0c86d0ecd467e2d991049d5f3abc1b6485f8fa2208c41084dc8aa7154c441466b863619ac3df886510bd46762fc843aa2bf134409584db10322214076833b22bd45868b0876ea33710dc30147778eee3abc1b7519986b21c328cbc7d10e4a04da8c8c8231041463e07687fe811303fc1df84a4810f021c0058088a31b0acc1b85189891213728c1c07107b145fe36d830f0dd545ee2f985f50a1545e62f086f68f2713543c95161910a20628afc76f02691e4e26e8819110a1dbc44187928f3312bc23b87988f5f1f543d75155a2360db489fc8211d5f208c3e84ead897a160c3684e5f8daa446c70e8e539032391e44288829c7f1354346832d0de9387626a868d068a1bd2703c4b509b921e637a8883110a1f241b648618b0621061dd8400907b1d34375480190f621e23ffc4d7064a04ac09a47f990da20023ccc48302261ffc43d87648f2704d424a86f48f231a443888787869e1c1a3bfc7ff10f61dc23b5c6eb09ba1d363fc88788e6f02bc068472590461dda391c821104621ba33cc76f0aa722143e445518daa1baa0b3c03b02cd15362a9855109490f462d2860086f71a74383437590461da212fc76b0ef507ee290858c816b02d4734418584f614fc1e840b5800a391c70e803303f6097c05a8151030a0bac18187991cbe058c048877b10e61e440f8859d0b3e3aac2a68eac830b3a3c8c781fb22f61dec4398787030a397c1ba8eb0830b07ec12f80b502be0014723815103fa07fc00e80970a02169413986791c663ab413a8e53047e01340c2437584be0dec0fd8e8f231e45ec3bd88730f220014723815106ea18b4756859f227e0b0c7298e33053621821bac25f06f60dd2359c54f0c011536311883c89c7150c0f041fb84be07ec73f80051c8e06840d78e5301aa3aa212fd19104bd0e868aa877e84bf097c1d043e1897a12921d0ce99016a07ec73f8e8f06d22f1a1bac0b504b10a862d181fe84bf0e14758418d8c6614842a481c10b1905ae26086910d9d03560af829b0a9207040cb40b5816a081c0028e4702a23a3c0c68e5f043e3aac70e8519006605ac3bf886510821efc12f8ead0b2e035475786e709fe170c754841b1d623a8c15082eb063a07ec73f836706d23a641ba83a101ee0a741ae43a18a4a0e3435943758a8a195c14f86ff0d6e1a82150c0051c8e063472f821f1d5614640a882071d1e3874019816b0efe219406a8eaf0f7e0dd206ac655000a391c0a8820703f639fc747818d1cbe087c75585191c3a00cc0b5878110921d7c05a810702be0e8415083691d320c0c06a43a18caa00147238151040e063472f821f1d56146470e803302d61e04424875f016a041c0af82eb01ab38fc1d080e501aa09ca150c18d1cbe00147238151040e3a3c10f8eab0a323874019828d02d5097e0c68e5f0b4a07ec73f80051c8e05441038e8f043e3aac28c8e1d006605ac3bf88650f7e3ac4316825f1d320da41508eaf0dce0c72150c2071d1e063472f821f1d5638740028e4702a21464019816b0efe21943df82a105d60c52150c655031a397c0af87230409097e2d2815f06061c0410286010c0a025c2a6843c831b07ec73f80051c8e081c12f8e53034245ec3bd887305423ab40c68eb08543167c89f418d83f639fc002825f1ca606340f38e0704ff1684115425f83f639fc0028e471d1e081c0af8151054209fc0d78ea90a92217439b8e331d32025411a825e84ff02d4083820722f61dec3be887310ea1e443d9827f02be0014723815122f2065c00b805b09f6153c1398e331d5a0bac04a859f047207ca150c0051c8e3a3c1038151033e45ec3bd88730f220a842a7915f1d5a38cc161c59f047202540f742a1816a041c747819f040e0014723917b0efa21d43d9827f0ef621cc3a68791049a092c0af8151033a011402d8e33012a0a8474c82c304723ab41f082eb03e2165439242c3812a0014723815103d607bc17585950b3e0d748c18eac8543025418f82350f2509fe0fd8e7f04ea0a6c16183691d3102d60af84e31ca602d402d82a104fe397c10381fb1cfe3a3c8bd877d10ea1ecc8bc824b049a457c0ce827505363a641b482c50d461c7c758515f80b645e4150917b0ef621cc3c884fb0322153c756859f22163a648b0815f000a391c0a8827305d607c4045915ea2f30a848bd877b10e61e440af8199032a153c14d917e90bb15240e08ab6854307ec73f815f000a391c0cf81af10ba066205ac4e31ca60a8413f8e5f1c6602d411a82391d323ab42a78737049a1c9205ac27f1cbe02542718e530542081c0af80051c8e054474791790f260a6c8bd877b10e61e443a681ef03d616742cf82eb1d563ab4311854f0c061cdc0ce84250496011405a812f06b91e4e10380051c8e05443c9517983f639fc0028e471d1e138c729827f1cbe081c0a8819f035e3aa42a487370f273a6412fc2ef03d61e44439825f1c39138e13f8e5f040e07ec73f80051c8e06840c691791c6608c6026823102a21e4c0c484e309d2059442291428f2705443c3878910e621d43bd879302ca13948a1418d800a391c0d0820702a23a6413d8e8f031a21cc3bd917aa2f3) (ReplayFast.packedGroup 6 0x49a61dd843ca4cf178c0588f6aa4cb0e4c928526381de0ae408a52618d0646d292fc3b1085549762b3880b901620ca8d7c55f235d496e44692598e4a04e292bc0c324ab206426e52538daa1ba2928c665223644d689a847ea49f20640618132a49b394c26e524ba266206c26e524989220f62923c4812266206c26d47398e72215291ed23d0e19491607e8024a4871a0c920c6d509a948fe2d98618a47b17542174799866e04d233ec5570d9d19de33e84f30ced1da6257866509061e6489984950ed148ee202842aa473132c21552378a2a4422910c665243f136c89a848281bf03f406f52018a9e06728f5cbfd02c5063e397880c8207063c0815189a3121a9a8f4c71f239947663908758a34f199488f513d808244f28c4c49107ad457e2af86b0a2af04cc8a4c0c32287206426d5119880a10a2477c5e106861be23d8c7210f61221636a917890f71c9c3a348758e1e3ab2439c6950d9d21b61dd83f890d70adc90f486580ae12922c8c5290a561b2424f83f88b17162c2c8485f89a6488242cc4d12231214e268885e909713448c4484982564762423c12b240120fe34691e8907712d48af482f88da47aa416c4d1234d059e28f81669053057447744ff8a1e13fa150c15d0541209e0a99142904706ac8a446f582a2455a09bc4d7026d09860ab82608313054c0c4418782a6061a0f7c15503dd07ae0aa81ea83e305540f841ed82aa07b20f9c15503e50e761c4839c873f0e241cf416582a20592215c4d30855120e23b848288ff11dc23f44df89a2137a26ac4d50de904ee26b813a8267135c099413989ae04e237bc4d50ded1bce26a86f28df7135437d443189a610c2217c4d3085d10a62698428885b134c216416982a205a20b1c15102c51d5641187548e4f219439347b590ca1ed2405c87510151f6643a87d88f7b21d43de475b90ea1d6a3bec8750ef9205e43a883e8ea7214c3a9449790da125a3f7c86d10d5194643d86508fc721ec3f147e590f61fba3e3c8850fc91e6e442879a88171f1c20547338f8e1cca40ac7c71095204e3e3883a8fc31f1c3f043b9902e0ee2096c81702591d0640b87408f6f21243db475f90921d7a407c873101d1c864398720902321cc423465190b21942276c82d09d9203e41384ec901b20bc276480b905213b2267c815099d1fb640984ce8fcf204426747e5901a133a3f1c80f099d125e405849688171fb420543b98fca0ee23b6c7e307711cce3f383b8825b1db409640098e660022395c72b00111c9e3938008a46b1a0c8eac6e102564752919c53d0317054c0c544d989a21362918c0f3026b135c09a522f896a136e26884da8df3135437c511f8d0e447a88ec4d72239480e260920285870554161426782ba099a337c2d30cdd2ade0ad8ab69d4b0574752515982be4562916c54f2281181e0ae8606874b0e341d2417982b205e20cdc15b033506760ad819c83fb05740fe419982b606620cbc15b032d06560ad8194874f0e341d343a9871a0ea2102c15d040907fe0ae81fe84070574101420182ba080273ac0b51ce909c60af827084e7057c139426f82be09ba135c15f04d509b60af826ca4570d548e9485d82b621722f8c21d0be148a625e85830d9d489e1de84a4a44b0e4c1ec522388be16cc87c52218266132c215521f81de443625a84d1022a468c886521d896a446c39dc73b1049486e2c186c8a43346fc3555217877612923dcc7b90ee148561aa8101054d484e402887ea423155c32d86caa41f03ec092520d83023fe226ec4d109b9476607691d8a417135c0768134a413468408a52078aa60dc23f4c86d0fd1043e8d1810e8ecf12e408a436d8ece21b43e6836c9107221426a88830de91e8e43287a2a40b1c8c35751298dc2135419c868d0de91e4e3c98489090e44a2901c69505aa1b42900c4b30dc20cfc3c951ff8d0e1aba8fec35b06f5120623b8480976b02bc5da51fb857a0dc28fcc6910d9947de1c983d6a3eb1dcc3d482868e5f002440b872e9c0f135c70345d382ba174a8f9c0ed022547c60378114a22b135c1a29114a3df06cc72551ed89ae0d0488a51eb87764672402c82310091f5606987578faa1d5a3f9c2bb1401095644287f2822f057412a410f822e122408751e98686476a8f3ce47109947963d387c8a3c712242438286a3c320943e9837290a3214c42851518d3a45448cc51df86620dc28eec7c906e1476e0c08286a26311b4898479d90a61e728ecc6db0d06475233cc32501da0db433c87fea32f135c056919706dd475e40087caa2a30d5c8a891d2a3ab0cfc894c4d52251470e8e186aa90f3135443c476f89a20d1c3b78885103213728e9c101028946d626886d523691dbe3b78883026a133437a51afa35e1a9a894d1290269474623b86650905473e187836ca39b0d5c1bd51cb8cf20dc28e4c4370181471e2a9836ea38b183437451c3a26621a23b5c4d109661daa3dcc87b0f71470623b839308fd1e9e44287a68ed321a435544e189a2219c435886f110a21b4411876f103a1da409c84e1019204528dfce4710cd20264428809092d46f634b869b0a1546ee89f83709d5f133470e47d38faa1f4a410c821061e3aba8dcc88b0fef214c3fb51b780e204528dac6f51ca613728a8d151061146ce25b91b18abe1aba8bcc4d5068e45e226cc4b108ca13628d7c49107b5))) (q (q (ReplayFast.packedGroup 6 0x9d42688bc7059e1a543e185ab25322fb45fc88ed11d24bd22d5c0ed04aa030c23b8c0b187623e447b8bfb00e24a1c09586db02224c7409987c70dd2038c07092ef014a02a42d580088f871a545e382cf2236206c40e91a108d61fa440087e51032030c60c8bc705d61a5416780ed08d6446c4128757103a46843f4881b100244cc40c8e4704ea2394038921d02224c74071847f07261f0c18a855117a923966048885176113b65e38149222220640618e47261613b45618ac515621b5434684d50f6f0d0c556479988ee2004899847f0dd619441cb92d1062913b68888819018603b427693091c8e030c7578bfb02561e62276c0ed178e444440c922108d62f2c23b881d23421fa440d88010fca391c06184d111ce19fc404838b263e2fa44728beb17b61b5403883b30de6487408885d701c6038498d86610cd246ac27685630f6e0b1298fc0ed1d5e4b8c5e048e785d603b488888250eae20748d087e9103620043f288191c8e030c2358c191d5e2fa447288e717b64bd636a8071243a044498e80e301c24bbc37583150f871efc3e187b50e924bd260cc0ed181630ec47c88f700e2044407180e1263a4bbc60c531d8cb619f48d55231978e48c49888bd2a5eb4bd4162531186a21a74975c7110e0d48c65e3923125da2f9c88880ed1032030c5de92e386824a860568138a463052423591111032030c55780ed246204ac41d8135066e2eaa918c79117892f2e15782d925d62cfa5dbc337025620640619230908f309c34193108b5f2f3c5e3814925ce4b8c95084bd078a2edc5e58a0b142628544ea8a112236199436a88470b5d2f2e97392a1178e4b8c5db84bd17a62f34888881d0fde206c40088191c8e2f1c0a48bcb263916be2d7881aa63b2b0c562866525f54c1e7578c3aa4434c1c5f34bb7976e280260ac33b026d2ede5e38149097a127424d8c1506a20aac0bf9221157611ac88888190f362edc41d80ad17e20c2438681e70baa0912910cbc702922f4c5578bcb88d6446c40d881901862f543328bca982b2f345e38149097a305488d881d0fde20640618bc717ee488456191a71561488688d881d0fde20640619221234e4c745fc4bf7a5da2f9c5fb931d82560cdc9054c15978e12f460a931d24422ac298ed11b103a1fbc8d38bd4a44303b4235911b103620043f2881901862fa447288e70cca4944910803901c24c6e9778bdc982b126c1a7870d0baa446c235881f10a230dc91f8c14a6331eb43d4872511123aba98bc12b067e1b843c953158d061aaa989d29917894c463b78bb6a61f2f1c0a48aaea61b20ec5e0530b984e2f847578abaa6132fac94c8bd8a60f391c0618c391d5e4bb2982c0ad17554c0e29485a10a154a869508bcca603309c4428bb6a5d32fc441d8bb6a5c301bc160910ca5432f545e392e725c628045e78bc7223611ac40c881b103a207c06187ef10a2052455792e117862f2c32d866517a61a54366838525412f2e076913311c2238c23f84830072038497e8bcaa5c34b8472f91a7167e2f5c5e9858925d14bfe40687df07394bf63f2880125dd4bde03792f7058221bc1ba8114a5f71b5434186e90d4e183437952f9a23620743f786ab092a487297bc2c10ac21ac297ac06f01a2034c04680a0a54b02bc952842ca5431a5432d866f0d9e2cfc950806f0dce398c1fb904ca5e7162436852f1899a04ac2d752ef8b661bbc37484cd09921b6c0998421062a0234054928ea5db052456052eb80de443443580ed156305245584ac582922b122d7c801226611fc24186eb0dd200e418a85b30b5e1efc3ed839ca53304ac94c52e98d221c4436852e7a5ce282c25a8c1ea5cf12bc2548a0ca5c72f34971838306fe1a8c33b90830cca2f52972c5b317954b8e5e992e308d62f3a971c2d9167e0b3c157814925c2280c5588be300de03b488652e194024b745e752df8fc21e1296ec06f10d54b6e834847d1f094b662c286caa5af17f42fd850aa5ab14ac1d447fb8e0a1c1c2ea831f0ff610ba92fc0af24bd4b4e36d87c68ff71fec3bc8136a55b4ab40995273a4e61dc2968c82b0f7d4b3e29783a490e31de443852cda3221372965c75711014b261dd843aa58f132421052918b664a4420e52c590fe4b0e8c884de80f301e407c92b0a5830ec488c52bf8982161416e86d0a48f12a422c8393248d4af62c282dd0d95492e9258482a577016c0ce528787624a1a95cc3570e194ade34887048cb3099432c52b589321284092440b8d1a4902004c40b00114ace2bf850aa563130416e8124a55f1fdc40f52ad892610aa955c44922314aa619b812b24614a9e217842d09264a962658132a5470eec23852a18aae187294fc5d50e194a7624f8442a4db01c4936529b8a86180a94cc33f2415484e90986e8a52f1fa41ee526988da49a294ac7e907b146ae1ee83db08fa46aa949c42125231324374528f8f821caa2aac1910d3e1552946c6950da14a2e34e835b0e194a260769287815e217a942c3590e0d4a0e3fb8774a503178437b527f8daa1bca93ec4950d5549ee26486f2a4f3133426a51158186391c757ceaf2229205e40b8832a4ef1b5493ac6830de546fe05683470272449c26a4e1d9c3a46fc88f5273a26611fa938c0970ba549be1a2925b1c3949b625a855f07ba0f6c2498491022211f4353526b8d0613528ffc2b923fd) (ReplayFast.packedGroup 6 0x9de88a881880134b9c13b827d09c228045e38149001230b455e8c2f185603b434186d5098500265e3814909a2002455d8ac3115e22c49768ac508ee199492886830daa446c3b591b51032206c40e8e47226620043f786f309061ba435586a70a2e165c160810b0a7221bc4048ab3078e0bb42b48651101500260768009108e308a004c0ed001230ec61b86830ede2efa004c47701da134488d881910362074061913310021fbc435866524a2120c07180e110de002491a87ba80130e2406188f700122fea437c2eb17ae1eee341855110121aac35383150582144c29d87ba90d703b461c87b717791eee1e386ad8ad220d43df44e184fa2f1c13b84e10d5a2f1a3b2c33b1ebd1ab634e835117a2166e389870689db0b2c1288386801304ac36d81330f8e1ba405280af0152166c207800889c305242708a0b141a275450180f3223613b440c44e18292138455e8abb15864bb42d78ab089c34b9c26b80ed11f2138460f8c2d17c6300c615847705721a1c0388665022a1d8c3b28375101244cc437847f078e1ab2270c8f901da4b9c2708c23180223945f044e181da21ac3dd84e118122fa461b88e588ce01c415c910c89c303b44ff88e508ce301c2708bda8f771c4c076834f0e120c2418385f30bf209741008015001a020c23787bb09b639d440c807101862f6c9718bb091f34b9c5e78a0517c2308447c8bf1176e1372502c86b11f228145fc8be92552030c40c84db08c2305a502c71301da27fc2228455140a2cfc12885870c8e17e45f78c1d17be138619b82b909c2469a502c06f243a0b0415b8be693ff136c40c881d01861fbc5fb91a7178523e6389834f0e121c1c18483070be61a5c100801d04dd21ae6198be5186216be8d385918e46446a13ecbc702924b9c13b827d141628345098a0f13aa1c542c88a151cbe280c88d9317059e1a544128a0511ce1d5c1a58a07070e27fc2338251015a2cfc2d5c07301a116462d580c31032136c4168455140e20bc504427d978e05245578bc704ee4b9c2d7827d0b222f3c5e8886b11f22844416881901864c4a508d31717d923e66058bfb08ce4c32435c715059e0d2c1c38251167e021c03788f910d6119c41688250eae03440568ba890d721ac5d848f998162f04233882d015a23b6412875701a121ae1a38ea08b232f1c0a48aaf0b222f3c5e3814911da119c038882d10322094061875710d64c14068486b81da4b8c47c8bbe84fb16bc5e3814904ee09f4167869511ce3084614886b157d239e38a8eac90d71a54167886b14223ab44734a118e2a239e61a931717e921ae34a82cf097a0d2c43586d11d5a0e1c2c4825690d703b438a911b186a20640618bbb0f6f0d1c950427d8b5e2f1c0a492e704fa2af45618ab1158a1a343db91b484fb16bc973827d0b23309460f8be1184e1a341a291b484fb16bc5e392e704ee09f46148be3185e0d140768591088a11b460d8c11015e101409c87750fee10b42f48bb884fb09dc5e388e704fa11142c8c5830e2a12f42c88ead0d96127c1fc84010a5e00fc8b245918b061c5425e837f0c8e19242d085910ba109f62c18bc70e2a12f45e584db1d5a1b2c40c881b104a127c32d80c3226620043ab847f07220ffc1fc806308da09f45f48beb17be2f7436a80af0dd2106c066427d81da2f1c43592e304fa0e1c18f8bb50271239e61a8c331cbe2f922d7cbc7262216ba3ddc46708aa30142fc8bfe8b5f2f1c0a492e704ee16bc5578bc70f221eec60f8c0117c22fc43cc92a88f772f1c3c887bb17c62f6c5ec846711cd1eee5e387910f762f3c474c46717911eee3dd92a90186206426d8bce91cb2fb42338bf28f772fcc88d8819018623923ccc0c3103220b22d7c7110d22052497385af157a2afc7568bcb06ee115438585f9157119a62fc870a8b5f2f0c07684bd0e221e4434885af1d5a1b445fa858925522cfc3b9806f056e48222d7c0ed055e0b6459f806f022a1d8c06192a9178913b606192e313fd09de13b8bce898746fc5dc43b3815a034213bca01178e05242d784ed098609dc1d98c25157611ac88888191c8e4c043c892e88767052424d83b3155e446c40c8e4717ae2f544428ba887670d449754277978e05242d784ed098609dc55d8be1222220640618e4726164aa43c88bf084ef2f1c0a485af09da130c26892e708ee446c40c881b103a391c40087e9234223a423588ed00e2284456188af11622ac456280ef22521b54346921d101246d437983b304ee175c3cc86610cd246ac407860d0f762ab618a86ec9423446c40c80c31c8e2f1c2d784ed098623a4508930717d128465e385af09da130c474911b1032030c7238a1117d622145d54a1181da4b8c47cce5f178123b655a8bdb1812397c60548e9a236206406181490f2211ac55788e581da23945ec88e790762eaa472d2e325522eb2276c4ed14022f345e392e70b5e052488d881d0fde1fa48d088e518122ad488d881d0fde1fa48d088e51036206433280c301da4bc409980ad17612396235926c89db2f1c0a485af25ce13b45058a1313aa284488d88190186391c2d58a15110a27fa2d5c7110d221e4450292a914060d4438344eda46213b45e68bc7029216ac55747c3867a4a022d5d11b1032391c2d58c37187222145de45aba236206c40e91a101da11ac41287570fd220043f288190186)) (q (ReplayFast.packedGroup 6 0x4c7e2a48196a63b193c130531b823e053a984c12b2415074e29381d3007a05e20e3c1c7261120c64088830a6271d043c1530d880a1b54214530b8a92066a984c54900aa066a64ac5df19294c1e2a78196940f167c1198a06a60b016c0ca4c75815e31d22e0c5970b814c06199834518a94bf602a8198a5f301540ca52f58a92066254eca9d15560d045bb4a9d868e0d0c54e52f18f424b9a972c04925c94bbe0df80550a9e0662976c27b030d4bae024818aa5d314e42b452e7809a08fc972c53f03114aee3058fa6a48b16949225287812e181a936c4a909b549162a78608a46b182c30252318a9e2ada910c03302c5487e26086d0a43306c47305205805a44228f8c5a3043e099a8ecc5192362456c2e051c38a7214545fc91b0a33716842a78621233546c60199108a34b17a437b516d8762113c215515f8bc6114c216501f89461c14383854f054a06727d3c5a10b913e8623a843a813302dc04c4f9f8a4214a43644ef78962113c26d4ee1847e3fa276ec4b109b51f0e37087c29db7016c406442988a6177c76786f3090e124426d92af08513b3e445888d0fee4644214848509b53b367728fa704324142764c22d03fd3abe01f852507e20ea2726c851103d302660481b1034a393272fce5f20a930266048e409cbf3ec410a8ef09c3b17e423786489bd737ac7dd820b1df137ae10782091d9930ee8108edf042a3e7a60ecc3b183a3b6c1068ec8983b084c60e4c3b9df63ef41059022986f30dc10782151f4130de77082091d9d30d60d28164986730cc61a9029041e3c0a61ac21104363b72619d0ab203e084c77b4c31829a0022616d0111f5208248244c2797fa1932612c2f52055308e254921e98431d5c4124c1f829a306a60ec2191f35306e02582e498330cdc82f4bdd866e2f7260bcc4b03d2332a605c5a503fd30260d58f90980f12cc2b0920509b930160e588f0980314b40bb4bff8a9e4aea5fdc46108d629c25f9c4b309b92fae0a489d897bb0cd45634abf8b0e282a4aac45f09b524f605c80b7004924ee25a846700e2136c8d192629243192421b86429017202c2b4491d89fa140c301480f89e2180a406c19d0d36153c38647dd815e10aa13bc27709b9131e015920b0272131c0948127008e125c073838b23b11da60a9815705091b6636c85b525c91b6667f86858b6e2f52340c15f02ba0c1449346758caa16b62948674898b15340ce43b98a3e0e7c96f81688097012c68782cb196e0b6468d8d1d029219dc1bb838315ce199487082d78682312a025c04b05b20b5c2308cfc85af0b5c16c804b059632ec07784b509b620640618c4f25c60524575410988ce2afa025c04b0212446c40c80c307720f260a48aec87730b5c1658cbd01de4b8c628410980960f2416b84b505960abc1b3866517e6446c3b4925125f2247449088191036207407180e10722018c08480c30fca20043f7915f0d6232bc2ab83fd088a052456c8cb10b664bf4089c6e901af027c963404b85ae12d426e82d7059632d407786871a2a24f449d83c9096a0abc40c881b103a1fbc8d091b1223e47fc32e86630ab204540898cf700561f9426885b308be012c20e839f0fae1f74407875f0db2039c23d80d70fc5012e2628405080e2024406804b0771107e25a84dc87930f2416b84b509ba206406182cb196a03bc0a48bdd15c90f2616b84b505960abc0cf911b1036207489988010fde0f2433291a70d5611fc24186b1123a248424a86810d0a038c20f83cd07a6443220fc5130ad220c4419880f0fb21b641ce85ad0dd10f2688d881d0fde206c3f288191c8e030c23b82d7096a134416582af033e32f4691868701de447c8ff88090cce107c1e4849b02922bb49548eaf19a234ac2cdc34f0b350f261d7855717f633c41e48bfe883f14ec691895512b211146008cf10ad211b44188d0b19fe0edc5f580e301c211f4390809b083d30062228bff879644325fdc40100c648725fcc5690b23204c3c242d785b20b5c16582af148228f451d8a2f1486151c34386650b221aaa5fbc6e1110520d641a85688943127425083fe97eb052456d4bf38b22447a5f8c51522121e840c44bef81e64b8c5154bed8d1a46d25f5c4a915752fa696f839c97cf10dc2384be588922f86202842c97bf03cc9718a1697bb4b8c6244a1181de28425edc0ff24892f661a98706940b16a45024bcb8b661b6c3764bc18726470c23f4bbf8e4a1eb25dec0b3189d1946328813a977316ec3764bb7844a3a941164bb58cca343a5d8cbb1176a403c10a8ed8976b08241058ee497633e9c763820f1f312eae104820d20a12b1629885928a8f12cc2a34ac388da191a55fc071221929fe72984da8a8f12b425d8a7e8a8b151c2a284a495032a0425a8dea8743059418ec3a10639220e44184da957746948874ab981de044a55acaed197a0d146954ab387261202558c6d52432135250ac6ab0e46136a509c00d040128460768afa941f07dc28547af8f5e223a505c3bb08da1002504c46b09bd281e8b881ee940b17543214765815a1d924ffc2cf0d2a239a441c8831031275633286aa91f312f42c183f891ef44b495448e5801a020a458c06f01a122be2f086f890df178430d486b812e0092423c34b070d1eee2d1916c8ca34a0c21744e18daa1a0c8df44c38daa38721e3c6e1067a135213ec2c123e1) (q (ReplayFast.packedGroup 6 0x20ec9cb8cd294a70d44389837a8af3443c40c80c30966292c9d3857905d6443c40d8801078a294c9d5c6d527561ab2529d10f103611840898009049e03b4887881d234209f4525834b12c6257c5b582cb0b0e0c1c184826504c607dc0fa850b032606440b681dc8af3292c887881901860f14259857914a64e9e3328d1708c21a0c9bf8c4894a7143452582eb221e20748d0881b01da294c356c81b100212cc36a86e90b761ab2529c46104fa044c00485c70d4619dc68b8b6b24a205bc1c8853494971c4c8e64a03878a16e63518c1b0b72292c52884610966137440d93a7272e294c5018a47275f1c4c1a7824f070d16e665e84b309ba16e49cb8cb48b7316e464dc665196916e640d88010966326c36a86e90b7616e264dccab0d46306c65f8cb508c2326a9abc35126ad4eb619e88828b7316e435653ab8b721ba2541c6db15054e8e2e2850aa2bb126c8ae4e1d9c3a190a9c6c1b301a146ae52f938d067628b23aec4b309ba206c40092530eba49949d44d7180e246aa64dc4b309ba206412a80c310364e849d1824f0cca044c0044a8386222ee241dca831ae220ec64d53a98966137440d88011032391c268866524a2490c36a85510732103c17886aca74f1994089538d94be4e3451653a5815a033a356c81d0fde206c40088191c8e1a0c36a85510d561a9c3798315058214e435652538cca16ec9294a5394a629443aec6650eb94e8e389834f0e12294457e85d50bf203b49528d4aa54303b495053a18e260d3c1c351ab8966116426d881d23421fa489a839323560f64352849322194df69be814919bd2aee0778abaa5470ffc95183fc8ebb1b5425984d109ba49449cb876b10360e6c8998801081e474437481270b760c543ae80e4a6fb337c0a6937c8fab209423087d4881f200489984ad0cca11fc20786b0a26b11641c9913509b54df6574937d1a314e7e29493859f4e1c329becd2326fa4e129ccce4724854df651f939901da12cc9be8d24a73312cc26e881901864e64984833b18994e761c191cca73333348e683830d3a0d4425984dd103a468440c825501864734183870d0612057c1318265273207d468885d50d3a03b49289265072233b44a7846104fa4a945b28d0702064b5c012816f273701f40215399a72a1a8c33b85cf17a216ec1c2907ca72f12cc26e847724a2199440d88011032135c09586db0f8e103e20786e8a70b348c9c284b309ba20743f78cb90d0e1aac9cac6651a214e4e076827ca72301540ce411390021f942dd8112a71f118426d538d82564e22180c1e906014e2e2669389815a04da9c3d32909a94e1651f82b919714e0e8f99381a346107a9bfc347015a220c2668136a6fb1a0c8eac76f189946ce07691d48e7b04ac18791968cf30c3c33c46af8662481c92145db815a118c197937306e2122424a80f301e21f243e687cf01861e6c3f78753026e1abc8d980cf01a204a42b08559013e027403b873d106e45c497582490486176c0f847398bc64de439c8618a6431a0c2f0833126414dee23185e326f21ce491f53798bc62f829bbd1d706dd4dd6005800d01754dce056832f239604e29b8c405015e04cc941842aa3cb0dc48f282828ddf16cc377536f861e0c345ea536d819e1d3c935c0c31c8e04dc266926a9af716dc2dd8d7aa11712ec15f86aea053106c8304bab9f5e2eac80a4f3b99c6199466d4f299eaa3ca41048f3aa0334064814908b05ea42aa80cd36d20460bb480c536d85fe0bbc842536b871e12929b4c5b70c314d9e84d90a308363bd2829ceef08fa3b02825c15f02b60aa27bfd04b20a611f47bf536586660c9c56d536388020fec969c52522c9423e817908f05ea42f2358c4770fc51aa635484870d61484e09592d2918712b490948bf917e230c01253618d3a1a5c13751d98432476213ec4bb04f949962589264a4df03cc9375197865e465a99fc2d9267d17362d185cca6030d1c9805219835e4862477c68d11dd30d628a8c349503151c54052e381e64b8a928c4a924a147fe25d91fea4c712ec931473387161cca3b6c38b0ed94d7e36a8e3ea03f017c80f4c05807a30120b3c09703f905460a881668caf195c28084fb0c061c329aec6e1064e49aa26cc6d506661e4a232c4d908ca207c9adc8510c394d6612893578e260e1a9aac69722f61c229a9c07101a145b6202916ca6a30e3c260934f8d221292214c6e108514d361878bcaa69712d425789b2a693126c15448f5927e19944ad48f391e616cc2dd88f491e726ac2da88f2a68f0d3c1835345910e20043744f09872616ec7845343895612dc4db52138cca484a890c4f50a0e140c27e91209bd7180422149cd839605e2489cdeb139a17a44894deb8bc6177c48d4c3b9bd630ea9a0c33f09aa125409a533f84a216140f1533d80de443299dc161183a085c61b5123897e0e341c7858722454ce61c793358d3a4cd28cec38f233930266048e6b1f5a068c7f548f9871a0e3c47c533789820e3c34a933581f61292999c1010555173610f85cca66326c44d2839313794cbe38792b6a65b3e9c3825213a426120a91fc463247d21b6236886ca56715cc959532b8b6a1862994c4cd1c0d245e48b89190a154c9e0588b2a9047057c0ae830a82a7054c411425f84be0982992c05501014c8e27c8200a6430dc42a986f88407057410185030049) (ReplayFast.packedGroup 6 0x47445cf4e5d972e472c62580ad1cba332a5cbd3c923962e5c15e93fc972f4a0c20783570d3a1c349e491cb27f6435c8e88b96a1af2e6c1978c9697370dc486b87cd091212145cd53fb881e0d5c34e870d279212b49fd93fda3a22d8a9fdc40f2396435c9b9c32f1895435e1b884c70f9a12542488b9b8fde4dcc40186a90ac24fe22edc40f0e1a0bac8e593c9020e176c1978b4c8bb74fec35190d71736176c5a650d78c5619dc86b53fb889a118c5c985f917354fe664e85f919254fde7788e6f018a3d329fac07f157d103e68f91cb2792041c68e93f51a1e25044a2840ea44f1a7c9134803815e101440153f5895a343a9f9c2b5196d49ae056834724d54fc638c862b25731a7495c47eb8a560e9225bc4b70fd54db607d82d102494a0e68786651a3947de8eb836aa3a303ec03f82d1226d472e23b8cdc97730c4c5dc518988b647da72ec12b064a472c09b480382724a0c9f347eb88fe200c89987eb10d24622263ce5d0d55103e33284d706661b5426393eb110e44cc20791d108fe049c094803901ca106c20a875926da4fbe0548720a7db0ad40799372a7d70ccc92144c78666131a9f4c7d306dd4f9e226842aa4bf1174202925ea7cb02bc62353e398a24f863328c48a72b4e5469153df892244629eec32f18a54a4e3f2880125251fc63ab87f0a7b70ae465653d9a5c6310239cc4630e714f5e04f8f16a7ab14ac29083f8a6e31f341b8442188c6027c2db84208917135c24547e38d3a1c12245c405015e11349b8813309161f8c3b853d3867631fa9e8c687056a1aaa358c4050d614f3e33286eaa78f0ccc9e3469b8d361c329e6c32f065631729e5d37318954f2623b812f029d4f1e1978ca2a78b36941a38c78a6f3112c0599378a7874f0c197832518d54f0e6ad833b18f14f060ce83c10a9e110a27cc4ef09f14efe27e85070d424daa9decd2b2777199468b4deb89fa0e3c2818dea88ef053423b53b9888618ac21e53b78d4a3cfa9dac0fb05554ece10f85cea763014405d516b808245aa9d5c0e1031d4ea607691bea74f06540cb805f0a994e662db809f1dd9064e0af826303254e5e9cb833f066e354a9cbcd79068a34ba438d11f10e24aa223bc4771a394d6e9ad887ca68b02b47a151f3897603b497b51d1895a47421dcc03b077141762d185c889f313e42e44d718b4608125dac6e721fd280e0288080898f1b548f94477a68a11dc1c1837f176a420a23bd34506ce04bc18b85b31ae211dc50184c69b7b088c2e74a03976a429c88285cf04964172263c387176a429c6de834b140511de9a28367025e0c5c6b8837d070a11dc2d98bb520f911de3518717025e173c23b830903ea2ed48228dbd0d3a28f462584c7015a040c9c3c0bb1e9511de5da8476a0bb131c51e4dbd9b7a28f223bc47720b94dfe0ee939103c94d163518676853b0a7c14e84a4a4271a743854a03863e280c1a892130db61ba443b80c326124aa4526521394b20ae46974a03a426133409586e9140635e2909d21310ee1ba436d86d51af1484e0618e472416490c54551f3a68a490a704c4f30a0217226dec2b9196d35c61b3812f0c160c5a648c4d7242523de25684b71b79212620284490bd23b3c37c48358892136a3b6c52d0b251da60fa83088e6314c4702439987320cfc1a38c6a87330e646bc44c785822d8a23bc4c719950c5e18b847715cd11e619a8ad088ef11e418b847726f915e606192e288ef28f468e82b904ea1a8c23b8713183619dc5da90a689a313445cf453b8ee6468413e44d191ee09f223cc31715ce0c5c51e831726fa347465b84791996212468f83510e261a8c33b8bb521c2131e19d8c4a88f3292c23bcd1f0daa1a0c07691bf18950e6619d8ca2862f0e6418b89d915da16bc572431787324df418b84b309ba20640618bde862f0c5c25982b9221e20748d091f324c600ac3f7911f23fe144434380f31032030c26884c70a760f2c404847708f211ec398453ba5c6321a263d10f103a0ae434380f310321e9c3b480c304aa12cc13b84c6862f09d435183c5183612cc15c910f103a1fbc88f91ff0d0e03cc40c87a70ed2030c954825504ee131c69585110966134438990971c120c5c40487bf0a7611849708834898f12cc15c91a123e6498c3f780f30d0e13448d384c71a2e4b8c18f85788a830d3c384404f88ee120c23f880901b20e6c027854101ca1d6c3b6457988c21c4c38485d50bf24a9464843998af22bb42bc937d07322b7c9328ae48af34df41cc8579096628d422c84db1032030c5178a53148a1a0c9bf8a168ebb0cec9844579a6fa15e41cc875d1a2a35c4678475d8966294c2dc86830eba46d41a38c488b73345c9328cf28af316e46b88cb4873315e44ec857907322b62356c33d158d0e661e28aed0d5a0e6436d8ae515de19943b5831127511ab61a887130d3a1c2c2fc80c10d4619dc5728ac715c619940588f7687332b945778665221e49441cc86ac94074e6443b483b8cca33222bcca030af2290c41d8a31272e28ea41dca4b148a1d7451d4579a21e20748d088190186280c2bc883b270e4a64668538781da09f46689309063e34ac38984ed16d120ee41d910f1032391c3419387068e314241dca4b1a5515e6887881901860f142bc883b0cca3324984833b189120ee887881b100220640618a5310764a649d5483b88c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6e035875b14e212cc26e88191c8e2a3c8d6888518792a3e25984dd103a1fbc65f91a71a2d29c63ad806b0966137440e87ef1036200440c8e4714e222149f092fa94e31a8c38b846b01da4b845b582cb0966137441287570d464eec33b8d171846429c08683b318a524ee9718c528eb701ac07684b31a561a0c3b78c508e6742f437390f8850b4b8c654406b829a01ac1428a3e876f35bc52b43498ad20e743ec8832850b01ac25983b709ba20640618349029a0a145ef8a2e850b12cc26e814d103e214495c85d5247e28da0b8ca4925c62882035c14d06ce500403583b7069212cc26e881d0fde447c0b88cb502e24ae42ea873319ed05c625984dd103a1fbc3f4846b235e447c8d080ed04fa206c4008819018649441c88171196216cc39986e9099a4ca40998241187905c623584b3069e137440e87ef050a207c428881904aa030c1848307104605341b3869d2572099413185d514ae4cac00481f50e662d7408181708e6712cc23dc4dd103e214491f4171926e339c67a802525ae05c49cd4285855e0e0c355867f0e0d01ae0a6836728020edc25984dd103e21441a4834f060e09740358665193633dc95c85d5247d01ae33280ed0966137440e91a10fde20643d380c309ae24ec34382b925c647fc93182852706054c2ac806500d61e243c7875b01ce11ec0938809026602bc3994a5788aa4a921dbc349029a12cc1db8a8f08d6136c40c8825103e030c3cd875710a2295c1a7830903ce05348e692b907060e142ea8a2b015a186c12280d10aae15840bf806303c627f252bcbef14a11f1605792a6876f295c1db87c51979295e0a683491ffe444440e91a1103e2144235834f061247341c1838514ae4ae42ea869d01da444440e91a104fa207c428846b0d4604bc33b8cff16d24da40818bd518a207d4056938694af03b413e92b90baa1a740978cff16d24da40818bd518a207d405680bb276e186a3e2d2e318a10e2e1608c06869305341c5834909662fec26d88190186305450b434987160d241db85d9982a31421dbc0c31032443c8888dda86930e2c095814d06ce04bc703833b06920c5c6454349871604ac07684b309ba20640618133103e2144703833b063e0d240518c45247e175494e870c87170534518814d07160edc668438b86ce04bc1c543b7876e10860568c3e876f11ac07684b309ba20943ab881b10021f9440c80c3026613341db86e90b6633121dbc3670cca198c9a980d100d6331426585b3076e10743df87db073d0ede26684cb0b6610845564349829a0d9c259812f069204ac1db83171b9e29c422a80af01da455a1dbc4b308d6136c40c80c3025605341db84b314724ab451b43b7982a04ac07693e502650d261b3812f06920e2e18b8d6886931bc4259846b09b620640618255071603b41a487c48717286c52a937914ad0d26259846b09b620748d087ef1036200440c825501860d9c66380af284203b409984cd06921ba42d98d6525124a9424891c4869303b40998127025204e432e8663198e4a24952838b076e0ed42ec8348a35f01c48d75421815a178c9534d6f892610ba3e2cd6f18de178c9524349924a20ac0c787c500d6498c1a451c5a38a1a9aa0fc33b1c0d30560958c14a83b01cc1ed52ad88aa136c40c80c304aa4ab2a0dc69d06a21c2a956c405015e4ab2334c69d06a219a293ed2a504aa20649174c15815a30527ffc367025e0c5c6ed4fcd889e49f477b4ea99d523f340d18ffe8abf157c2325419878212929aad3550e0d505e2959164a82b28cc1608b58a8270c341b754118fa2464476e540f87623b7440c825525552e460278b90857b0af415f89f2a81b12cc429540b81e60cac09c5409809e33e2a03ce4d0c3550160af815d060947d61d8844707b1066e02d819aa3b703cc1a091daa3db03cc1a091ed030247d28bdc69d06ae45ec3865403866e381aa00c12f062e33ea9ffc33b191144be076912f026545be02e916ea7fb18ec38f49d5895a275223bc66508ed4fee07680f314a14fce15e82b516e94fc661a87a124654f9e332917ea7bb12cc9e5c4dd104a1f4c15a832b06e14f2623380d28eb312cc26e88250fa60c94187836e89cf1d64072426184c2139c32653c386260dba9b9c51f0c994b1e02d80ba8eef1ddc09a52c1888e4b0294ac84b06dd1bae18786db26ee1baa93ed295103928562598a14a47747349f8871ea397122493e50d78866129272ec5bb013e4b1c5dc4b97988e11845cb44c98dda132420e4bc190a221f25cdc32f06e12e5e0578be088ef116c23b486986664f72433c2b5057e28ba403c449247520162fc92b88f3f0c941958caa8bb70e4c43344b78eae201a23bc3930abe12da207c40527cd013e94191cb2792041c2078d0f06560ad434384ad1782013a207ccb71a1e21a420784772786332c6258ceb025602b41c981370efe219a207c40f0d3a4f2407d886923960d5c38685d50bb60abc1558ceb1896343c0bf8393015a0cbc1248867100a1e7a2edc40f08ee2e6c207869d27920d5c5cb91cd05a2176a5cdc69d06ae1c348e686a30e3e19dc3169044972f103c38691cb26e62e6a434d1cb172e4fcc72e4867895a11fa027c0f30d0e135c25686ab10ce21a406187a7226604e41438283015e013a72ecb97239632dc07993ca972f4f248e58b971cba0af46258ccb0e7a) (ReplayFast.packedGroup 6 0x3812978d2f102d13b1600a800d010930de00a800d0101307660e8c370436084476254838c1e1702a40c51d006e05a2a3fc51502d151f60c4800303dd51ee15991ce95730acc55c5479816603cc09c54778bf246f438251b7897246daa3ac8191c8e1f0a8eec33327124772a39c1a31fdd51c6a3792a308e951be25e8474a8db005c00e80bea8d7106c8ec41fb89f207eaa34c461013e519e42c94659842033aa31d0790c2241caa30c1d528bf047c040545d812e0812a29c45509bd3b3600680be901b3b34a2940ff901a3b6c07f81449ca7516c729935ca8b712cc26d527b84aa391c93d46ab89760afc355545983020922639ce4704aa17a463986f2a8af168c1845455887610fc1e180ba8ba7174c00a81988d9b13043664ecda8aa3bb410a8ecca8ab085c10c8ee4a8a73ebc763821b1d9951461b38867222d513e3468286a89b4b0c42a544b866222ba9a9c46926a551262339352a88f0ca41b8514988c245249714c1b98360b8aa22c69d0e1949ee217842d092249ea8dcc8250fa60afc19683708f8b11543e29382886304e409b8493092a132c266843123721beaa21c455274250ac40c942c836f0a440db54418052143c20d943f87a60e72a1ec2210ed906de0db8194a87709ac136801709f60672a1cd1ff11dd50de19691c726bd473e19091cea86b1a4438792bea3c34784504543380aa06fc0cc543182560c9409b53df86664f7a825c0fb0d2a0b54825542f864a4f6a9efce4701864f7aa16c1390912136a3e2c25501861f12a15c77522921fdc242842ea853452498444838952120a8c0c4a908fd196634c865891ef12cc47b4ab389562aca8bec29b060645f48c08204a84f115c30d52f789764bda94ed29d0e154e261a39388a7df02949f753418256391c06186e1268150961578370a717153c1e8538981864e2c9c45423865e02b412443b7815e11549ed84df063e206438680c304aa17541db5421a22a500640c93eba23634529f4d11527054f960e0825aa7c301ac69343a99d5e00fc1d4852f0d9d4f7e09b8139099a123a9eec8ed09bd4f6e22a84df1a5a20629ecc0ad24dd4f2e195832f18c54ede88d881927431154696485f88aa02bc258882d076220648a4825510bd4e6e298867a88cb158c23253899c8e030c1a3848f0f6d4e1e34986d0a707206426f5379a5c64d668b084dea68b4acc0f25329a34604420c9c26503254bee36a86eca5c337fc91c8d54a54f0ac41b852a586ce053a8fcc70f0d2247e4364858505bd2ef65de8d08a5131c3c8e65259a34a22340599258a4d74abc21552658ec60452931c2b7107d475603791d4a4af11ac96e5255868e178499486f7111a464420f5239896a09da8ffd2c3111901b603680e30221475615b81149edb0d1c8d24d89803600841c780bb087934b612a80c3015e04e409b84932471329e076813899374b8c6534a7188d629c2645c32f015a091a639c44927bd128603f84a0972f4f6c5194a71a27e136a3acc2bf1489128625f84a1024917660628ea082e30cec696406b80d604bc0a78c7309661a8c097817114e21d6419780ad19162e5c26e85d919a1322e25984dd103249ac6954b97a39a0d5c95c871f0c5a17e40608f428eb305c462845b9a4ae30520b8cc73096613743ac88250fa616e40b88b97065e47ec6628b5723a2330c9328cc8972f1d6461f41718eb205c22dccc730d4604bc64585b9239a0d5c95c871f0baa18b42fc80c1172e0cbc9a24b978966137440c8255172e31122dcc4b309ba206472393eb104a1f4c629832f23f634045b591d10b71322e63984b309ba206441287571036200406193dd19160cbc05681371962133423080cf193632d4374841b24a1322e9ee8c3c98eb0d1c9214c738966137440c80c319163cec25984dd1032095406186a3025e47548ff91cd24764ae438f85d50bf2030463984610cee3db40568c7498e731cc6c480ad08aa0eda8ffc4b309ba2064620926b19c9475625984dd1032030c8e2d3d9195929c62598a70a35f4fa44125157863e0dba2ecc819018617627ffcc4924a231426e7c32f271135be10790169acb02bc6854c8b998230546204c238bf21c7a5f7d11f14652f7e23584da955b0c442da86db09ba1d343764a8f993632f2538d3cb1979289e42983708ecb0c4c1b9475b80c6049218bc107029d05c69ee8caa80d704bc1b3814d00d6182c18b8171029a28da210c14d142d05c6035814d02e20d9c097860b062e03b434184b30ede31120b8c421029a0d9c097806b0c160c5c2598a7709ba206406181711496295460a8a20884310840a68367025e01ac30583171a0110863ad806b0e2605343518421069e1e1c2a0830706121a5c2f9826f183600749d0824f04011086259875b14e2137440c80c308420c7c3b2442181da108409c476580d61d6c53884b309ba206406180ed103a468413e8765144d29c60958e0714af0cec19b8c3c944f2db4442d2e3168d1d9602593588eb701ac38980ed0966292c34e83510e1617542fc875b09ba03b440c80c304aa295c663475b825e1c4c1a8869d0e1617e406087650e260d4434e870b0bf2175425984dd1032030c12a8a57188d01ae0a684b300d61d6c4428a91144e49ac92a48858eb6221434180ed09664752442c75b00d634923adc06b029a1d6c259846b09b62064522926b142d)) (q (ReplayFast.packedGroup 6 0xe34009838f11ce160c16c94db07fd194638888a70d22004c27e801b119a04ac05780ed02661dcc8d086510baa506c385896f29ea0c7c25384bd122206748ea8083133e04ec46e933f137d194646688a701da04ac05781330eea21443fb8651059e531c4cf84bd13fe1b444df8557284d194645388cd01da04ac4b794f5066e12f4328899e983b31cc48449c7895244d24b3c9390a0613f430585df0bfe11c487d49638eee258c4a39317125e052445d48c7a6763072441c0b112310ce60a689670eee24e44c58455138e231c07b94ab0dc21a3419c89890952220a4e3c98b066e4f6a4b3c777138e4cdc4b349c7938e4cdc18f89390026008c010801b12de4f6c70349c792720bac77b896f0026008c010801b138d3bde16d8507004603ec34a94f6938f271c703c14b117d271e9ed87c5067e17544b9871109c9122e076848a8eef251c3bb88bb064a4f6c49c48a99dee22a426f47778eee271c405889a91f34d3445148a99142111422988f91151271e3bb8939138e1b6c0a388ad064e228ca3e8896938f1ddc4e988ab266e25c4894888d2322514c49c480b81ee4d423bbc777127254844058963064e1b6c4e380ed025649647038910938f1b6c19388cd096a469426e480b8eee548418789391016271c4de89b128f625cca8984bd2a4626949989155248e04347e6480baa424d2c48889390bd2202a9a5c3272696473aa90c9392a421b8419389c5135e51f448c51a59032391c8d288b2aa470c8c48d55218eee258aa8ec6e10bbe1bda3bbc95b2a3a03b41928776aa3b22eca8e89232a3f0d6c010801b0202545aa8ec95b28f6251aa8dc2bf0d062752a8cc691250a4664387891caa2f02fc0a2524b8966492aa8ac34317d9544e34a810126d5456e2cb85190b7e456c9025465a8ca136aa88cca3064635e2610cc2128914e8e2e393a28e3b1a5434e871c9d9b14c48b44b4b82824ec2398c1cf0e61287e0058ecc93e3287c4f880711695287e0378073143d543e26e84872481543625a8becaa170acca23550981de01c425c82b326e34dc408a5507857e2f4aa82c1a12081540e1c99068a6430afc990550185d248c415554ff80c64a8aa7ec32d254d513e3468848a63303cc98c944ea3070e4c8c154fb80fa4d4e25e8abe90171b5418783270ccf471c37b465f8cce197c40551a9897246a2909c35b242504ee07680ad26a604ea981c69509491a3e349868f260553e681f8fab03423fa2981c6492606191a931c0ef24c553de13882a6a6a745349a947998f3230528a7c02f229d53d600d8023020a4daaa3cc35105551d9e1a0947880eb01d43b354f3896a53c607791d4977f03bc9318bbf0f6d53be8ed8bbf25c553b623692c8a9d7118496e512f80de04ac89754e9896a01bc22a80b129cf03443a9881f09b54dbe9b78bc4805704340158076a9cb0bac13954e38c7e1c7aa70c8130ad1461e01c9186a9bf081c89e418b809214f40d5818aa9bb081c01e88f0980b081c60254db80a60474040531d81b24c723a1c7e10e8601da39fc0770e7e1d0c3ec8813073a16dc2b449cd807a2732a6cc03f25a9535e280867aa9ab0f1404154d3857e0dc2a68c4bd0d2a0b4c97954cf8a3e0e7c96f8150a99b2f6c252477782560c3c3bb54cba7121d3c1d954c9813e16ec21154c787621144217442b8d2210ac1d784a4a7c74f8c62754c5984216aaa61c2b5298350341b85411a8220dc28e7c30f29192ac615a91ce895b12b43328683156152fe34a82a8a8971a0ca25524b8cca492aa5ec6910e0d52ee3489284a973519426f475b855e1d6aa5bcdcf229a4e928fac39323e921261988848a79301c49e45371a3424dc23dcc48909b90c063dc8300a96713bc2a1867b0d91523e25e9216a8fb1124a47543f897a1002302c4370c09453e289943e9ee30d641844ea98a7e167c119947c904f20dc8b8914f09d2209a0b0c1611f2a06ac754416182c206c47544e3588a238d43178f63a9663d9a71acf711ec60f4c71a54b58d061be2a59ce3307a63d8234dc197260e1a6aa58c06b009d52be29085c8a95b0c3c93c54aba6a2265a087c10f09b952a61878d2695e32bb41878ada87af107430683d6951f2a3c65d4acba94e2bb247ac8f512a51e7e3cf8acb15e20c8c5644acb86420ca45655163a2c602827ccc2131f313cee79d8ce0a94f19945725395a72a3482632cc65159a0cdc62a54a58c7e0962a51c58f0b1a0f8634a83e0a943425c7e081a11ff1527e314932e976b2ed48805173839a45caa4ec769004919461d88451015e1942985c4c105ba4bca0e2c1410181048e0e2930a8237048c08d84a48f4300b497587a1221146c628c82192361446612a8e4722321244379549b896a46d2a4cc4ef0a92525e33d86ce89db1c54276549583824bd2a49c74d09b5507e095941ea9234e9c7fd43018db60c4418052818daa4a02a47c5e9080a3b3c8d2526189664982a46c85306dd522e0308198a8f712d4429947aa4f30c8c1b7484b8f92214c4258e47090e49e29bbd0c71f82083481252ffa6ee4d327e6c4b107623f3259ec5210d9513ae1c492fe89cb1a44385425f89ca13ac12f864c8ce3146c33847a387d20e92338c47d230e2cf4338466d88fa461c59e866c84c31e545fe87a304c11bd610b86f4a44f03ec25f9226a91316740f8548799a64d9466054858016) (q (ReplayFast.packedGroup 6 0xe3c0a386f308921c2c24e84a3250a466438f85d50c561894a0783f9088e26744b491a713451c2e1ac80210036545a379c9af12d6228c2d789a6817b02f44a345ff896a542c89f895488e749ec9c14131835e390205ec953127211cc05e870b0262175449c84550bfe1a443878707063e510c464865197c24abca2945ff8baa24e422a87c51192234446986d50bfd04c622a85030a0e13f427a813111a24cbc4e988cb122d04c63288131265e234a098d32f1362246c37993db068225cc4ff89a50962217c09892ac8de7265c19793da8ca31c2c22a86d50ca24f6c26f926f11960ccc40c82550de6497c484890313fe242a379c45511962432328c6d508aa23242ff85e9116517fe2028ecf22321bcc40c848709b502f62ff84710036008405e893908aa140c27a85c90ca21a443858f6910160edc467480b876e202a44fc31f253d202e46485b311a1194627a85030b9211c400d8021017a24e422a88a910161c6c9118f6f015e233a2ffc4710036008405e893908aa001428184fd0ca21e442ff889f015e232446788d3261a234244fc45512263daa328c4f50a0617244bc8981118a25f405785b31ed111ce0a4895308e626544a98651113e11cc49c85030a0e13f427a89d3135e22844b8944f122d2356289925c9017274c38d89671395194644f8473127211541c6838f0d2222fc405919908e2272c4d788ab0baa12d4328944d0c36268c2ab84bd07f1227e2398005130111ce0028939071a004c1c7801b113e11c446a897912fa11cc9868977130612f41fd83f91016162404048d58292235444f8939130e26349869519132d2356281889f08e224e422a84fd06ce54642ff871b122643ea454c9ab0e36259c4d8489f829224e4002889f117e115426f88191152261c4cb86d5183922a649c80050292227c22a88bf09be2064450881d2342391c1c6838f11aa051c45484b511b225cc07782b329d646dc08a88df134a018c2c288db897a0ffa46cc45509be206472386d518e64d7c48148d593624d7c4b5489f92f225d4a298819103a209472387e90fa625ec25488d512ca544c99b84bd113e25dc03891f491ab4d7c4c1880b120e542c44f48cb816617a41a3942b086122b62588bec8e1702bc3854473927211541e28473000a25f449c80210036241c05f891d24cd22a645588a9113a22b440c8e4726bd22fe348870f2509229e1a1950c914b03b40578455285649f2450c02100360d4e05f922a800b0d4c00248978cca26ca44ac68309661b849d64447871a228c45088ab114a111c332839321c90d4e4a3806b06a5220e4de866513a51dde4da866513951dae33289a28e1702c44594353917605244a38777000a24bc49c80130046008400d84b306a61154385814709b6206441287d311061dac45f82b506e1220e19293a08e17115425984db104a1f4c44182bf112a1c2c4b84895861e51ec8f08cb89107227455888aa8ed7004c011802100360c840a388be86a700141a9892f12721dac25f933908aa394c0a3942f11a51dae3b588ab000a12cc497893908aa136c40c80c31ca60afc8c7876b0eee272c00284b3125e24e422984db104a1f4c3ee88b3125e0014259893908a6136c41287d30fba547c48d42f185e60bc43e3476b800a24bc3bb806b061e1b6c5f9876b1036199440088cb136a051c47c82bf23c11dde0028353125e24e41c78777128e220c25f9335224612cc22a84db1ca6209446f87d323f6051c19288d29107053c49c892f000a1ddc4a384b308aa136c729881b1002547c4e993e713791f7619183708eef251c002892f1272248c3bb87d123221154a2d4777856a1c2e1908370800b0014890465192aa4abc96043d788a649b440e87e910361f9425883b1080a0e4c1eb940e889f0acc8db43539262251c49b8939125e001425888351032095496085d522da20943e98e47080a113c1d8835311064d743ee80b112362ac4491928b11750d4e0588914867312ec160912e800b1ddc002892e820b02c406840059272194422a833905d60e340098503004213f400d870b010604144508005112a01cc10280bf0332225c0588e331c4e38947148473046618f471a4005820a001419c801300361c2c04189390ca211544b182eb0a06008427e8205112e229c058819d06a50416175833912c619443858005020a004c00d80830e2224e422a85030a0e008c01084fd040a229c139819d267e11cc84748a785b21a44283802306a253da1a9c021003602fc28184fd267e11cc3018f391e6608cc7b541058d224dac009801b010624e422a838d0042236c05f8353059e1b0c08280b11c4638c471b847d127d0d4e27e801b03321154283802328f209cc08280b11c5a3894715827929d22362082c8d525ba240a002c3390026006c385808312c61c4449c865108aa1a4427e84f5093a0d4c08286d1000a229c2c786290c4e39a446dc07100de236a453c33912c61a443888353020a1274368850309fa229a002c93908aa140c27e8005114f161430140059142004c00d808309fa13d42c788950c52189c0398199000a53e2082c3390036008c167814902091c2e4b187110d220ce425e936b114e0d4e011801b28361c2c1a98104914f258c34884bd26d6229c48e48cd897a2332328c9630d220ce43bb893913161c445ec8650919b0b6497948a7897a) (ReplayFast.packedGroup 6 0xa0c57d8b0f16622c8454282af056251a40928aa7158201fc1268fa085072f845f48d4f281603cc3b987750f521d4c141875b01a12fa646584df104a1f4c068875b06e12f660a0837900ba053c222831f0146244c09282af150a2f645f0cd8f1b3631ec6d08b4b1a752f662228ab115092d2e2549148961312ac8e04ab186e21f243e880c32322502c26f8d4e950b2c3c59889a7a376137a4cbc14106f2053c4cb814106f20d8c123920302822baa4cbc14106f20d8c02e8247038a028c0a79203132e269c23a4997932e11142368a84932f366c63d8dab132e3682542ca851562372c6df8c85132e370a558cab11bf651a44648c39049a2e92558cab1193e137c9ef88189563532c9c480730e9e2064067882d013e2e741268c2a950b34046db8dd5191a246648c882c94ff083c0ba49a786f2474412d4997a23624669c488188eff356c5868c791b4630543bf8d8b123236622d3cda1161e31ec3cc8d5c853f36146c3806b1611017602e81c50b4e0174382805d048e0de40e281410bf21c0c12d814f132e0a7c16e921e932f12fc03f8840853f017414f835717fe0de40e285f90282053c12d87030872091c4b79375074e046c33b8b19150a072c4d38677132e2ac453f83cd22012c668f88e09157709bc1854ab188d24e52542c37904b60964123822b122607824d3c9a721cd0a7e0a08379029e4dd41d3805d038a10e41ae85f904b60b445428247053e439c33b89a6853f265c5588f13266a048414f4ab187aa0f347538a8582424cd24cbc9811b8237240358b189303118c2358db28b4f127c381843a80bb05041bc805d029d11de4cb8f0b21ce1064875429f9d66032c879405d82820de41b180fb00ba0714123920315620a7c23b9375226e2a1223bd375024219dc90b83a708ee169c4c0846121fa439c23e8f8a956305041bc836106c601744c54a858cee0e9c53f89a7934e11da53fd0e71e16032c75349a787220ff453f8417213e3ac487e89a721e529fe77a8f131e3638844d3c3d30d4a33ba4cbc99721f2105c78b4997882a106c788498b81f60504185809712264b1c9a4812480bb05041bc836306c20a2414a814f02360c2c02e915293070dc42a986f693032b9ca588d1a848f05041bc8247029d169e6878d1300d62b92123c1c50282091c314863d28aa025c21d849f06f218cc31d94ed0e0a0d841b1830b0b4e0a2476292b492e72c542338b1c8b4f16142b7857b0cee169c46fc35d0fc60d822d3c8df28aa007c04b85a728ee142c32c836292df005c00e80ba84ff18041e8827e8b1734541c98cf0848f0de412d81cd03ae076412c885d0282053c2c5824706c20d8c07d936d09360aa4181896f0455162e1bc825b03ae07640a0814f256a073412c81c50afe162403c80bb012e11d41158fa70875091e0a08379029e096c0e681d703b209641238581226e128c02c80bb012e08ac9fe932c848f0de412d81d703b205040a792b5038a0c7c051897308ea162c18581e7012e02ec02c81250876129c2ea824708ef2b8467c806b19f9091e4c0846109b620643cd824718a2310c6278c4d08ee31224c0cd1919d6343c68d84771a39162e4b9837904b20c0c4c085430b1526061bc84750282053c12d81d703b24ad421d81c492eb32246c58b1d1baa4fb46a1497386f2096c0eb81d90282053c95a81c51f420de412c8543250e162a03bc02d02c64c4c03b4845908a07c24b7c4c1097e13e42c54967878a4b524b2c02d02c5258e895835c82eb167c119817492a71a54348836282eb4b940ba81ee9273002c05d492b853650ea48ed0531dd109b6337826c923712cc53f9276923319942ed491787a63aaa40bc0a302890c7618e864c89ff143c29c84ff102e15a248ac62f17cd212e199884a8ce300e433840e78f3e3192018c03101cd22ae01d88aa9227025c5a549118076533a3ddc2210f75243e28d9186921b37ac0024731807a1cc2485d19d000924269e88bee920f12d455d490381624dea036c4af00d923e623193688e7302c439c48df9b12001215ec2bd282923760ce805f1819236627784fb0cf5234e0958c1506030cec18048d188c2519a465c74f0ea6030c40f942c9193531441648c582560c3c94a48b397f2058a455c51f17d20542454c4c10e3d228e28c910891434b6c841489d9fd23eac0d2906a8cdb146c3364897913a225c7d281a91f5922767c88fe3035e3faa44bc1a52a09217e74481a31f71212627894d690172fec542846314dd202628c92048ed700dc978470b965a2ccc3328b308c132c445858665161d111e198928086a7225c4e240bda1e643e430690fa800b251c002806b017900164a388bb0292001207bc68701de2022002c8bb000a24ac2238353017a24e4341860901ee2654424891881ef24e405e84b30c1220d440c8e4701ee1274010801b24860c7ca8b46098a0e02f435184f50ce6111c38c89af134e199448689390a0613f42f48609220d03de22380f706a7265c4d88939017a12cc41a881d0fde008400d888327a20d4c4b940f7888e02f4259893901ee261c4ca88350daa307440c40f7817a1a0c49c870b017a008400d83530d464efc07b84b309ba20743f7876b12e2546c44e476b9032391c9af91b911551c2e4d38849121d1bce3b5899c888f141c05e86a309ea19cc25984dd2a3e20743f78939071a)))) (q (q (ReplayFast.packedGroup 6 0x372639193d09b870ca40c082b1254e1f243e887a72322478c26e4dbf88860012347c68f0d9536de2359438871709f424a838a9b6b1a443864db1a8ea44426cdd06907a639ba6c7d13f2221362612990549b0f04ac8cb4d6fa7122064a8784dd111a122439287b69abf38fc159920690f30aec037836f10f21f3424a84872411357619f951c992b32546f485e3195132562f08c94914f33945198cdd1882338c4538cac9a83116476e42bd9d2a3f040d890c0838f18c40e3410f896a043a0e2c2bd148207146704bab9d82385c0868ee2958b41546b78ef0838f3ec456281c7208e06847f74ac59cde06b48234921871e10ec00246b1a0763b8c10d9042873310ec938843c83fb07f41cc8ad1067a2cd2269c4d30d6107fe293852d124107f61cc8b0683a700f40e98ac50d9505f60ff81fd09e205f2106cbab041a08647cc420d9d8e083476c4d3b88d64d62551c071154523b623588ed2221344e235861c8297014406080bf029630da54ec5e11539321605b844298e713ec8ba4b4d969a2a941a38ba098cb1e441724a9da3ce48fa542ca9d150a2d1261dd041035a3eb261cd34d08be4b12617c81d0fde206c89984b123020f4c3534b6f90322162580d10f01da493a579c36f0f921f4472391912a1d1e7e19491e482e30cc48e3924281cf1e7c0738171066a0d04580417182e22bca4facb6f13ea0aec1588a4e985719fc248923c983b12f4348870f243530361ac83069807014421b8b728b8318342e04b858a2e00d41ce4b73812e02fa5b7cb6f13ee27d44fd4b6f96e62dbc15c8b8496e70acc4fa8b7297ff1c34316870697f314540d8910897bb167c11981ee950302440d1820b02e90a4e14984a480b3016489d458d8a4e07342c645479502151c25484af150d04d63dc813494af2f7452b8ad8856f285c5a182b718790bfe856908705fe40925f7c45f29262f2a5f4c19105552f8e1c7800517b217e42214be18256500a5bfc74d0dd12c6625984a91be52b060078084957b349c15f8a4295770c8c1948caa95630cbc1918ada91bb153446e44c580b61312553c32321592a662d9935b26992a165a98345153129fe1758ea4932f047c04347a38a4a1e8a310c6211f4d098628e864c837306e497e425f84be09840f8498b834e05d24bac03d039e517a0bdc1d102f525ce01f941692df14540d2853d0ad123de1e2808691d30a4497c48df8d8a4ff23bfc1a325e11d6e31187558b42180a37fc60b04b5176e31f843a894318a41d4c1d904b50b8613c891e853f0a7c1708ed904223b92170c21b0426403a14fceed202a083c828429d8bc248fa12ec9532271091e31f8474838b0aec5b3413789de13c4300405d80ba091c0a0937506f2071418f80a3029e097414f825904b61c7438d871f115247449b681cb05a20a741ab86cf0752018c489822b0cb616a417084a1026e169e644875b1b1504de09b8b17160e2cb4586839308ba0c3c85741378b4e04dc266812b0dd235cc6af887f08b61d5406845a78ee21dd440087530dd2034436d84631ae512866bb8ded1666368c6eb8dc5095650c41c9927285c3128425b881905c2030c6b58b23182a323a25bd11b105a36c2170c8191036209406188010eae1ba406884cd026e25ca14fc25d02820de40a7805d048e0714051863f0c6e18b421d94552592126424f8097053e1c3c16a86cf06c2262c95a8ecd00c608ac46382e111d24f72170cc2f1752300c55e8c1108ba532a14fc499063e1c641ab829f0bb62a9c2ed814f0efe2a1422e82e10b4e12dc06845db9aea327c5988df90e7a36822d3d4b10e16265a170c06300e64db45ce94b115490a7e0a7829f0962137440d882522661d5c24c846701a2018c03992b526da0abca088f3b0b4e2e042ed8b7e853f0a7c0a7425d82820de40a7805d048e25bc9ba81c5063e028c1b1835d0dfe1c0414e843b28aa4b2424c80970616097446f932f11ee0b8414fc29f12ea36dc0358b1492eb128442c8063104a4ad43e9942485c312c426e88250eae119c0688063256a0abca0882e104a62f1c0e48c3a85c3093417048f7829e25d447b845d1576018c95a82af15622be4598870b0d0e29fa558d4b11562368255dce7501a23b143a7824d0396030c61d8bc717c6502c55e48f79b0a35046e18b1727da320a46fc25b0e3e0b743fa86ce8c13119c2358db48943216423088ec853b10d431f9145023611d438f84a10c960a0e297916480bb05044b7837900ba472414e836306ba1c1434b82830176025c55d428382820de414e836300ba47241ae87050cfe128c24d8283038a1114123831f00a2053c09282af11be11b447b86a314fe2b0403584db23761822560c6a312ea52c43854a7f91ee1a8c50a84c712ea52c458648df855e1a8c4b78b190cee2b048a38a151a310a760a0828311be2b0414e48df82820de40a7805d038a10d414a811a853b0de40a0828300ba47240a788df0d46262c14d867702820de402e91c911be053c0e28435048e262c14e8303024229fc805910103563ada5ecc01b004202ea560d28300d62b2a53fcf1b2196441c81b900b1d6e024453f4aa7962e52c46d94a858eb632224cbd4b10bb62cb23adcb1d1bae1cf46b3428380ba05048e489970e0a265c0e2805d086a05048e4844506f20c7c051849b094619fc4a989630d3a053c5ec830b04ba) (ReplayFast.packedGroup 6 0x186490b85b3094e0f9c6fc8d51151237b41b682b508fa42d2551cd391b42299415c9174881b11c485e840d1ba611346f0440d88e242f423191b883fb35e46a983351945039e20681fd01cd237e04f8efc911301bc55145a7810e222474a42e791be0b9c84b40e78b4e2df40a780e72406527c82a45a78b4e2df25c8cb91173929ae6ec804f1bf5169e2d38a6a9ae7350c0278d4e950f362c0278da094d7039c59385f90fc51fae174909685230a447fc46479bde0e4c6e341fd83fa103454386470fd51fee11c90248c8f05343058a6b0ff603042378f57217a35cc2c282512276191a6b9c08701923a523fdc5f90ff613925c6c071171929ae3488ead06fe4152039c07314d51fae2068a87230e05344f38b1d0d22465c2c288cd04a2387458b87eb20962cb2543c40d029a47045438d73238e46748d28d4ea38f182ca0d85f9018244ec7ab519d809e46728e0c14d13ce2cc48e09187a83617e4593cad1164e03048c351c195f20ae484b804b232f2a940378e95154a2be456892f92419461e0588f56a25f0c7c897517585c6425a897c36f0f9e21442d490550c3201747ab8d87818e3bf26b9cd67009e35d2543ca8714dd32461058efc8ff70c7c6f540e781ce44ba2d3c5a72962362c6b38d871911169e6d08d751b0e327a206c40d029a1fea206cae716fa1fec2d3804f081a367c6b98df70e7a3272206c40d1922431c8ba8df91aea0c9497f51758982389a648c5b31aee04ac8cb8ca0881b368c6ad840d1b411fee3fd814f16662c1c5978b1d230e304443e90c710a22b4482a8deb247e4ecc11b90248ff7053c3fd91748d0b173c34290c6881b382c2d98bcb218e21dc2068c908ff71fec6fb8dd7009e118c6fc90bd0d2211d4a379311119a32846a88b9f274e48323fdc7fb1ae6327419d8deaa35f11d485e47fba35e359c02785b308c635d486390bd0d2251bc3fd51af9c1646bc02785b31796431c43b80c31922103460a8c9e881b1a449968f9f0a5651bc85a840d217946be53791af1baa47048ced19d1a8547061a893ff215946e62388dcd08ae42f28d7d3111a86469619b8dea9b6711d46d984692179467619b82b9107d461e5998bcb163945d60fe8b7c9b4f425c7e094a1035a4bbc74a4d5d97ce4322608cb2f0b662c72342cc111bee1a146eb4c2994de279c543c04f150d30466d38c290b6630425bec36116f9134e37084d3110e35728b6c20704b1369e2da85bb1ba536461a1840a9b1b36342da85b71b2136366d385bb1b1907f60fe8dea907f45b41bb883ea2db425c1be909096fb07f4856488980e201bc5be483f870642b23d4c8890f5220fa8afc33d068634ba34cc69904ca48528abc24f0e2a0e1a5f4d139064634ba34fc69f17d12dc64348b7115dd31c69e38c71166945560b7857a986b2ff461a513b815a02bc9fc4f419cc603147a0513986420ca46355137809201da3d5c79d0f5544d620d90c6a25f0d7485644c7a03e078215ac687056a131a895ccbd1486060c62841698a3e05a2892ca0f0611231619288c49193119c46444ff8c1a13fa1a2c345263119b601c866c8f43068c3d049f595962baa0e2c3670389170628785c091bf0d9c4fa43818702237a5fcc02d17f12e1620d8b84836f016c0db51238bea17cc2fc80050a1512ee27d949883b7076c9a240f7897603da776ceed2a21058603181609def3bdc65483231b01412631b9048a2431a7ca0c4435886a1292763ca93056635526dfc38f1b7d37d66fa8ec71bf5446623093e896e30cc45634aff95fe0cb41948ad6872f2dc41cb4d5f865a357a884d46d22492bce1988af2a1cb01bc15d8114a19717e49974651889219422a9c8ef0aa6511a77bc3311ded114e2298cf4a10f10f40024b7185660aec5b846158b661852829c2b11745412e1c990b49d8f1b847635041897e4fd2318c65b138d15b616a904b0d2a13046f986590d9e15dc2b6863b0c62142c0fb82289f234e246304d339f220aaa638c33106662b42564c3311591318e6388d330646318a715ce2b196d40ee198832d18b931c61948c708dd7196c375501586620dba5d0cd53174206046514feb8576477a7f1c583097a21b27e6c2d325b13eb69238cf29ddb0cc47764fa78bc242027d0c1e704852b261b3832d26022b22154cf9105513e663e591569f2312942a6948a8cfb19f430e4f3d9c8e49fa77bc32718dd3bb61938c6a98e30c8463841db82b605640ed4aff95fe0cc45644ed98bc20cc4767c6d50ccd3b1e2f083310ccd260e2f48331130501a603487b1058d3b162fc91309d4b0ca4953457b89de15ec9bf4e758d3a0d5c5ff4e4183ae070471bc69d06b64cca71ac3590e1138c69428359094605121cbce311499063e1cb818e907b20f426e4e31856227e2170c2e11e7938ae1588b629573153455b47a7814609223d2c65b1be51e7e058915e8c2b117c30c436d85660db455c42878b6618520c1c4bb057e0ca407786872a120dc43cf84c70f921f343d387ef23420a1c8458ab929e2060c28887a526391146038845101a11e96a7087a49c530ad4a234e278d221fee7cf932c876302bc1d884510ff537ae6f5905506f242b26f5c37d1bd5389623593789c4710dc0a24e078e3e47f26f9c2d50d2a1b324ded1af141126ee4de89bb004937ae1c290489bd34b8c8b08bde9b9712cc34183472369)) (q (ReplayFast.packedGroup 6 0xa420d83d3288226643eb87df09d6204442188390bd616f42b485650d0606cc32e8a1483fb024404681fd20490e5e0658e9486db3a5477e847501ed0dae20c8417218e536485a427b8832106c85e83eb216908ee8648a811ff105c611e92e482a709ec91940f7819642f2073cac927962bfa044cd3918f206045c1407386da05c407380f7029233740a3815300e60d540a4922b020208ec34a84bd0112485c5b98308847707143f541538292051c1aa8cdd215a47340a98fcd29a24b3c85a8b9d066208ea0a9d0ad239a09d482a81530bda425a0a9c19f0c16075c0de81d5039243047fc8e951f8214f4975878f102620544b783c507aa42f431c862f08de431c8648425047a165c2f740f782e2052466e836d02e2039c0a988bf01ee051c82a8073072e12f49d38ff9174240ec856836b0f92391c02e8f57081a31746a8823f1d9d1036a1b8ca103024d7c5cf40f7828e191c305840d01ee4152206c24d20a9054e213817081ef0abc0cf8e0b1c1a07540e481d7037a3a547e090c11ff2012401685150a7a51fc3bd8785106e204c91981530ace15a419483d307aa0f2c1b587c90f9603dc3f28a6f15125324506436d82e2039c0a4840d245647341b68d9f18f2369444385e11aba42f21b6c14906da0d5485691cd020209d4342820720aa169c84b869b0d2a5344155847527ca06fc85e90c11d2a0f544c08dc08d37051c2f6c5ed0662289415f8c9e8bdb1d646fd45a783aa07240eb81bd1d2a3f048608ff90a2a14f43d0440d81ce05c40a38685040e05241b685a70d46103482a85ed0c8f0b9c84b45ed833e07540e481d7037a3a547e090c11ff22fe428a853d0f0a204c2b583c507aa46ba2d3c149081a109e0a382e722e910360a48d9f1b1634e463c8887217a10346d285e111de222c428923f1b45103671a8be71c610db612d905485cf28f41598cb683fb47c47ab417181ce05c40fe42b5961233aa11dc6471bb105c60b89054846b32240278c9e82e30ad411d805d1eae05c40568171056a053c11d805d046a03ec644804f193e254c16a84c1240637cc95f82a90aee099433d4171856a08ec02e82351cea0c7c0a78ad1161a2cd41b787cb10022ccc0b885510f4a2cc211acf5704760d8c11a80ad0c163224027913b265e327a11ac23b06c60c7c0a78b1d164e2c3411a8ec506de50d458b87cb165a1c2c8998b08856b09440a6837f1bd601cc84b8c4b056a39d44ff8b4d05ce0cf61a38a6a85cf279c1608b30856b0ad41a383411aa61e446b942b5a32e279a148c437228108d65528ad106c62be40c08ff9260e4e9c24d870483fb039c82a81fd0476017411a8f56847742b411d8291239a31c49e24291a79a4c0454394bd1b4908ee5688b0d18e20ca48e68af8846b07f412d8235015a053c64e8c89009e118c64f90bd12a64c2c23a423583fa1a145978ad1161a1fec8638c11166507f682a814d081a1a14125837f1bd601cc84b83bb046a4dd45018e9503fa2d340d381b31ff22174860423586f20dfc84b8deb0d0a092c7ab823b169a312c11a8241204a432410e8da68477473434d8ff9047609ec62e41fd8f0e150424d91c926c501ce03980871d2a01bc5c640e7a0aa039c17381fd056a3bb414842b5989605246d28d5b067a0a460a090ac83fb039c15a82e7189607f40a48101028e05141b68f570522169c6c390bd0c5e432411f8ff9037e109a2d3c087084f3a540628efc85233d5c058831f06de1f2472392691bce35b49ae86e1078e378c333867f1d5a08fc148436d9eae362c53280b11b2a49a42d3824d11be2f1a173c0e723fa0ad40738147029236141738141215a44e45f48c5c85cf051c0a490551b0a0b9c7ab836d17d202c42138a791a9254246dd44279eae17e4864823f1ff2110c1e193c086db31ac6418c5d15462892173cf571b0a3b141e286f10c16109c5f480b1215a29e46b68d49027e0acc84b82e7049a06f41b68ff903d208fc8128c0b21910b9e6a482e717261a4425e818111ba3fe2213c60b1c1638346358c8918ba324c5128321089a0dbc85e87c90c7218bc31e90c7219243042cb850f084e14e407b85ed106215926c2ca6518f2356c69c8335215a05047ab80b11b2a17e476290c91b0a169c11f807120aa3fe40df8e9480e7021c4fc80731d292e766448c830726325a5bec5f90e091fee897821f0ff52a8e1909508901742d489a8efc856b10340738d19101642f44c083bb0292221c15a8eed215a050421e4981930236ca0fec14903f9260622d8980910f118c6c5480b88ea0ad40a481fd0202202c34a946f242d202e4058eed06de1f2472388871546512c68f4aa39bea35d2443cca318d64d7464f480b9b16356c63c8da50f86221c4008bcb1b4507f61af90ad1dda07f48af8c78856b0ad468c436d833e075c0ea81c9037a430474a8fc11ff21454902859112dd0ad60a482b50d220db485e880b02020d6c90981450872129423184bd1b65202e4058d8b191236cc5f484bd215a04fc90b480b88c642f21b6c2b50d2211d4a379217027e04f41b642b5828e052415a90bd10160d6c85684631b16359c1918c889017202c2318d8b1baa0afc8ba42b595460ad467c4aa382024a2c1ad8e22856b11d40a38149056a0db45f3870886db05142518706856b0eec0a0813f1546110c18f836f0f9e214422285d50e06) (q (ReplayFast.packedGroup 6 0x4cfa46fc06f11d9237603188ec91b350143b48bda912b11b41fe447388aa17a4239488b8ca233f240ac46110291d86a2285a50b42089a212c573084912ae255918886f751443b040db8a1e036a1a8c35106f512ee34984ba90730ccc41c4887a49a44a2432cb1300d636aa421c327232520e6425836e8e4b3e0c832847d20f904d68c88725026920c60ae886b0289209e3878c0b256d205604f94648e9b21643a6885908c2206c3f28e5c9023028c3fdc35b23a50c0609583010eb91fc62dd8f148fd703448a68ca68f433bc43d0907e8fc3027c2db80cf0fe2108a3edd36506dd1e967538e2108363ad23d0c41b20d11e1e0d28e548e6f115c39b44d38256134a3b6c0c51e191d865cb91168e9703b48d9806f2682121c932472785aa483a385d1d706e51ace1918ad689931f9440084c8852b16cc97d4293852a0a4a34dcbb923ae4f0a342d0571dce032c7324649a0ce106c7774647a6ba3342064c0c91ed6032c75e40c98192031478746098c123b7c0648eb88c1303140658f388acf159c30446418b421aca14bc2cd010107f614b81fc8c4f126424f8f9e84d703741354609a16e3a3c1e990ae8c0b00f470245ef871e421a2f6c01511c917ae7318ee5019641322e9c5291679149e10c8efc837706ec29385498a924c7a2dec197032a13bca4245498a924bd403085bc86db153c2e94055807a01541b6922701090626313818885330a6494345cf86f230ca2e6c3c508e9170602e90aa8313150c148405380a62192000c001031105de0bb88f109e2284a2dec05f2945169e7fa9021046642ea2b3c56721620f547464567879a0f3c7484565832a065c00a93228a9b359456a454b8b4a4a6a275c53d0acd125e7a08ee488df0364393412182420464252442789f6152ca59442591b21b2a206cbdb02890f2e4fd88a517290e763ed890e83bb07742a7937e872f0b4c946436d807a4c9215ec69505bd016604b8058854b45c4754423b922642aa105c20b0475052e31784370296096a14cc62f23920a44302854b2509099e01d826684f7075c1bf825a84cf2ff49b9423b8066462a109c05b16e507f614c84a481ef118430440db8c1a4ba202bc0db216a03dc4b9805681ef415406d90b501ee015c111913c81ef015c82a8fc11dfa3a540fe80cb01ee42f20fecfc11d2a082c81291f1018a3d5a02bc0db216a015c1e28efd218e07f41f783eb007e3abc13d821320aa072c3c54213a182431c85e86131dfa3f0410c82131ff208ec1168649182508ee0638f57037e2adc9828a0301f61532109c1a512de16448d841fda18e036c85a8efd00ae45ac0fe4041808245920fed0551f82086474a83c5072e42f41f490c1057a03147ab8915219218348e140dba0aa07f406d8213218e14b411189cc842707f406d8057078a3bf413d8213217a0fdc8608c05170a1f7c421851704ae170404690c9122a3d5a109c23b040e084c4e6902509e2099c0638f5684772e143ef88430a2e095ca418091011a43248128f57043a49c20fed0551dfa015c06d823b218e3f040fe820b204a47c47ab80c7217a18e49d941fd9dfa015c06d823b218e07f47e0851f078a095c20b90bd0c720fdc1fa90c1276640941b690c9073a0144152819f035e069484b8ff9156e065414b854c854b167c0a8877b106e45c475481ef1ff208dc0df8ab7260a42b4152854c873b432428f8efd006a3d5c1618c270f290db648a92ef1eae3fe40d2836b904e1dec0a84257806a458c1ce423b9f82147c01a83c504f62e1410c88ab0fbe1f84421874b0142022c048808d204a3d5c12b90bd20aa08ec9d8425787ee300c86085c1219108ee0cf8fc1043209eca4190c925de369c0a381491ff20ba412d81a50b06430206dd05500ae036c11d82570c7236f212bc22306d508ee06d8e951dfa00d402b83c5218e145c20d8b850fbe1f8441c874b0476081c10990250be23fe41b58257218206ac29e80c50ad23d5c30692712191095e31e81cd04ad0dae1c8917307f908ee06280a11eae032c04890bd204a245402e85f1043a43248568ff9047a2eca06dce951dfa015c1e28fc101b6431c06590bd0c7203dc096c2070b9d03de0fe80f721822fe43bd9171018a3d5c48a91f12192409402e859f215a08dc0f740f78c7214842e69025018a11c47ab843710ba08ea06dcfc11d2a106c10c88ab057a068c7fc80c510ba3d5a02bc05720a901ce103876c80af036c09694d9216a036c77e80f7025a18e485e836b0c6643040fe862300e600d41e68513018e11541ce8f571b5e1f848f880570e9640947e0820b014104b607b860b01b63bf4863812d217a18f4317846f218243242cb80571f820db485a803f074d015e0e5803d010a015c028844286db3bf4a3581af033e265c84b412d86d61114039812d0c82031c23384551eae36bc02e85f9190242b46dc834706622c540a48d82825b01cc0ec808706d6031c2338f571716014442e811f010a00f4a5040f781b63bf40398475217a0dac30440db9dfa3a541b680db218e18e407b40db8c163a5406590bd0c7a18bc86480db084a11ba06dc597218214e42878e9500e6382c706840d216a1d847e082bd043220248ec915b23861dec3c1878508263b7425883cb1022204c40c881d0bd617bc2b38e470d061b5444a8c75092e1f1c06d808f025910362cb85390a1e) (ReplayFast.packedGroup 6 0xb6c16780f3055e0ce45938d791a5e2efc635448b8b062b0a226c0ed089a34b44018763090a045219cc33914790dde1bb87152979102e56c94eb15c10e0e593833d86721b6c095879314890ce652f8a47223229520ffc2af03fe053419c8b37152637e407687ac86730e0c0ff84790c1603cc19c8aec820b05344f6806f16660e0c23c89fb164653ac8878afd104a506c3ab8ad50bf204145954339829a067c0358d77151214ec19c84d11bfa44eca0d8d5083ff053439d82af03fe0cf4575840b1bf61d2c614440ba62e2c9c1ba433d829a0cf457382af15c222142058b4c867b01ac4fc41ff8706053439d8479055e1ea40ff89eb16422cc488789fd169a2064a0d849304aa17542fc92ab165107fe23c873b0f520ddc1c1814d0db6067c12782af02561b7c4e18dd5138230a49aa848b09de378c2fc929d105e506c0ff819b010e0cf236fc6df283617542fc87c5177a37445808a7a8f530ddc1c1814d0c161ea40cf82e5283617e457389d915c653a456347a980d652c46148339014602bc89d929d1b991b7e0cf87a913fa28a452786df090e45224feca1116991ea66a28a730f5232324fccc290a7629aa205c4b509ba20743f7840a910b276498b8a448e771cec0798ccb01e622124eec06b15b5221625a84dd103a4684667939315b51cee079873b059a28c239dc0f30e7632aa41fcd75107e2c1a39dc2af199e2b6c34394ef187d11e60a4873b08f203cc16c8b63059e0b6c16c89f3110a2d545f08a9a910b12d426e881901862db44428a9e8e77052439d48e5a9d635aa39dc47906fe0ddc1c182d9059e03cc15789dd11ca32e465b8ad901da1cea472c8e513f22ba45f08d1893f327e460c8ae693f303bc39d48e591ca2c1c82f834118d5277616d82cf145e0b6c51f89dd183227624eec9dd14b2389450d4479829211e239dc4b500de1cec888447988f2307c1658b6708f2307c16682af1482346c5938aea907f013c6b3476fa6fa33ea354c06b13b111e660f82cb059a0abc23c8a430d524a0c5998df723e62e7a354caed01da1aa490e806f16d11aa65cc8df104fa468c8884479983e0b2c15786a908f24a0c57380ed16c64bdc68c447980d62b2c54d8ae908f2125497b46a985960b3415786a9059a28f2354ca3f13e628ec2b086650d52446a268c0ef09a235da23ccacb0ede2ba219bc33715f20cec62e4337866e11e23d5cc2521191dbe2358a148e0f0cdc41f453ba53203b429d438ba222468c1c544ad9fce20a498393052022416c11c8f42867b39bca398fb0850b46f438340f382920a1402582af067a0d3c1a580f305b61eac4fe40f3867a0d2c1a7831f050a012c15780f316622cd459984ad165903ce68e82350af229ac0798a4a867b0a1402582af0612079c19e8791059e0b6c3b787ab96c62b9c65b8d1f177e312a3b7ca4d13f228944f38a8b0d1a06041a091db015a1eac121433d850a2b9c3b78383239a0a1411a837f067a417a3b7c04b17061dba525cd4f095a35324fec9f9144a2a244f38a8b01e629323d7c197032a13ec8c2476f850a012c0a6837f13f228944f38b8d14991c8e5998dd7009e37e22bccb9115490dd64f7806b15290a160a48284868b3c5c3738f1a850b0d14576834506ea0a14167804b055e15e407684b50e462e8c5a88ba70d061dba391c0ed0e461eb65a68ddc8e4703b49c0827c8af3012c1578a4b16d203b45a68c8f165e376a1a2c375050a0d140258a9b059e2bac15784b509ba20743f791a104fa102ea5391ca868b0dd414282cf00960abc1a280ed083e20640618e47164e102c5d287b7169d102e5b58c7516850dd614282cd14860a1416689d9050a0b3c1668345142e0dd442c8819271229121baca771b9629ca1a2d39d050b012c157840b068a0a1457e8b7501da2d346a34285868a102c0258579050a2b545548b3b24c61eb41ba94f2850b12d41424579868a041c0258c64868b102c1a2814d14a10d1620585790f5e012c157872305b628ac4fe8345152d1ebe0a689ec8af3012c3c887228817307c3c88b8b0816012c1578ad9096a137440c8ad700de2d149c48b7688172e2c60f879100960abc25a840b150a13745f6881916a615e4555440b964e1ebc2058b249717307c16d8b8b145d2dbe9c48b6e971b06041a080ad1fce4c147a14b8b983e0b6c02589d913e60b6c3c882af148a03cc50b4b83820e0b925a6c46126792c96a758ace8f5f53ac5924723829a0b92354c7230d510d160c083448f5312d4971912d29e1102e93183430f5e102a079c0f30f5246b259ec9e91b6e276a597c0ad11bd2c9e0378ad695a754545694b1b9aae4e2462f4b17952a293c88c8a72962b4b84549490d97b2243257fd40529392b5e25a80ed0e76107a568c4b501da4ca420f4ac986760cdc63040cd815a033253cd15914f20492560d38918dd2a8e2ea8be4950f11b456f4a8195b62b644438aee94f3005c5604a13a80e1372506cc4d27123492142c4dd1032030c5068277050928367c88d588d1f11b434749fb88ce115458d882f165527369718c3e9333093c9ab46df945227ec8f68a4e8d1f1c5447385830d1d1b7636e86df25a126062f0927e88e702c42394953a1b20bbc81749138c1a41ba478d3bd1a5123be7108ef503663c4a472cccd16ae495c65541d3a5b21614128937f0a62164c0e9800b033a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb143258109188504ce03788df15a202a405280e301c21caa032cc5301e60d2c8ab8d25083e206406180ed015a04cc0948127099a132c17588250eae206c40087e5040e0d9c23c80651a2e34044b0895d0af10b661658241020a0b6419c9317187e2dbc0a68a5486730ce44ff814d145a297c3cc8a6c8673053419c4375815a11ac4658478867346ac69d8a9085b3041416580f30696455c16c814d17f6137c40c9389142d0b66120814d14890b2e1208235049734a46278b6f19f909060829311048208d420f881f10a2206406181050672092c667875d189d092e95c85d51a4248fc67e4241846a041419c814d151a11ac26f8819103e030c428824114b630545144241a57229cc2ea8614846b08d468e8235029201ac5764235848205241ed8ae702921a8c16c86830daa053461493a9046909061ed806b04821a8c0a48aef09161ab456d424180d60f6c0a4820706ce092c12782cb15c2118417584b309ba20943ab88191c8e1a8c1ba86630cba2bbc24588b511722b1c93b84730bce17941208ae3105651243df8adf062a11b48264375896613744128757103a1fbc40d88011032391c3518aef09162b1c36a868324ee11cc37486a70baa090457185a90aae1914a248a868597052427d424b820a05240a683db00d612cc26e881f10a21a8c1b387170596102c125837507162a6a1bac37513c604ec4eb43db82920f6c573940907b70d9c0828149067201ac1ed84b309ba206c4008acb15b61b6c3748ae10b661dba1edc4b309ba207c428806b020a0ce40a483672572175457086150edd0ec60a68a3c867303cc4cc433789ba206419b931715810cde65485b91b0104160a481048277178430a41058672041409d8d5115fa351c36f8d58820b0ce465b8339020a1a8c07983b10daa1a3c25a84dd1032207472387e90d1a32e438a9157063e46d437b867f09221a2c3448ead066e315c233807118b20f641c98c5a866f12d426e881d0fd2206408393890bca0cdc46088bd15ea119c03883db11aa0f62346cc3d096a137440f88510bc21a3491f8af68d1f05344ed8a1916de2922346c46b0daa47fc8bc43b1867204ec65f4339867234740a483b0853b33e414e8d1887630ec419c813b1a3e312c36a868d27522b9a1d8c14907621b5419c814d144a4f644f343b18276347c19cc14906720ec45764339876204ec19c868f029212d4540468f876205345f5444d95de051c52243398d520ce41d884b5029254545634339876204ec08280f30d520ce41279157089a0c7c0a6889117da275c44984b108e6278434789e48d5304ec1d8863182922bba19cc14d02920ce22bcc45f0b661bb420e831507364a3a1d8c579027612d491c83b08b5f05345214579827605345228a1716de28da1d8c4dd1032030c49d433793b62bd40388467033e021c7378eb1049e11d209dc579196e04143c885790e2205240a68a3d066e1a446658ae71896343c0959309095e1dcc8d094f116c62334675813b1a324adc2fc83b11a0915e60a6810502921e442bc8a2f096a137440c80c315b230f43ae8caa8af3041438881490d221e442d784b501e6137440c881d01864684a78857911ce1aa45728ae115362b7c31892d88d532f844e645798af24aa45708a9b08c2092c466847520e516be0a68149146e28ec4ec8b4b142d0cf67f98e55035a3e5a15cc6fb0b5e12d426e881901860cf425a84dd10322c6c25a84dd1032030c13b82b8867b0cf457d45af962e27aa27dc14d0d51130e0358afc85b74c2416d8138867b0ae491c8ad28573326c59c4105820a05240a685470572346c0a685470292041415c92831a3a32dc51e8ae70986347a15cc2b909ba20647238d2715d632ec8d68d28820b04140a4814d09f630a441f8d1b25060cf465b44fb820a05240a6854705722bac66785b9189d0cf64388ae6857301ac57689d915ca16bc56c4105829a03cc19e834f029219dc2a384fb1852041468d928305720b5c84c44fb8292137440e87ef09f601ac4fa89d9223e2b6237dcb15166d1b7e5b78c608d2716cc5bf895489f72bac27d8cba8af333342b9cc3f1c4a2b6a29dc5b918a113ee6278e251a41134627d85730d26525a134c573270d00963b48025060e09a4892448b95d6498457742d7996e0b5c573447988d60342226c0f3069a455a205c0f3108d0f2e1bb8e36866f0cdc583833718d60d0469743838342392a1bbd2b9246248aa19fcfd3214206b4759433d81e64eba19cc9ef167a275a16dcc6b015a2c1a16cca6b16690b2e9be8b1e83ff2b9ca048d1a820b35cc57c40f3829207fc16c82db059e041407989f315362d8c25a82cb0b722d0a165cb6d168e45245bd41ff820a307c1658a9b01e6041460f82cb08f20ce40ff857886730b2c1668713283617542fc8579153601ac1e541ff96ae4c5c5b5410581e60abc0ff82cf05b60ce4082833d15da34749fd8a4300de12d408a876301864a649548d58820b0abc07981ff059e0b6c19c810527f60cf40958ac9148601bc90587732342045425a8d1c867b29746bb88e51a610ce60ff847906ee0ce457382cf05b6102c4ec43398e2a0b6c167824f01e60abc19c86db067a01bc076833f272e4c243b9877919f232dc68f91a1111e113434691b70df6341467585d509150cfe0768b4d07060cfc680433d947a291419f833c8673) (ReplayFast.packedGroup 6 0x20042bc8cf71362199436a86830aa230bc374821b1c3e0534041457980ca002414f88f5022513ee03280090a0e0a7c27a86730a06268437985d11336027c3f8439980ca00141c6838f12420e6423b862d0865135e04f8f088863405c840823720bd0f669438228853f0a7c4a3436d866245dc732429f853e24bc1b6857907b213ec26b84b509ba206472388250eae1b54480833108621bda1b6c59307b213ec26b8005071e269403884671dba20943ab836d2772028c068436d8b260f6427d89a509ae01c41b680130036020c1c693311d4d164e1b683d9053e141c28484f50e1e448c6df917709c915e649b89b908c2135c1b6801300360f6427d8083071a15e403883931d463a9c1238e668af30f6449884fb800a0e347f143d987b2135e1b6889a89170f3474d43d987b2253a218c5d51b7e028ca24893087b30f6449b85b312b50f664a383d9095e2f7c40f885108d60e3468986190aae17544908dbf28e2028c46e43d9928e24dc4dc84b517be207c42888250eae11ac218838d0b66344c30c85570baa36fc05180d129fe0f62218c94f097a24c425e83d906da004c00d8083071a01c4234946f1d460e4c49b43d9933a26cc03888ed014611d42f742db8c72188c490429f80ca002400985030046008427a801b08620f641018149070a0a7c5f185cb0b260b6a1ecc4310f220a7e03280130a0613d41ec81790ba20a7a218c0650a0600842188459840210ce0328009002613d42c9820c8863019428184f50ba10f660a4825112190db60a39337128e248c49f8937117612a48a48900853f140c0108201045508a614f8229001109661899436845708ac463800884330c9435940ab896637245f940098156051c00440ab81562f3c0358aae81572f4c5578bcf01562f3488d881901862f0c9718ba88013002450040ab87b20024055821905aa280210cc219178e1a445e782590e1e4dbc1ab92b914022abc5e885d501f62824155881902fe1e6ca118ba884b308645e391cd26dd02ae1ec80ab178e1c4402b40ab87b200241b38a01155e03ec16a80ab04b21c3c6c442598d222f3c5e88bd5118a26f45e2831f25720c241b682aa8157002450082d5179e50d40558bd117521f243e8846b065e02b40619191285902ae1b38bcf286a130407d825906de0c7c192832f266a1a7c5d68bbb25720c24235914108664132004c0ab17ae0024218848b05d611648a883168863135c2188bc489af135c9874431979e12d421884dc89af2f1426b88250fa64dbc93c8ba889af2f3c88d8bcc89ab208426e448d8fa6542a245c00917862f3c5e6911b104a1f4c5d4950b178d11660af815d061623aa218c81901861d745d4400986ce041c00443d981562f5a10cc14d140102ae5e68bcf0156051c10c40ab940202ac5e78431178e2f0c254818f89ba20943e9832d2319038622c92248157122c05540a78952029a055ca01179e12a426e88250eae1f4c40e91a10fd2206c40088191c8e10c45e388e311c22f14370935d064e1bdc5e9848f09aa12443458689091a2ea42f284d71792029ea24807108ce01b48d480a701560f64070818e89af19bc32d917f17a9123659f87f306e1122e5e784a909ba20943e988190f3610c42458355020248ac0518a01178e2ea41988371055e541c34a82ab02fe3e84184448b829e10c61b38c30843312a437884dd04322062205c4a90d250fbe7bb86e71ee90f8e32d86e70cf90f6e611871887633db489384308717115425a927b22850ce696187d0866f0f8c1f784a485b74ddc16d8fd504223e8a16dc209042e40ca16cc15d141d0b1675981a320090a5614a8f8f04723c8214ac23f04663c8a127d46321010906120906b20ea183c83b42418482184c308907a8483244c8364235843641fa10ccbd7155e4e245d441939fb6441410c8f1a8267121c79e41058daa20f2079cbd91b7d021e0b7816d03250196032814915da09040798105046a093c03281490266455c18f814d0e2a27fc9ab89d9096a137440c881b1c8e2004043858525b2196c57786d50dee28143744087810e22247374235846a09060a4806515cd08d611a824100ca0a5414ec14915d10a560a48631158e12d426e881f10a2052409d8ae0848301940a48241029a279a120c065046a05240a689e913de278c4eb85e10276213442a8e47232249fc2438954846b0a54099c2350292019457540cda2c2329a032c0cd00ca3472066c133058a03b403284d7020a052407993110482093c38a89ff22ae102c18f82db0ee61dd43bc87e90ea6223c68f86d52482121c248848d199633ac67c812b00e2117426783d908220334625424180ca09046259389109a0a72165ca9d0f850b1603283b08483019409981052622347a099c065046a346a032c23500ca04cc25a8241058a0b2c3788336859704141a580f322ae0b2c5b78c508597376c92a8c8e858b37745b78ca4848301941208d2b052b4c440824241846a0194693413380ca04cc0a68a2b16de29d2099c23500ca04146939311029a2a5a032c2cb048208d416c841f103201940999317271230fa099cc53083e2064061875d19a5019620f8819020a03cc1a5915700ca4e24626841f10324e2407982eb0d2a09d410383671892107c40c93890daa206c40080ed11f623fc62285b3052a1ba418a865b0f7e1f043da81331686)) (q (ReplayFast.packedGroup 6 0x840a38a3f0036446c41287d3189a542c65c80b904da34942fd92b884db020c66f8021028e28fc88d88250eae31343e9950b197202e491580a3289233b41dd810106620dc415f83e11a4102e6626808319be446c41287d3053d008688d8819018602e4626401b8036341c0108c4d0106337c88d88250fa6051c51f950b197204043ab847301621154692944901a20d6c676806f22122d941368323199a4ae430180f305a61a7a136cc4d0106337c41287d3028e28fca858cb906b61a740808371053a0abc15f85d5054e348495c865722b209b2010cc4d0106337c574832f276d006e88d88190186313405c80052236006c41287570fa631340418cdf1296051c51f950b197204040108ccd06aa48ac051944919da0ac469082bf06e20cc469291bd0e1a0c1c13292d685630eec1f04021989a020c66f911b104a1f4c16d927880370014626808319be006c1588d25066200845748147147e13cc88d88250eae1f4c4a5950b06e232e415782bf057634845b2869525660d4c666922b242a028c1319449127a33b41d1807d077612f4a3883f886a731340418cdf066212a4a4682db861e348a158c08319be00845748147147e446c41287d3189a542c9458cb8853f348ca568ccc8043446c40c80c30042313200dd11b1032030c626801b01732ba4010c021182a333200dc1370baa446c41287570fa620643cd8c4d0106337c4a58147147e542c14e8cb9063e0c8c0808ccd028a028c05c8437087251246768101028a028c8e683070612454413181e7003609140b983a302fe38dc14f822d04b639040ea83fc853f4f5425e871e853b20943e988190f36542c1b88cb9055e04041ad8e37028a05fc3d3420389de203a0c9c45502f301bca7340f381061a7438685d51a42337c51f84b5129a2524452845515d2136c0808819103a051412a87ef01465404a63842f085a30ac0cf83b50812422c355865f1a21020e14e8021199a01940048d2311a63132010c021010634940a68a3f01e6107a041c0210f22020a010cd110952137440c8a0d19be04bc18b802081e720649c48c4c810701ac6904021947e051c5748d1900d634842608691189a0cbc056802306e2008415782b1033e32e407d83571a65008e3e487d1018646443dc8138804328fc0a38ae9015a0cbc035894d12920dc467d885911a2206404d809d0186373c9718139024e0b1c07887b0803700140ae886a80270cac8c64005853e00140418193002626544c78989130e19944e38985003620bca7687190baa0d4a00dc0830026265414f898f131219944c3850709ea19cc28185c90e3e467c4c64013920200141c6838f02f2004c4dc89af0036110c2f793b924d218bca8189a280370a7c0c98013137205e488d881b226626bc23080a3297223d40c982db2302106c101401382f203cc0c9801319ee1994259800509ba02ac40c881b12d6391c400841527ce26c44028978802705e40c980f309660a7c0028399124253b422284db1032391c20a801311ea064c2598921088a136c40e87ef103620048bf93d10036271c4bd92b912d9006e4bb92b912d1004e0c980130046008400d89bb1106271c4d244158662490a1ccc17901e6064c041829f000a17541ed85f906a6220c230891a86a7064c14f850709ea19cc002838d21de0d4c87e891b08da4cc21a9c461032505e64ad850309fa0d4c30085d5053e020c38f84f50b92064c07984b30a0e19cc002838d00d60e644da81791356233c8779105082a136c87e881b086e200471893e712f90e6625984dd104a207c3e98851295a38a430a8979239a25aa1a9c19301e612cc4908dbf088a136c40c88251c8e1f4c1a989cb2896274c5ec928b1c5225c21a9c29f0106064c07984b31242111426d88250fa6206c40088191c8e1c7c27a85030b92141c33980130046008400d8353136a33dc223934d1c5226ec4bd91cd12450d4e6df8bd90966248422284db1036200440c8e47071a19949f390ef220a0d4c4d58979088e38d44d843539b7e028c4908445083652e2079c193053e020c4db89cf135a12a41a9871f1392255440c881b103e391c4008851088e4d3430a89d112fe175471a80f286a7064c14f89b7095226b44e7800509ba2064723835329da268447a89c686a70a7c00285d50bf2274436a83310ded064e14f80831366270c1a9850709ea19cc002838d1352064c16d820307321c64417890b133e091c1c99066873300141c690ef082a0e4c87e846d133d0b6e14f80830a0e13d4339839905b6420a1ccc29f0e3218d44854203853e020c28384f50ce6441483e87190c7e242a0c9c9a9053e270c1a989c50106141c27a86730a0626fc2e4871f233d020e0418193053e270c1a980650012141c27a86730a0626a42e8809f1e29064e4e28065001216ec4d44179853e1ddc4e4408380ca020c010850309ea172c22c808300ca140c27a85cb12b623cc1c28507053e13d433988f52209020e4ad80650012141c14f84f50ce6004c28180230a12008400d808322461c4c2e88541040610cc128817911ea064a041c0650012141c14f84f50ce6001400985030042020ca76846d040217441cc8433135a33dc31682510cca05e40c9408389f60194004850309ea1744041829f071a26dc26b89ac81070194009829f2686002428384f50ce6006c23384db1036) (q (ReplayFast.packedGroup 6 0x8e0358cbb19fa02b403584491a120cbca05802301863a9440c8b67083e3504520904119dd07a60f4802100d6083418785c52512201495c8bbd1a12175444545c580d61e641978ccf055228c420f881901864a82106c02100d608342e280ed083e206406187ff0f3330fc9448c4e8b8b0084106806b189e0aa450b402183d217145758ac700424a241548adb15622764395c4b5239d00865638ad900422764a1a8dc3153517160f4872b0bf22b1c5f9881b10021a8c3d392b90b891cae0f486a306ce2b8c3cc8ac70f4e0d5c8e692b91cea48ec30f872a8f4f2fcc41287d31c522b623ccc1e917e6206c40086a30b8b2b6c4fa917e83d32bb40f48d0b21964f82242c46119fd07a62428cfe817307a42e280b8890b3144224c40508920cbc0598485027250b4249926a8f27008c752477789ba543c244925a8edf2fcc89f8e288e571154a2980b120da206482b904d0dce09541b48c2b14291be6080835524560c24183805104c610e203ac2bb06e21f243e687d11c8e46848c880750912125492084dd1a3901d603182bb022a01d424386f924821cac25a84af003637142ea94ed1bbe17a464b472b890e22bc25a84af192d0d26308834885534a2415445d1849a17422a0cec9003d0b36166872a82a706a40a94083810615022fbc03b26e508965d88224871b057c32a838c8323118c3f0405583220152217d405085d0ec605985e907610f062fb83c0845b2034116476988ba1faa171c26305c51d8e5d88637045515362a68d65264d1c2e36d82bf0e164f3a3b0cb5916ce27cc5aa818316851d2e0d293f08e773a5475b86e71d691cae16a8ce08e2305b41164707a5be243a2b7d06d042e3eaa1e0c3c10ade155237dc1cf29b91bce07d82d50d2a130469942db8d2a0b6a242c0c310321dd43fb8835090a201a370c6070fc517b69d880c129da17b236fc2dd05b509ae080826a8db3187c945871888131c3c20441c7838e225a359c28b0f5d1ab661d81b11f491aae8b881f08d53118c00d46938236053a170c2e10e191a3e38785f924251a368e691c48d030edc66c467d896a50a2212c70f23f9074e025842503a519ce610882c8cc70b6c517465f85b628c232ec0a31029195e25484b51475192e5b482bb14850416259810485531a7407d943509820b543878df31d5a29e415446458a1e14f40d585688c630b4c70345f38c3a393426d45ef8c6618dc36543498a260f3429c8348841b0cbc056820c801320341c28296800b001400442d985b20022012c025001117468aa80088b972edc00445c78ec2002226bc7690011116626b800880cb0194004420788b200220e9c20703a51716103882682ef081c0bb4565840e1592217c42f001110b62168008822f081c08b417d840e05f213fc27f00110f861f080088b77081c8b94593840e216a2c7c20729490a8610382a08af3081c938456d840e1b622a4c2071801059e10381668a83081c8a84223844600220b6c16d001108861108008843b0874004421f843e00220fbc1f7001107e60fc800884a7081c12945278b8a0022126c24d0011142e10385d0845b08b4004416f82de0022284c5c7001105ce0b98008844b089400441f583ea0022283c06500120c44383450581861f24752430d861a0dca281cb6316ce01ac54d44fd89fa2eac107900d021a3de227ece17041e395a27dcf7f0e4a086c48e42a5906e0a92100ca310622290a043c0650a8217cc1004005800a021a16cc00505b10096002802489eb001449e4285800a0a1226bc00515fd116600288d8887300144184433800a5332206c005081910be0029124885b00142b64409800a4d521f0c0052745076e00281da876b00148bd4399800a4b5a1c7c00523790e36002850a867f0cfc1c681af03623a221c6d1ef1f710e0e380813686a732e469e85b31a690d361e2858e867b210c9e98b1285c31c24348871e85b7130436742b19e363c2c23e8ec2855b40dc7bd847d20590a9e2a7875a853f0cf442f81a707050a7614e820919210a767e0820f1da10a5e14b8fc11da2086c7ea4297852e149c8634297842e085478b426d83821522113cd7b1ad216d46b540f38d221a541af4019803224b44a18823124e089c4af80f3262e22da079c823124e089c4af83271286051c44c84b501e613544ab40f3828e226407982bf12a1089e41189271286089c45b8083028e247c44c947b12ad089e4118927128623144ab420d80460dba0d0c84b27850566411892681e7051c44c815b02be0abc159891f020252fa05cc30d2049020e34e815b02be0d6c08082ac803f089c1068008803323f40a4801f003222dc05d80ad0106006c03280090a0a05740ac84f712ae172c2da8f288107255c0328009003e057c00c88fd0106249c340834b069a247c45b80bb015a02e40c088d7009609441708f3e817305740ac815b1e5a3cbc1048f208107019400488fd02ba0564008815b00320c440f48fdf1f36403c12888d7030206840d1891f203a0a5c72d401b80363462010c4b510a6542a00dcd11189a020c66f911b104a1f4c0108147147e02e4683801b199a0c8c239950b1a4a32e41ad94450baa0a7200dc01b0172341c0418cdf0042051c51f850109e2446c41287570fa63134a858cb906aa48ac051847308aa512469280d119da03cc0378b650cf619ba05cc08319be) (ReplayFast.packedGroup 6 0x9341ad8101028a1a7438686d907b100960108147004a074c26e88250fa603340d08a31199e0afc0558372834306840c1c323004503360d08025004210940c140ab804a0334187802103420da418f80ab19561a7466284610e1a47f45ff862b207d02ae41d80aa83430334010814703a6137441287d3004a07741878a310342534c66741a183ba03340128021028e1a4438784251d5a06820eec021028e52340e9c4b1096a12cc51a8a410d2221d20d0c30f146232aca848cc283072aec01140cd804a00840a38a4319a212140668023084a0c8c69382bf134d033665e8021028e290c25a848509b600840a38a43004a334419080a5856646ea012c021028e182c17588bf007200948958d2680db060c011403986b23dc434e880500d9009601088bf06b23dc4305865709ba20943e98039014a4a1438685f90bea189430f9109004a01b691583cb02062dca012c02306b23034175836700320dec07f826f00da13cc3b081dd03c600f43588207004a01440a240a5903a1fbc45f83670cfe1a741bd80a5104a1f4ca238022814b32ec4ea8cb480db19dc7528a8f208900e645f8359181a3dc417583670c1639d45ff837b0946127c9b08373028a005c00e800f062602fc76d824d043a17e404087610bb60a7a011c02300ca3104625806d187e029461e803928f6314201cc03918950296625803900da30fc01180651882312c052801b188a30e462840a580da30fc625802300ca3104622910f10362004628917f0e5602941938c5321964f8a052cc4700da30fc01180651882312c622910f1032030c8c78ac702020954395831f064e051462980a30d3a4a7c5f2406d804601946208c4b007212d40d08c3d18a2107c0368819103a2b1c12a87ef2342040491583550146033462281e9188608346238807092643945a18213189e02940e942138d2a0b4c15582130611083640283bb08da314c624951b189e160c7f1943f007e1be20f4cc4b034230f401c806d158e48ac0518672819b068461e8c4b007201b456380cd1889068662580390046019462084b518a2107c0368819103a2b1c72387ef26be311462983591892469c62788bf00360b84054c5d508f5029632d866f27c501b6625812f03d1008e6228c4b0046443c41287d303422b1c03680a5187d01b6625806d028e285c622885928d2209405187d3245602a461e40af849a0f8400f8711087100e6622802380da285c0a38c41158e216401c881927be030c629940b004502960368c41028e285c25a9413061a02a419382bf187a314c6278425014a006a011c023187900e601c8859103e214440d9133015e311c0518c491566310c1dd8c51088649a42ea923f003500e642c881b0fca23fc47d82b70996049c106809d0072444a15bc06d1882216440c80c3223a30f40118c5309b23142011c06d00463102121c4cb024e083404e839b222508369f784e683d301b418b41d383d2311403684b5020e074c26e8c3d103a1fbc48441e980d62b1a0e9c06d2456028c62082bf019a443c2308819142a09542488683081e314c4028c46819b01b400d80cd096a25544128757103a1fbc91580a32892237c4768c431686018c0e981e9189e0adc106865b262a18c4629420d803648ac05188df168623b403181e9189e0d5432c8243041a10bc2ba83bd07fa2f9c2aa42b7803648ac05188df168623b403181e9189e0d5408086990d3e10bc106824387223ffa106c06d1882006c05188df16861604476806307fa31245f392b918a2546c62941e986aa040425e858905a619bc95186990d3e14bc21741d380da310400d922b014623b403188df16860d5408082af057e1a6434f8c4f085e12f42c4866f0a5e4a8a066c06d188212d44aa88250fa602a461e81a1158e033418f8355282630fa0d0c06d0341033625a81010cba0512054cc4105660dcc1898c5080db01b40a48ac680db02a4629806d019a07a498b8c3e815301b406687150f22108461f810706a2314438a8065187a074c15b850680db019400d806d187e108425a80a5955a3142036c01b00d6313c3c88c5300ca083461e82cf18a21a5423588ff11f616d436a84df1036207440f88012342214437492fb2656187432d83e30bba175c2ab851105b612f450b8c49188603b43308673235201b405280a9275507a662281e918a1083691c842083d31e44629871500ca118442c809f27d2206c4128c3d02261d5c1a589ff0cb613b46f989f101a5068662081a1187a0cac0f493c318a107a642984a9189106860118c5310d20684628402380463142066c06b189d008e0978021003611ac1b3806b118a137c01180cd23d2333a066c12f0042006c462881f10a220943ab87d31036200440c80c30d4611ac34e8275065e02b41ba8dcf17364e949e18139194e133409482af0052122406680a10b6611ec68986e90baa155c32d92b90cbd033640f8851104a1d5c40c879b08d61d1c3a287b522e20b1c9c681a71a26522412140239412207c428802318a230fc95c85d5247e3112011c8c518a230540619400804300840f48023019a01ac62790cb188d033603593db076e0cac3488cba804707a401180208167333c663870f0bf21392011c023219608340598cb3147212d4429801281670cbc0598449146e033420f420d8046432ca1a832f27b602b4659879316bd)))) (q (q (ReplayFast.packedGroup 6 0x12f42c1886d049a13448b5937e815701d40108013034232fa009c02100ea004c32b80ab016634aa055c0750042004c32b84dd104a1f4c40c8e4726be2914041d50b0045004e0108075028e020c68b8d0115de02ac254911b0656214c40c881b254e030c3f28b6b002641047d64083828e01d404180d7222a206442c84b681af2b645768adf065a22b2055ccbf15de343419593da810701d40a3808319fe44645764083865a01d49af888d111e46443e9945310b24a9c67a904116b900e603a80210072122424384a90cae345c68a81470daa2b948df8022807301d404184f309e2008426e88191036207441280c30fca44cc40091a10fa6035c01c865b0d7e4e6c05581d30166345c241801315de051c6808a4529d60acc0778b6b022a093403181da83a701d40108cbf196a32c44e38caf1fc60686659816f88e6008a055c0ab03420c4c9e1855103ba32fa06bc0750042137406b88250fa614cc0ef839100ea008426e88250fa620640b78cbf03a62b640f1d3890045074e0108cbf028e28bc116824d00463fac5aa416f80ea008426e88250fa620748d0881b22661f9440c80c30166345c240801315de051c52294f116d60934116401392c22574009911d2816090c68040b389ba20943e988191c8e02cc13b935f028e2bb201cc0750042137406b88250fa620748d088191c8e15dc29a81e302de00e465e8d2b29fa2da201cc02100724d7c5b592a729e2074a01cc021197e2d5436a803915b20ccc920848f06e219fc87282af0cc500e65aa8021197e051c01c8a2e83c720943e980750042077e05581a106264f0c0ee8cbf202a008a0eec32d0566074e195844c834332f40e982b315da051c52140d790361f9440c8e4700ea00842d48509021232f46958cff1c7e118406b41098e9a0c4c68094371961020e03a8021010614242e982af034202ac0a387d10cae4b32041c0750042020c0848147034306840e9874d062620e468041d3997a508469541a195de2b6412c8aec821301d401080830aee13cc32b84dd104a1f4c05582af0d964e6c14b40ab8eca0dc465e832d1a55020e041857700ea195c26e8819103a209472391a10fa602ac0598a2f197a1b5408483310045042637b848f0baa4394321824d16a902ce1968bed231a290a055c0750042020c32b84dd103a46842bb8cbf1a2e291415980ef29e246dc90e8b6b19e6018c126816f097a2afc0ef8643248a007a041c4c1028e15dc28684f300421a8c1b3860b00462dc41b190db21ba020c9cd852f1f9243442fb8785102602aca4882dd0ba102ae0d284ea810742b4260814721c21b2436592bd0dce19fc1578b6915da53bc65e40758166008468f8d1d0daa01d4573833300460ec46828cf927121ff48ee82af015632dc04183671a1e04240a7858505b6410432d82b48213008468f8d1d0daa01d4573833300460ec46828cf927121ff43e4873d1996020c0558cb70d2a2d8c7f58a3d098210b407d865b1612485c67540ab804601d457380211a3e4b8c3bc888f26be347203ac0211a3e008c1988147147a020c00c8d1d0daa357c65b81010d2a0424915835500ea2d8c16986990d3e48540818263015602be217816f015d01d60d080830042347c0a38a3d0daa357c65b869502020cc41b382bb00de01d44c1836d1a0a18fc67c948f1d32117467541a18042347c1988147147a42b482f8313049a2d8c03780751d4104260108d1f1a3a1b540118331028e28f4665830f202a199c43c87c90f9617942f38e471002490434480ab01062d8c2c2830f0d4625144a0860b049a413c8bf851124b902ce0108d1f1a3a008c19886d501571a6c67c408383fe008468e8d1b1a3e051c51e82bf0d5e008a012c0251a1901b606193df194e291201ccfeb004500962248022804302ac1b3814f021202ac01283670032303401080390106473494586d91cea0994174828b0e2218941da86f901650086084802105d602ac51e80251a36182c0368cb68213009401080ab147a332c68e830f1a361c2c68740ab8042051c0ff8025804234740108025015616145b18e2b05760aa451e40ab804a0abc38786910042487c3658a3d05ce196c9448023199645fc187832310ee42b4061835b231e2b9a012c70f0042009415492890156008a05cc70f0d22102427284f11f3e14c43178540815702ac665835b061e2a9a012c021004a051ca1a8ae70172432c68240b9804232dc5b180230a0a1d9a055ca3d15ce19e46654025a54a1c3c0108367117e312c665830f212e415416f80b9049900861b38021028e009415780ab183622fc0118abb0212068425384b523f21bac51841a19576137426a88251462123465541098042051c01280ab18361c3c01182af148632f424280ef245e042440c8cf104aa20bc68580b1256e2a8c67f40ab804a00840a38367003204041ad814501563dc460688bf0106473495c88051cea0994174828b0c4a2dcc1da8051016705bc0ef40ab804200940a380ab148602cc34782d30046342ca748b68816702ac2428cd1004a0abc693945b104a1f4c3ee8022815700841ad8025055e051c055830f016603340c184d4819b12d42598a4081671c3c5538022815700841ad8025028e28c405586a305a602cc3cc94e916ad02ae0108147004a0abc518841f104a1f4c3b291fd06ce0094010814705d2) (ReplayFast.packedGroup 6 0x3dbc05c813f19ae101421540af802601a40438add014e22fc6608cdd183a008c4178cd90162115425e807510320954387801928da45644248cd728ba1014847842b028602e2053c013010e2b740368cdd00d2008c67288a70d2a04042398cd9014e335425e858308da210419b8fe2814f004c6728cdd19c6021c56e806d114e040405388250eae20743f48a33096a119c66b94490146051418f949b0922460c66d40a7802633740368a33096a029a043c01319ba01b451984b5004603b40438ce50f6e030c40c80a7a71e335a043c01300da28cc03480230e1e01d440c80c30eba1a346604075802633740368a33105a48bc66a8455105e3362036c0690046004c0a38add015a01b4387943505521a445ac8cad25c60d043ba879d28b21754382406d8026338c011814715ba02b466e8ce5068e033a034c01319ba004c6708069195a01b456e80750d3a0d6c04385f90e19021e0098069195a33840368add00ea0d6c34e929f002633646708069195a01b456e807502020d6c0a280a30ca2335a03ac01319c201a4656806d15ba051c519810100463394043831f028a028c053807519b1029e0098069195a33840368add02023394043831f028a028c0a38a330e322fcc4128757289233542368cd71e7619dc23090fc810f004c9308ce280eb17a41c5406d802612cc66b802300262dbc2dc8ce519821a74402868080d3004c67084b3004601a456e914919ad01a60098ce10d0e09d40a3837b19ae118479d8a14804b1c4c1a793470b360c249b0801d010d00869c4881917e5004e053802515c2029c010802515de2bb436a8075002602bc34a836710b21d3440c88251c8e1f4c034806d00462dc437b85d502061614082814f0dbe196c06b41058b0a12f45059131208217b2081c02115de004c34a807515363fac4ec84c101f610b432d921701af2b7c4e38ae480db2bc43ed406980ea029c012802115de05bc5714025815e01d401080d71a0200940828075004234042308103104a1d5c3e98819018625844ae86a3002609d40848023015a0344034806d00c633cc2608860820b01d40108d0108c2040c41287570fa62064061896112ba1a8c0098275020a11b46798109004601a60568dcf274a03441b88ca70b56049c094809d00d104260108868820b0084680802500e9040e42c8d0081af01d406b93eb03c6206206bc33300ea35bc01140cfa71220643bb40af814e01d401080af04962baa057c0af00ea0084053806b15de2bb44fa926106d20412057c0750042029c01180cf01572bbc0358d28814f004c1b38021028e02ac05381c50e32040c40c88251c8e1f4c55e80af1a52008c19880d727860d54126905e815f008405787588207051c03a80a7019a137206bc819104a391c3e980d7295a334c9218cce81af34ac3238d26815f105401140a781560abc0098101028e01d401080190d2a035c01181090782029c1aa922b242a1a641318103014602bc27a94fb02f21d3c3a98e47103e20b46798cf10662543a0bcc17906262bcc0d041799486512467840a78026035c01185850d2a02ac157814700ea00840dc922910e6129c0bc84dd103220744128e470fd246843e98757014e34ac5218cd119e2074c03883c708ce4922053d4ad19a624a4518892519860cc48da86d5092a1244344868b0dee179405341b98212008c0a380750042196c32b84dd1036209489987d302f246041c88fe303a652b40dc833119a5074e2c58cfe837301d48e78cc3138e33120bccd171a2a332419891ce8213004c06b80230d2a02ac03a802102120c7c1aa81b906de1f448c8911b02f106e60c984731a560c3c66941a1948a512467941939a160c3c66341799a2e11cc6814109855e04040a2869f02060aac5b9810902f24154812824d036a0a720bcc179049a06d43b141798452089431a81b90bd504261b4810902f208a4112863503721a120bcc24d0c6e30ca084d05f1e0a40ac107824c81af004c05580750042051c3258695055e040401180d716d627cc579841f061e20945ab875706aa48ac15580a3156e512425d84bd16b5035e01181470c961a54157810105762914579830f14620d5491582ab01462adc46484bb097a28d2059c36920ad02ae0a38075016603341b380130156008c08080210e32033c5228d2b1a522fcc41287d30eae0dc43b2831f028a34040518461289205e46798b6b08da093483940cf86620dc43e487d1281a391c8c8950f1a4d02ce03a802301660cc41b887c90fa2391c8c8911b2a1e3452059c0750026051c05581010042291425a84dd104a1f4c3ab8371063e051468080a308c25124068817919e6018c9a98b6a815701d401080230156343419883710fa2464488d8d028157008c0a38075004211cc22a80b106722914055837106e612d418f832309b6442466988250eae033ca2480b3004233cc2c3831f033e0d9c03a860b0e3234ac189824d20f2340432885d52386190c21882211f6102ce00981010042006434a82d30d321a7c0818d2b062602ba055ca451a1a2dac25a819280730cb451340138046008403a8039002632fc65d8331281a0dc44338cb1028e2dbc56c4039815601d401080131962118465e8109196a446c41287d3103a1fa440c8e47095232fc01c802306624e249208ad906e212440a382af145e460c7f58caf16aa)) (q (ReplayFast.packedGroup 6 0x24411b81f3120a3e1c033846f0f2901560cf818500aa3bec0c2823b20a2067c13e8253043a408c04890b9007a280c02880851fee2f743cb8749023e01a485f83f1216600d420b80a084773bec828819f030a09f4129821d2046024411d8055956e0154982423b830a067c13e8253043a408c028803d010a0fac85983f7217e0f147fb806917ba1cc43ca90c5073a3e1a0c2c2b5030a067c154822c830b414413282b503ba0a7c0c241dd8a7e14e415e41859df60ad41328fbd030a42fc31e885d04f63fdc0ee87890efa48820eed09504ca0adc7de4185830a3a4c15a8fbd0a2a2fe43c2881303ba15ac1e28247218d077603282b5218e1a8ca714185856a09dc15a827d03ba061485f41dd8c7a0ea20c2d16d1f7a145413281dd212a09f40b2877b106e096c0df8ff7054a061411d902283bb09f40ea86ff1f7a3e1c01b827d03ba0ad414e83c507ee42fc28a85391165092e125825a857b42fc42e8ff6856b0af485f82a11d26004c15a9050857b42e4308801a8573058c7de42b7830a1702150d0b901963bea13bc63f218d09967aa8efb04ca09dc11682a10c7a0ad60ec827d04b50a8611682a10557067c15442a19df609dc11682a1037e0aa613e9145218d0a867de90bf1df600cc1168ff725ce1e243be9237053f09f42c790c6853b07544cb428584a609f61c290c684ef031474942659eaa3bec06390b884b3148c1c642518e02431a125c63b218d090e22b801a81f316d400d405381f2014c09242398c9241f211acc6918ee32645118c5b28f6325a0f1c6ad03c5084e7418e7d08363862088ceb521d643fc78b9007021604420d9c1b321fd073e0e78604841b083483c420f8b4a0a12106d07f0c1a4202103c05d1ed5080e27d801b273233da100c2011d3243341e990d28403080474b83d5219d08061e7848a834306846d141e98c0e1c320f2cb7913ee2d24a0f8aa08223144c08841e39d02486472141df85aa0b6a0eec1d504a5076e3fd920083a70e3c38641c7806a145c20d91668037004c00d41c58d7e1c7a088c3d30a7a04442b5406180c2017c98193a6837315bc82641a180d62c420bec02d0efd05e62618d5482ef38641078e5882df428c10d8ef481a711840698753103e21620a4cfd31f2e06ac72541438d920af4365413190ca369208bc78f10261e243ec83d3229e16dc322411190661f6404f914e8217441435290fe8213004c10140b9839202e2082c01304f5040e0e5825a81db06d412d40e38b760734032825a8173073436840af80ea0192053cfb91fb61a947e94075802604b2039c1b3026101b61e9914f005e1d0a034d09503523fda012d0bf1d2606cc84a4013802601a401280a70611004e0098025061201a2009c013004a01b40324069804a004c032807300d201b61be8ac480d301a4071863700ad01a6039807500da0d9400980230e26009403a806d00ca02bc05c820100d212d4076831115da452467f40ed896a008c56d9149198901ce071802500260194076854900e60944025803d070e18d42f5814d09fa0802076c0e3020603b482490ac820701d403680d681db038c012801300ca30b41288637002600940328c2d0046038c311806d02060854076410381c60094036801300ca008c773862301da082481540ed9f3a3f1c11c82331e4a4c147c940e3804a01d4036801300ca08a42e780d78046295c56d8341195503368a480228157045c006943c804b02e4036801300ca009415085a3022e02ac2b2807500da00740558c37002601940068073019a0dfc1bc83850c66035c19f850281af17bc3fa8306819b02ac0098065001a01cc06687151cbd033603a806d05ca071c28140ab80260194006807300da0944025857b0a1500960098065019a05dc0be8251004a004c03280cf0e2a0df405590591dce086c6f540ab80ea008c03682d7057202ac035834315b1033e82a82351de10336009800980120192057cc1719963474188902480eb0524009406d8026052403a806d015e02e451e80ed0046346c68e801300ca234c665802509c2347a057c013029a008c03a80cd00da004c52984dd10324e24055407580da004c01189ff029a01d4056801300ca027c4688ceb1a3a1174056801300ca28f446980710fd6332c1a380251a3d021e038876880eb339c67c8075146d01b657380af00da2a6c05c89d9010e0b0457540b9829a004a057c013017201b454d808715d612d426e881d234202bc13e406d80262b9c03680b9829a2762036cae50046004c025825126ae2bbc0438aeb223620748d087ef1036200440c8e470d0612d40cf806501ae11cc57180b9019e044403680e308fa2bb433b8adf0d4e49fc929846d069241c206bd25115d9033e009806500c601c40378adf1536161c44a82510096537c0f240b995ca2bac057810b24962bb2043c013029227fc0438ade815f03b4009814915d61254057845513ea2852057c01302922bac25a8ae3015e2bbc5f9881d0fde27d498a40af8e2619a2053c3790025021e036802300eb02b4339406d80260524032882d104a1d5c9e4809f15c101a665e8ad9060232aa009c01300d2029c387869100da2df466c406d802601b4519808719aa029c03a88250eae008c0588450810f008c00980a700d220bc66c80b119ba115460e84bd00ea206412a870f010e2b7445f8019015e) (q (ReplayFast.packedGroup 6 0x80a11acabb01ea0cd41934009801208d20f2c00903c9068600481a08263002409841c5801207121d4c00907510b8e00482e28783002498d42e180120b821dbc0090d2503ce00480f2867b002419e435380120d4a1dac009290d0ec600483da86f700241bd4089801202221cec0091b190e6e004896284bb002412e438d801245121c5c00911510e1e004871c870b00244c9437f8012264212dc00904b50df60048d3e86f3002469e43738012335a1b6c0091b150d9e0048d9286cb002466c43638012298a1b0c0091a6d0d7e0048d9886bb002438f43518012365a1a7c0091b450d2e0048d9c869300246d4434780122d621a1c00917010d060048b86867300245c4433780122982199c00914cd0cb60048a6886570024532432780123302174c00905d10c5e0048ce28627002466d4311801228ca186c0090e350c060048dac85cf00241b042e5801231f216fc00916910b6e0048c7685af002463c42cf80123152163c00914390af60048b0e8573002458642b780122c2a15ac00915990aae0048b108553002458942a180122b7214fc00913bd0a760048362852300246d542858012339213ec0091b4109ee0048c7e84f300246d24277801234e2132c73321f9094e0048ec71b5109462b6801a84970c4c001424987fa02a2123c0090e3e2b1406787bb1cbd091683990d900ba3dba03fc07f0151080e96480a883e7002463d41dd8452089407bc52d0b91019e8cd80668153006c004860b03ba080c67584b5048a03dc64082e10152321a07bc1f3040633ac25a80f714e2542a122c1f3040633ac07b82b3063e363c1b8420384060912052c0a5245d091656f8ceb01ee389462140f781ee32ba11dc32f254103de07b81dd83ba33ca07bc0f7047601ac675417f8b66000a07bc23b19e207cc6758245118a330c95c8357061217540f380f703e6107c40c879b1916310a07bcceb146a1a7467892b90baa0d5c16a93b502fe07cc30580f709be206440f879b10a21854a118c80848b00246758cf10c1607cc38f91cd118a358211dcadf028e28d40048ceb03e6444440c879b0ff6028c46f835b0c1647f4945871f0baa08ec5c78c8705a638dc0bf82450492079c19183091ac508ee6759111103e214494585d50c2a339a11bc00906bd089e187805683bb07740f9420f9b62006a0a7c009029d080e0a38a3483e7002466a41dd99d633a4678911b1032391c00d8447188506de19894c083670c3c8fb934c830b00248b6416f80121c7c02b415386aa0c220a6c00919c1052e2b184692839050e077844e822f1f0418d4113a00a0f4c7fe41118012050a086c009168e2d441878b488207002466e40f5801232b2076c00905bd032e07d80f504dd02be71a8359041e3dc2036c00906b90196202879e80ab4504115402f80261c5a004c0af005e0022025cf171eea031475a402f8196012c03685f100ca02bc1bf8385180a015c2dd94df005e032c1c28065180a015ca6f838500a9032e032804b015e033c1be94df060e3b34101404b80ca012c05780ed0006032c00d40ed99960c4468e404b8206012c1c28065003616d4057800306224e64662404b82060194025831100ad012e5fa8065029a012c5188b5700de03b4662404b8206053403580650026006c5188ccf0096089c25a841f08d6206c66285f32422044a081c5af0792334425a853a81db443c04f87d4819716d468e408588d6006a036c379061101a61598552807b14540d29194800314f45fe872d000248da017c06502de00bc477821b03663ad2017c065007a00bc10d859302210156032819f039a06d40e480af02de00f4017821b1d6a43ac87f90070092027c036402f9e163c5c7898e211dae145c1e9802f009214f439f403d80ca00f410d8f0b1e26388476b8049022e054c1bc8f04807b3ad40868f8c805707dc12c8c0c804b00cc91b4003a0a209f401290c300563a4c2508003217d00ae01290c300d23d5477d80cb122a42e2001c0691eaa009486180031806052c0e5822a800701a47aa80551fee021401e8efb2172017485580ed1f7a00cc91b877b0f0620dc3a4802b03aa42540a980030036118c050402b804a00ac86140ed804a430c0e5802a810b0094861819f005700ac12d4069807a3bec02a8ff7004a430c063804d018a42e4749862f02060094861862f1df63ef4115803300d2096c0ec81d5217e425415c877b106e054c91990ab04ea09e4842830304a20d7a034c0252186067c0d2825b0c5242fa02ac02521864bbc749827d00aa18bc07680671eaa031477d40678a9e0a441154055804a430c97782a11d2500f601290c322da00ae31690c6804b41440128e9300560a82012c02500aa0612012c02b217200940c28efb00ce032c8288e93043a07740e5803d00a225d402e90231406021484a90ab0b3e024425f8119046e07bc55c87951fee1cb497640679df600ac85c80c71ea900ae015905080ab072c142402b830a00ac14f821c805700940c29023055207240e581cd036a425474990bf1fee0124119805525ca1e343a0806721660f4c0158f8680cf537c0c24055804a05d40488efa804b00947aa90511df6031c15590b8804b414402a8e93033e009442e8ff7034e42541bf824a804b015474981851df600a40cf90bf004a06ac7fb85f1036e1acc81190ab210a0c1480c81550b3e) (ReplayFast.packedGroup 6 0xf3629384e30049063673083cd031900062d08e851cf2082470c809104662f743ca80011d0219d41e6c6bd1d110c2e0f38e79097a39ea182ce7f1d0239f41e6824884b324ac73840c78616052a01bce431cb2150c063825903123a1c73c8209003639fc231821704c200dc71d42178f061d241058e18818f396473c8e7105ea052c1828baf1d1100ae7218e791d06085c28c8e610c52006c2a183d122823864019864d0f021e0c3e087df018e38b421b9287012e39fc175831b1d121b9c37e84691d0e2e140158e7d01760fb48b740c79c3200cc74185191cf2085c32687830e92028c04680c709ce0284299c7a3042506260c48e2d1c8639843148e791cb20824115852104da393c2718230831339842a1843703121d6c115452385ea39c20d0ce2d1cb20b0c74241798e4606840bc93f320a5145e01183290621144e7e090b5101622aa27ec05707fa0bb47a78ef3018a39da193c4fd064d143681c82ed20ad10e621c835c8a1701bc196450980e2141e188830f1485141684190810bc223c2162c2c50491140e0098e0889fb140c3d542ff82be0574a02814b05fe13f4281c2ef05da406a27ec15f02ba50140a587ab05fd13ee85190a10c1a4292276d4a9029913ae7b58f670c1a3da2273ce7f018a3d42272c25b0459138e0cf825a89c3121c36f42a7849a1d5415384e289bb1a440b586cf29aa121226cc5cd08e212141dd8432877b0ef405442c588d20b1226ac5df06c9134600d824708d2173416244cb85d6172a235c46b19f1130e18f84bd85de12de184814a892707c42ca85c888bf004c12d445d8776111e009860288770c2c17a814a883f4ae40a543d9a50e10ea193c30502950c8622f801a836f122c249414b836e2d5c0a58327020e332c00d846b029e0aee25a82bb245e0f6440e8825063e46843ab90e5116203ac40b423b8146237c00d41b7998a06dc1938321090a121c26183970026006c0a58ccb096a4e3c40f88511032030c1868cd1247e1754011823b25162b6a190c3211956052c25c8ccb19a2004c00d847b0baa173420f8557020e111c186928b029d111e0db82d30036488c36585d31c1219ea20fc45d029601c425c801b083e332c9c780d3103a106c94b441f88ba052c25c85f319950f762d9801a836f0c840db8caa86430c8419341b780360f741938ccb0296107c6be8d81057e06dc637441f80360c9c6698447083e052a223cd7f0296332c88888191c8e111c63643dd87ba12dc6654467873210ea1eec60b06ba47f21d3c03f074d052e0a58cca876718ec12d414b898628c40a38a310996331442c88250eae20743f483b3097a1a5407d84c100c6006c56d8b570e6e331c0a584a4876712f4031807f105a119c412875707ba018c58183b318cd0f7641688250eae20743f4846707ba2c141d98c6887bb12c44e383930cb60f742ab81de899728c426584bc8987130c19344cb94620c9c19084bf1955052e1d783bb0962052a261c321195512fe2608726897b051c25b43218642332c00d81470ae50c861908a30896f277466744a7937a006a251c60d003512861dd83f8892b0b5434a801b061a1aa42d992030d9a155c32d861d17821ba2249c3bd07f10c866658039803611ac0528321056609d425a803918c60ca418f9111103e214440e87ef18de319c634923f234e17546da8c6c8923121c200c485077602a20d3c3bb087905860d3816083670c8c0d941779ec60922015c02b1ee101660bb80588327064c1b24345868a3bf21e2d1cd0dc100060d28000874b0f141d243a7878a0e9a054c40101510fe61fc80a887f70fec054446d88da02a21f4c3e901510fae1f580a887db0fb405443df87be02a203ec07d0151123e2ba80a887470e8c054448d8b0202a2245c571015112262be80a887e70fcc05443e587ca02a21fbc3f701510f9e1f380a887eb0fd405443bf877e02a21dec3bd0151121625e80a8858b1214758414982920b140d88786890f162405444578b8e1502030c0610331103e1d7840e80ab1d5402a43fd9e0a17647af43d587fa03147ae8f251e623d6c1ea880887fb3b2c7698f0117f20f562c8803c879f0ff405483cf07aa115c73443d5879a0f5473343cf87fa02a48358e6b079e418a1ffc6bd07fd121687983d321cd120e87f84819d6a0f4c87541a789023e547e881a70d8a3eda240c1ad0346400c3628ff088eb11a400d445388a63412239c84928b9114e00d845f08a508860968296815702ac1104349897e02a20d0c1a10691078e0e188e880e7078c0398c3b1cd50ed648b90e284030804124421984320cf41da4219a6ca08641da446f91b602a2230c103062219f4150420d841a006a089c1131ca9115e83083d320d511563839480830b004c0c243ff8d7e078202cc013030a0162123c3ff0151016624b85eb08aa08a400990550af2091c2388475061a51bc3488db500b2485a22ac12d0bd618d482a4451845a14a420b444f8d220f6a226c399088510e66da830c885b14f40d28bf0866f0cdc2d9832c88570ff42b380a88483090400d442585d6045a210c3ad0bed107e9908022882f08b482e822480f701ec05444158dae1984205440980260fc6186805687c3111c00d43db80260c321ecd1bb245d0eee1dd80a882cf059c0f481f928b90f2e009835c8793523c054424b8b6a092a1e3c44508b6))))) (q (q (q (ReplayFast.packedGroup 6 0x6848b58093017f052c1f483df07d60f9c11584430c0e00348b28137017e13f41ae86fd015d02fe1cd806d0e02435c14984c68127004c045825b0022052403981a107d60bac049835d061a1a44057c4e1029d024e02b8099075a0592045c14922d608b2008c0130021009e0d0846d0c16052403983e907d645ac8b2822d00160034013862f049a18fc05f818d016e48dc3c2881312de022c28a85690a72440a045c50f0ad2036c29b819920110046238801b029201cc0d083e907be0fac1f3916b0116015c0499165028e08b4005800d0022096c0578437027a0504252870903b603f48a380df0e76036207ec6530cf5037e8a380d9176a1b9c2888fd52206059429c877b0f0a20dc409856b0216428c0de8171200d036606c87290a3a0e843c084251ded03667e98fd509fe3f62057c22d04b608ac2218607245602bc90083d103c2109c60d40b79e56392c0628ed081331cec1a280c507dd024e04581a1074614bc27b84f307d605241f483df07ce45ac0498099026e47f4718814b016e007413984fd0e0604fc25240b788661c0c2064099a2d606841f383eb07be0fa40a4808b0a5e0e8c221809389ee015c00d843709ea02dc10680fd0866096c049809903c20a8c06f4099851e037a049c4f70866451c27984f109de13140f080930d4238d4102822a81271a4416e81410125022e0d0814900e60fa41ef83eb07ce45ac07f84f70a5e0e8c1ae81e7011610cc348830c81171a8c27984ef002a00740458099016e07d4642819d04e60e0c011823503120f5474f8e731c36391471e8e2f1d16394439486e702ae0364019804d0ef6256439041e7870e040425240ff8036052403981a107d20f7c1f583e722d645940a3822d0456003412d830d06ba1a8c34884a5020204fc09e843901fe07a42ea83ff05d6008c0f382090426008c10483290a2e0dcc1088102842728bc6588cb7042312d423d4209862e0ca465e41e783120f5474f8e451d161ca437383ac829305240d081e708da14ac8b58209086e10e402e8416841314ac0d081e708da0f7c0fe85c88293505c00781a103ce11b402b852b07be45ac0a484171c12110c10f805d064e0c2413841fd8b42110a0f3c1a107d611c431c8635282e002c00680bf27ed076e86d90df0c1a43720a4c52b0c4101ce0d083e907d645ac0cf814903420fa41ef83eb07ce45ac0f3916b03420fac1f48073033e0f7c1f381da829330241c6814883cf067c12d863f067e076e0fe93a6838f044417441a1802617320c6cf131ee6031475941899e063d740628e9c81cb181c1e2806d0e11024e01180690dce024c881823d200d01a652183171a5601a465e40938dce4372047c48f07790236127801a80b341cc020c46308d500de57882a0806b1b2c0b5830c80630d640a5402b981a052a003c357029500060008e871cf23984003802b04463a0c373821d1cb238642ce8091038e45ac73e402b802639e40008e871c861474003801b00623a0c373802b1d0a165c306860f1d0239fc70c80330c9a1e1439a85330b8500ae0008e871cf200c474186e70036390c0038e61006e39ec12d819f0e521e043e0831b05d600ac72c821705ea118c7388e7f0312078414d80411d1100ae73080371cf6096c018802b03c200d49c5403780023a1c73c80311d061b9c721851d000e398412d819f0e520e843c087c106360bac1778325064639640158607250e078400a938b03b62b52018c0071cc2087c0008e871c86147470c80330c9a1dec8b880310342168401b8e5904b607843208e890e020c2a01ac7011d1100c600d80071cc2087c72c8e4300023a1c28e8e190066193410b84631cfe096c0188e85086e0a9a018c0071cc2087c72c8e19012239e40008e871c861474019864d0ef645c48858bdd0b3e39ec72781f105d60bd412c4007830a3982000ce7900023a0c003821b1c31001e0008e79000e00c4109852f006a023c17b91691ce100d600380011d0600d472c8e611c3200c420c841307ba023410e8e431cf201643c28735006614642cc82f305f216fc73d8e710c1645f412d8e4f033e0784978818c811f00d472c8e6100023a0c70c803107ba08747218e790066146418e84131c02380c26787c70fa620641b880351cb239840008e831c3200c41ee821d1c8639e40198519063a001c1918859194102367308e791c02380c71680d100ba1d3c1788e7a8063001c17580351cb2398410e8e4300b21e0c3a48e190066028404684731c59001e01a8e591cc208747218e7900b21e0c3a487810f82386401980011d060c6c1ee80a1011a39e40008e8300b21e043e080351cb2398410e8e431c760c6c37287850e6a1e0c3a4875f1c3200cc28c865b1c02380c05080070126023c01880e50fce1fb425787f90ea6034423f844529060e44182818d80563a1202cc0351cb2398410e8e431c3200cc00083ab1d0500d600081e7006a08aa020c701046d00d600080411cfa084c01a40418a62010201ac0011d0639e41088e19012200d45a0874522e23b34291948880033984000822301560162000ce611cf2390c0008e59043e085470c40019c8639e41048e19006602440008e7105ea097c06c8e3a8003398472185290002172431b8e888003398473c82091c3202442ca85a11d0a0004727818d1d020f343bd917103e2442c1758c0f1cf5) (ReplayFast.packedGroup 6 0xcdc00d416f82de006a0d9c1b30035054e0a9801a81ef03dc00d406780ce006a136c26d003511966f4801a88c717cc00d42938526006a205c40b00350a3e147801a88b711ec00d43e387c6006a165c2cb00350dd61ba801a88b3260400d445788f2006a228cc07003504ee09d801a889b284c00d444b9a26006a0c8c191003510e67d3801a88674e6400d425d84ba006a0ddc1bb0035096e12d801a885f134c00d424f849e006a214c4ab0035109626a801a88333b6400d4287850e006a20bce250035104e64a801a87ff1bbc00d421b8436006a1fec8ed00350fc661c801a842f085c00d4215842a006a1f7ca9900350fb65f7801a87d717fc00d4205840a006a1ebc3d7003507e60fc801a83eb07d400d43e7a872006a1efc8f900350f662af801a83cf079c00d41e583ca006a1eac739003507160e2801a8333066400d43d39206006a1e8c42900350f3691f801a878b4d3400d43bfa446006a1dbd2bb00350eae5e5801a875321bc00d43a38f86006a1d0ca0900350e76948801a873745e400d416d82da006a1c7d147003505860b0801a82bb057400d438da46a006a1c5c55b00350e1e2ac801a8707158400d43778bc2006a1b6c5b100350d762db801a85030a0400d43598896006a1abc45b00350d56309801a86a7118c00d434d8c2e006a1a2c61900350cfe2b1801a8677157400d43278bc6006a18ec61b00350c1e30e801a84fb006c6d8827d11d9092e0318071092104b600d812d049505260a4801a8083010400d4213a17a084c4a942bd82823f2203dc48500f60efc1838011015109f60518188809f0ae41b6804f04f904c615e827d025e4c5c098411d8e020472186c11f11ed0c2e84190550dce41fa045c08b01690c2602482bf00ed0c1e24383bf048d0c1630584e485d7182c2a540558c16015204ac2eb01290c0e3058be6806b182c01a40e38c16038a17fc60b09b10be6305834c85ef0bac1ec42f38c1611c2178c60b09250b9e305849480730bac01c42e38c1610e2170c60b07510b6630584d0854f182c228421985d60862151c2eb1ae1059e17581668443182c20b41dd8c1608820b7c60b03b90436175810c82a7182c0b7414b82a6052a07bc60b01ed019e305806684db182c136400985d600220f4c2eb03d10a6e171814a83270bac0c9426b85d609aa149c60b05c104b6305812c81e70bac079428f8c160d4a002c005029509fe16c814a84e70ddc0a5427185d612b2131c4d70295097e22c814a84bb182c9c541bb8c1606ea12dc60b1c4d0966a5d814a849f182c1ce424d885e052a120c699029508de1758ef6846b38d40a5421b8c16163210bc60b273d0856305827e84270baca2e42118cb2052a102c60b071507ee7b8814a83f3182ca5741f7a8ae052a0fac60b03f5079e30593b283cb182c27c41c58c164e120ccc60b1b790636183814a831348ac0a5417fa332052a0bac2eb105105c68e6814a82db182c1e841618c1645020aec60b2459055e17586068293182c300413784c6052a08ec60b0619042e17582e681ff0bac11b40fd86aa052a036c2eb00d903965da90c0808701f402140df82da010a06dc33b0045036607a8103050a4fa415040d7a0d239bc1e990788197347469383171ca634aa064c1f7029502fe0b080b4812b11940f2403785d600da045c0c90c12022c0ba809501223aea045cf33018a3b52039c11d01d9017e29585250481009e187817e802711b41ae82ff09ea1032008c011029206841f483df07d60f9c8b5822d0456004c013825b00be4594005800d029e02ec9b68443278216940f0808b02361a5c639405f8026009c2384013802613cc27881a1011611c48b58149045a096c277822b00220fac1f3814f26da017c21b809701760174170916f00f21a8202fc05f22d60524116825b0022053c0d083eb07ce4db4238822b07d20f7c2218137017e01b4181870100e6063205fc3df0886053c116825b07d60f9c06b80cb060e02fa06bc22d04b64db425292b10dfa05bc04c83fd01270824011408ba2d60524115815d045a00440d083df07d60f9c013825b08e24594005800d001e053c05d820526da1134137829d060d017e02f916b029214bc1158027002206841ef85a503f211c48b289390885017e8b581490a5e08ac43180d70caa194c297802722d60524116825b002206841ef83eb07ce0c1c04583570126017c25240d7815e0812049d16b029208ac297809301ca02be0069164812745ac0a4822b02ba14bc0d083e907be0fac1f381f7071e129480f83b703c1022e8b581490a5e009c116825b002206841f483e7053a0c341cb867680bf0d740e283ff00be12ec0ce4073802600440a481a107d20f7c1f583e722d6022c039801b012602bc03680d906ba035a06cc1df029d02be00d82eb01ae0d74380825d0d4603647d780af04b50366287860d1fae3ecc7df86e70c9e19aa06bcfd50c1a3f648e480b681270c341f8829d1faa3f6c14986e70d96029c69340738116004c008814900e606841f483eb07ce45ac183814b0126036406b80db06ba05bc1768fb481b721cc169825b08ad036600d8fc91f8a39141ae860d0d461a447e38fa90d9e472412d81bd07a9024e18682191f91022e28a80930022022c0a4916b0456025c05d800b22ca13c4102805d060d024e00984710026022c12d80110292)) (q (ReplayFast.packedGroup 6 0xb3a007c0b9001e00cc04c83cb07b61b1401180b7025a0abc1e980cd1a1e341400c82dd05a628f465b84af01de0ca49b880630516092a00cc3d31a0a06cc1a9812d00321f243e780c310a20f342ea841f02fe32dc9718ae680332d8c22f8019288e0dc45cd8cb7063e2b9c080841f042206340a28273073204dc18184f502e62272066c3a1104a207c3e9885106e2227c1e640b7855e33e41d08085104a1f4c0119447173632c457082d305aa2d7415d8a3681331ae41e5408d87ba1322019c00f07960f6c36286c7055e0dcc081835306261054254926d1032206c40e82552342026415080b7062202340198ad6816f0dcc25486a3059a033407a409982060abc0a38311011a00cc08a80ef01ea0b4c3fd823b068d00ce1b983530d46018c038806f00660d1c04f80c50516092c054840f06c902361b982af021e241c03780f505a60d1a019c7e507ba4a4c3368422801f02e40078099006601d414b8075011a0724067408da9be01d437d848321d604b41b980e5220a0d1c08183831f1a0c4c20a866c806702e4076808d1f8200cc7ed408d855e02e4007809901da02340bd81e5043e058428a80f9002202dc089819f037a05943bd883722e2015c019903721de402c754836b220e3ddc2d08437088d03e605c804121fa00cc85e40b7816e07540d082c4816f068418682c480670abc05c800f013203b4046817b043e0584288804100663e8c7688fd1012200447e580b7022603e419f839316c1044e091811306920c9417940b783aa06f401180b71f2e01741178fc88227048c0e382e9093211ba019c2af0172003c04c80ed011a05ec10f81610a2201040198f1100223c2c01d85f70f061f7c0d082b1073d00ce05c80ed001e0264046817b043e010401982610f061f7c089902f0342023405c800f013203b40bd821f008240bc008902d055e058428882ad073d044e01982610f0a204c3c187df0e921e043e0877b22e20abc05c800f013203b4046817b043e0584048820b02260bbc187917108be067c0de8187079a0a941618f3500ba3fea0c3c04110aa464426f81028227144402082af03e20bc40f5831509d2101c2cf852b068a117c4278857033e07540de87e50fa610741b88187045e044a0b0c041220243047e98e131c2a3c4c8188161060e1b8c0198011109a215c13090e90fa61e043c187c10e92082c20887c705f60c54261837082f703948828fd50082099400890eb0bee1e0c3ef8f8d21d611f4487833f090207545b0408d817202341854161808243ca046c0b9001e023404c80ed02c241a47d885f70f061e143ef88131f6241a40209073034200ec82a90830dc641e4288890f073e048c46181c3007a3fba0b0c00f011a03b405c9079210641a47378d9b1f6206c422a8f84811b14ac00883b7011903b600780ed20f202e4076916b02c214b405580f7039e16546cd905521063bc480b906901223e14450890f06261f5c18786aa82c303b41854123823e0fd40e340f984ae0cfc5ae4099817216a4185809901db072422f40998172003c2d4830b01da117c2d4822b01f203941aa826500220c2c0cf81d50a261b9c04c8299071d03b62d480e506aa0684132400f8172003c2d480ec801f003c05c80ed820a0c2a007c0570aae003c1878373020602fe1908859002f207c4288306801f079429081f90b46031c28184b7051209bc007817b002e048c03a8161044207d417c80ed00ba518435d811b00820f9405f80d682c307440eb8224817302e433b40d79ede3f448178231200502e610686bf0d82035c23586b50d8611e421380b903ba08ac15381610a5e0e94008840088f31afc06b846b0d6a1b0c23c80b98172117a23cc6c10d7e07741538011008202f2153c6bf03ba1b04153446b81ae11760ea845e854f0a2c16240d781ae0836281840281af08b48b586bf0d821cc4361820d084e212406b86bf0d820834361845d048d0a2e0d08478847b14a414041a58396117a022c075043e155c046801120d202ac7d88515210214e4778803320aa01142558fef034a00943bd87810f061e1441b87c10fbe204c9738f4d14fe0a9c841831b0342061e1cf86650ad5011603a821f0aae0234022809705e6110c0d083ba808b01d410f9081054609d429c80ab1f623bc401982a7210609843bd883705163fbc0d292e70e96061c7a68045047a02ec07e905e851702ac03a821f0fc60a9c2d182810aae023414582f30886189c235428b80ea087c05585a3012e016c53f87e3017603f40c68281054e0a2c2e9846b88d6008a255c4ab00b607940ce44ab80ea087c9fb81e5272112461bb8490892b479c1e64493a1ba01740254491879a479c1f0448f8a560edc101447f88be411a23dc45f1cd102ce81f80b3209911e61798011077611ba239c3bb05e511c62ea8344864b0eec123411d82560c9494a401b823a006a182c30500350bae175801a80ab015400d4095812a006a05ec0bd003511b627d801a804f009c00d41db83b6006a034c0690035016602c801a86070c0c00d4035806a006a071c0e300350bfe17f801a85f30be400d42f385e6006a178c2f100350196032801a88d7141400d42e785ce006a234c4eb00350b8e171801a858b0b1400d42e185c2006a16cc2d900350a9e153801a882b105400d43c7878e006a110c221003507760ee801a866f) (q (ReplayFast.packedGroup 6 0x1b449fb80d9890e117a069c005077e0c5a032c00510b2206412a8321019e036406e80ed1e1a3c1c1ee82e5069601941c9835101a612141dd806307f503b600280ed01df061421940ed800a033c1ed80dd10b220943ab832101da0b949d282ab01a601f40a3850b06810376077831680fb00140d0805910b220943ab8321090e01ec145804f00c601f40a780d1006200ac051814501ba097a07ac005205241b2077c005013e027406c8859103e214419083dd01da03bc83680050642117c0e580e308960ed412440ef800a0f740018321045a3f3c22f844b033e0a3491b40ed800a0f6c067869110b2207c4288059034203bc116845f079a121c02785d501d903be0d0805901b2033c077845f0396038c23740ef819e03640778005034201641ed869104721af4766802f08de00ac08c814e81df001406781a1090a0f7400183db0d22216440f88510642003c1f140ed82fe053a06cc005019e0f6c3488859103e214440d88010fca0c841c88317073a02341e6800f0baa0f8c0bf8205029d033e002806b062d0286002835302e2484c1ad87fb0bf610dc109406f80420a1202cc1a108e5013e1a4807f0151008607786f10042051c037402181de016407d804f0d2a0f240678365000a03bc0a38021085e028415c404f81de01040a380210de204c40278683096608645fb4059800a03bc37880410342051c01080cf00b20e4c06c82192199036607786f1028e042c01040cf80420d7c98b8147056d0286002840507a1020e8c8885880df0014081832101b100be0d083c905e500a61f186e8804300140108357005e1bc41ed80ef0106068413a814701ca42f4050819f05a2427c01486a305921ecc3de831480530014035806f009d0086002802901de01ac0a68147069e0b9401082aa8053033c3788028819f033c22280ef010603ec34a83c8810703bc0768083069d03b600280ed05ca2dbc0a382aa81db03b416780f5111a464493682da81eb46b40a382b481db03b400240ef800a00bc19682c7065603b61bb813b08b604cc42640cf800a1bc41ed83bb090a00bc067840107f2123c1a990f901ca01fc19b40cf800a121c2ab86f107b6033c19080e588be41ca067c005005e0cac16b834f06ee1b54143884d1c8e0e6c0a382b880df0aac48c82e480b345ac1d284ef0a4a14ac115816d07b602f2017c0050de20d4c0178071034201641c983db1d620e9c873405980b200bc0388107029e0d7c13e82da80b300bc25c80590206083c44382ce80b300143788353005e0684050810700e201bc02c402987b600a2050c075049e0f6c87c406f800a0d4c0cf88f708f501660178071020e1bc400281a106a60f6c7588f8b11ee00140d08353217a0c543df8bfd00b2439c01f896722d643e437a8fd080b300140d08353072a05a47e881cb00b100be002802f08be041c0a783530de20f6c014907301420534242806f069e0b5c04182cb087210dc0c4406f800a02840a686f107b60d4c08384b509b6206c400806f07ba1b5437484630cb6155c088406f800a041c0a7834105ca53ac037827d06f1028600286a30d0601ac1a0834f05821142017c00506a61bc406780a1005e015c1bf8385069e053425a84db1032207c723885105ca0ddc10783a907be49d41c3838b0dba0c62054c0a90022091a050c0a1019f00141a986f107ba01ac36a800f07b6121424380b70da2196c33f86e910ee21fc723919108b2137c16b40a1800a0d3c37883db06a61214243839706f20f9c1724083800a09dc16b8d9106ee1252033c851079900a600283530de20bcc212838d21f5001667f802915c233e40028cb100ce0dcc1d088250fa6020a033c147146d001601480cf06e604b40078ae119f2051c08080fd031209041d08041146e028c40c82bb031a0ff40118e4716ba12dc131806300e20f8434f80c91a0209fc00291fd1c6e107c24683cb02ba019c2004029808233e449a893300460dcc26f88250eae2064061812d015a0cbc1ba8dcf274a04e40148129024e0284078887a819f0dcc187815301da322407680cf029e01040728373061e52b419184190f9a37648d080ef1a86050c1598485001e4244849813f05e60eec9a740ef8d2204041ad87fb21520bcc0d08485086903b61b9830f0306129a072c373061e29bc25383231441033e0678373061e051c58e84a706462b3a067c373061e047439e8c88819b17540bf40b78d9e113c36540998ba60a02035c06b1a360f741e5800f0132428c281806b0b5a4a0c853409980d6346c04c82bf00d628f40a381fe8133040c035c0b707e202dc04c806b10b220640618c1503e502de011806b0132216440c83cb2712105c65d81711a5101ae03580998132008a053c18520fd026619083cb01322bac05380b7245e051c19940b7814e0c841ee881b103e2004428834502761754148823509da0eaa053c32107ba12441d083f1103e21441a285d5046a34a204cc3dd0642516c40f88510132003c1e580b7079a112c09d83d90baa029c11a82850cee051c3ac93bb214d029e2ab832128b6206c40083dd0db62a0c374865b0cca1a942369047213e088c00880a70772426a05bc32128b6207c428881b10020f2c09d80b7054100de01b83ec816f0f143b780b68173126c24f80a900220b6205bcaef02e22b6204cc383060d0066163810d29e6) (ReplayFast.packedGroup 6 0xf7484e8021208500a6004800506a601ac09683dd20b24354010c2ff043a117c0d080110085007e0048227000a002401085d500d6007c0d0848505e6016400a83dd04b2110c051802908be41fc09e814103ca00bc82f80610d2a40ec5d08fee80530014004806b034212141a9812d07ba003c2438019072e01fc36580630cb603443a8875310021f3c37486d519462a2ca858d5280430014004806b06a60f741a2884f10020f1412c802120fe42040f285a102910086002800900d60f741a98345109e20041e28259003e04b40088015004243b4881821f044640d478c8fd9013617dc3bd917103d6124468f4021800a00240358259003e0684242812d08be003c00c82690396085200fc00500120d4c09683dd20e642f487c830f03ca088c12c801f042a43ea00fc009000a0d4c096907307ba43e4788809d0136088c7e8821f205e42f4187859f03e21e545fe8163033e117a00ac009000a04b41ee8321002a0f6c1d0881f07e221442258345003e41cc87c821f044640bc7888fd10b3e026c04e88450da5007e002800907ba0c841d0881f10a20d142ea844b0aae20943ab806b025a0164179828b00c603440518442803b123c250401580120014035869106420f741d0881f07e2214403e40098012051c00280650042005400f834e802b033c00e869100120054010845f05ba00a40328033182a0ae2014c00500ca1b6c1ee8009019e13041a980288067001403286db0012033c260803280430014004801d019e1a44260801500ca117c16b82e505ba00da00ec00500ca008413c82a910b220640618c1504f50026002831700ca040c42c881b10020eac2838005062e0f740818859103e21442258557019e003c03286db10362004374865b0d960f6c05b848509320f342ea83ab104a1d5c00e814f2892028c3fd844100120f5c0c94009800a0c5c032836707a6002200ec317000a033c00a845f0342121c0c2801903aa121405b865b020601941ee86db003a1ba2014c7710eea2004428802907550076041887e802b01bc0818015028e007425484b506c5007600280cf062e003c03286db06421a4426d805b090a007202dc00500ca0c8400a831707ba0fb40d0906d03ca051c2848311004639a400280630642443c1fe881f014621443fd834527223b8200cc1a1090e0a2a00ac005002a033c348801905ba130403288591032207406187e900b612fc06986db0039016e00280cf0d220194031807f024212c41d780e105b6305415b40378db600ce00e88588033019400c80db000a0194155829f096a00da00cc005064211840324015800a040c0328019002a0b9400fc2ab182a458442c40158206033c0328019002a1a5436d8033003e00741d0401f800a0f7403280cf090a130404a401d800a0f74190881b103e200442886e907c61bb200cc019002a00841ad82848033006406780150de6053a00cc103000a0054080814501460d4c067869500ca2344a3484cb0f1600bc07a9073021a0f6a00ac00500ca033c00c801f01f21a44044832100b608b403a80ed0a06085c290852b01de08940f48015001a0074a7280a7028e02047bf828b0a19029e00280cf003e03e4044832100321a4402d822d01da085c077926d1032030c29080a680b70064116807500ca01b40678019044a08840a382a30a4214ac00a800d01020a2c1e7401f800a0194067805b00da03cc1a9801f1fd204fc017401f803201940ba819703ca007a02dc01900ca033c01080cd02b605d40cb819500b6007c277800b002a03b4206827b067a09c2066c0cf01ba1a440328fe51fce295c17782ed1fba3f840b3826b0289006600280650b7a006407d810f051e0f7406682e4821f16f400c80dd019e1a4407d8fed021b14b40e240fb800a033c2de801901ba1a44032806d027e0d4c0178fe881db1a440e24019800a033c07780f90d220224190926d0952207440f91a110a200642d480ab0a5a07140028089064201940368141028e0d1407682df059e53c416340ed846608fc79b4019800a022419080ef24da207c42888250eae20748d0881901861e2c03280ed0006006407d83410db6102c32d87248033019416792a9056a051c00c40fb800a0c841a28307047e06ac22b40f9804209ec19c818106f903be16d834303020d82076c00507ba0a3c172818106810376032802104f603fc1be80cd866a3f9a043c087000901ce002807501dd0196081807300ca140c03780cf0d2216a406685a102fe100c416881f10a2206406180a70aae112a066c00500e620b440f88511032030c032806f019e1a442d48321047a07e403e80a7819e053c0b581df001e034a039c065014e07e4067848500de1a4411e86cf001e01ca03ec0cd068901ce0028859103e214403282810a5607e4067848500de1a4411e86cf00ea16a419082e507aa0d441a283bb079212842ea80a900fa107c03940a7800a01bc03280cf0d2216840bf841f10b2206406180a701a70b941bc92e30555029e032806f019e1a442d0817f014e140c0a7800f080605aa05fc07f08bd029e00280650b52155c05f406580ca034c12780a681a7001403280d310b2207c42888250eae0c84067802101ba0c0413d83dd089641fc1e6855708be0a2c03181bf01a208fc80340dd80ca034c0d08059019e1a4412c92b7029e0c0c242811b0242)))) (q (q (ReplayFast.packedGroup 6 0x6940ec81d5037e3f44879914b213e400c0a082b3001e01343a5402f8006290a012c009000641cc1ed83cb0062415c05986c5004a2da401182d3041100b6002835300ea0d74014c18520d9009e0018aec804b00141ab833f20d5007e07a8eea803b001486690d508363bfa00cc00506a6404c826843b207100360068022802b06fc22f400d800a00240018353065e003400a8019003a007c22f818500ba067c7e190cd21520eb40a8401f800a000c1a9904d20c23eac2108075037100760048005065e0d4c00f801d00ea0d74836401f80ba038c0d28200803b00141a98eeb000a00241a9906107120064056832f0136027407a80ab2026055400e87751b9e04e409380f10e5e1e5c0f8859501ed0076002835301ea02ac809906108361d4c42880d100c60f3c2ab81bb069a08cc7f4401980120014056832f06a604ac60a94b70eea027c3a9885101a2018c00c83cf0996418407a8557037602ac20d834d1fd208cc8094019800a0d4c02e8201219a155c20d8306802b00140068353015a3d1c7b0845f030a067c00a8f2702a21dec3c088370ebe00640074015800a0d4c7a380e3034a05da007c00506a63d1c0c28014801b002400280ad065e0d4c0978391032245ac007800d1eb2042c00a400d80120014056839103220cbc097801d001a02ec0059416801b0034a0b401d800a000c8b58353045a08ac182805d012e067c7e190a91dfe435405d809d11460f0c3c082f7022d003e0028009015a0e440c8916b065e003c60a877510a20074265805d003e08ac17b849f02cd007e0028353215216a410f852b204e0bd4844815f003e1404233849f0389007e002835308e2074a00ec005015a0d4c0078c150eea1d4c0688391032245ac7a38f2708be067c4b2877b0f0220dc3af801980120014097832f015a0d4c7ac806d04ea30543ba875301a21e743b987e9025652dc04e8f1f034e10fc21e80870baa0ebc0749423031610a2007c005015a0e440c8916b001e0056002800306a63d1c22f8f271ea6005418d82e1037e1efc7b38c351e65003e0028009025e0cbc05683910322003c1018293074a017402f4015800a000c1a98f531e8e3c9c719831b08be00b43df819f23d5003e0028353048a00140a783530e02415c7ac826308be02ec03c83b0800f00141a98171000e3d6413180bb00a20f2c25f814e80070024002812d07ba00540018019001e155c29081f9076e16542d1801d003e41341f783072042088c0f6884f1f761e54133808c803f00141908359078e324a00ec00507ba0054001800f03f2168c29083b7003200741ac83c708a50076826826d0b4d003e004800500320f7400a800303ca04b40078041217a413410f801d085650cc81085a71fea006c11790a8803b00140048015003201041ee8003217a0f6c03583910a5602347cc80ec801f001400c83dd002a000c035800f06ae0c841ac8485003a324a007c009000a003c00c83dd002a000c0969093209a42dc10f822320423be47dd8091035e00943bd917103d607bc1e2859f00ce21f200cc009000a0f7400a800300320edc02c82f30886028c03581a1090a1114096801f0516018c00780b70cb6034496583fe803f002400283dd002a000c00c82810342168c222806b0aae121c1f78409096e0c7c0134019800a0f7400a80030a4214a403581a1090a003c05b4015800a0024187801f07b601ac3488015025a0f741a9814f001e006418f8369096e032401486bd03f2427482181a109c2117a014c005001201ac00783530d2204b41ee8035042e427482180218066117a00cc005001201ac00a814f001e0c3c00f83db06a61a4409683dd0032006c0108029005e117c02e819f006643d423490f1006e4ad40d281bf00fe3f3c7c4900106761daa01bc00506a60f74090876d1d5500ce02c81a1009d00be0048005002a053c1a9806b07b61a4409683dd20da0164090828a805300140048021061e007c1ed8019000e006c035835307ba155c35e830710aa215c8c887d307420dc4715800506a6067c243857f03420e9483690f521ee438c136805d01c60b8428d8e4920023da49788fce80430014004801f061e0f6c00c801b06a601ac09683dd0042155c0fc8521060e168c42a80c723220e84013819f090e0684014805d05c203540454029800a0e9483083931a1d009e002800907ba0d4c00c80210aae0c1c42b87d306e221548c883a1000e38aa010c00500d600540a7800f006a08f429485a322d2031a00cc005001201ac00a814f001e1a4409684b70192006410b81f9006900660048005002a053c1a9806b025a0f7482c90d508be01640908018803f007c004800500d61a4400a812d07ba0d4c0a784c1001e487c12d907f21f2117c1708018803f0014004830f00d6003c00f8005001200541ee829d01ce43740fb8098803f0014004801f06a601ac00a83dd05ce480c26686d51a3e2dc45778557026a2154183401f829e0056002800900d6007c1ed83dd06a6005418783c510fa220442887d3068a0dbc2ea831f1b690056002800906a6008428181e500d6007c1ed8691002a04b401881fb049a085c0f3852b0a42009c15780b7016606842424027801e41147be903d08fa343a010c005001201ac00f83db0d2204b41ee8003004e00c40fd815904c600a41b4800f001200141a9806b025a) (ReplayFast.packedGroup 6 0xac022910c8007000c1044009814a002202bc0030a99001600284490011014e001841280a311dc002404f800619c2026c09b0009012e04e800480931044002404786d20022022c2b30011010e001831a8073000c6a5403786da0012018c0031bc900ae0018cbc8043000c53e40178006342a009c00316550046002800d0022007400080130f4241e40f28147002e00840b780310b424202010c16d0089005e002800d0022004c3d081e50b52000483c801d0776005c0b780f70042011200bc5a103fa05043844013800a0024001800d0022007400083bb088a117c027801321d23c4c20d90ff060e0794111821f10aa215c01091910fa600ac42c803115123284050950b1aa1004e0018009000a0eec000800d08be013c008801d006e202c01c8017008608dc1b4818d04c64d9c0ea828b01be0a6c0094043800a011c86e4017800600dc00683bb0002007401c80430456117c027813f028201241fa804b0312005a025c0ff224205b42214049800a000c004801d001a117c0a0831f006e0eec0008039008608ac14584930946012415783710f921f44723919110b237f4a5a8df8809300041dd81e104ba110a021c0050006004422f804f088a06940da81c9051602a49b3837b22ba032c07e4039800a003422f83bb0002013c008801d014200e41458c1b06f64d9a01cc009000a0034008880b08be0eec000804f003a0fd40ea81cb26ce0da401c85fd0042010c023cf0508364342021c00d027e1c0c86b403983b6050422140378012117c1dd8001009e00742d481e50446087c010802b0a7200c405081fb00660c8c38280b9037e00dc15e8294806f000c00485150646067c0b28785102615ac01b8d5114a20afca6040378012000ca618d1c8067000c0048ca1145600e46304031800a00240018033194228ac6548859096a063c4128c610fa600dc1b882af057e00c465240378012000c01b4033800a00240018377152e37f442c83eb104a35643e9803306e200de11b814a8067002400182af057e37fc018c485251900ae00280030012003400e8445068a213442a88571c8e46443e9885915123284a858d51014237f419883a301fa437a010c00500060024006801d088a175410a834523fa215442b91910fa621646a88a892a16328200ec001001a0eec01583db006200840f2801d0012000c018907920aa053c01983490152018c08f92fd208e3fbc1b481a915522e7c1ba8b5080430014006802b07b600c400880010f4200840a74031800a01d41ae93d6805701cc000800d077600ac145814f0d220482015c003001a0eec00083cb029e00cc1a480a907824cd40bc847e803b117c027814e802f01a40114001802e036400b81050012000c01880170056000400683e91e160fdc71083f3003a01cc02b83bb088a3bd41b48f05028204fc75f84a50a8a011c33f821b1da2147c0d69205122201dc3c084af057e1f0401a8dff17ee0c6a018c003001200341fb8017005600047108073003a051c050845f01c6067c24381d703823b4477a8ed70612094a00bc009001a0fcc00e800107763b9477883db07961b149a78ee3027e0da47734001803a00341f485570776111401b80010606010c2d480170061010e00280250f4100c6002800303f2168c012814110b210c46504001800a00dc000800d07d20eec7a2841b00623d2201bc005000200341f483f7077600ac01b8f65083600c40254037800a0024006801d0056015c1f48557088a117c24381d7028e151c01a84630b52106c9b383690282434201ac0031a390006002801d001a0fcc1f483f70776028c062800100561e94018c1fd03f100ae1e584870765000600493f7092e0f6c1e586c5269e000409f83691cc90076001800d07d20fdc2228073003a00ac01883cb0d7a1a8c22f8035018a39b473386711c7100d6006803107961b1435e83f707d20fcc2228073003a00ac22f814f006a0c0c171831f0d6e155c092805301d600dc18385a922a608a201bc0050006213442a80c3232204e442c8b32806b000c3518f451e9619c478e4031801a11141fb83e900e60074015803108be39ba018c00500060024006814f00621224245844507ee0fa4039801d0056026c1f9855708be4fdc3d08221060616a4055825b21020c1c80b84bf10ae066c55a87d31fde262c1b84031800a00341f4844507ee01cc00e802b03ea117c3d0402b800600142ab819f090e0f2c39183a1103e214418385a908361e843d281c1039a053c7fe8fcb020e44da00ec00d07ee111400e802b001a0fa41e586bd08be000c3518ee91dde19c4760402b88be3bc200ec003000a155c24383cb0e462c647788e2111a2113423181c1039a0db476b817d1da10036002835300563c4404f801d034e0014004800d06a600ac788809d20e603940a0914b21b207240ea81d7037a3f4475890f3200601243a58329085900ae006801d0776069c012c13d07b60f2c242934e801b00340a7401d803a00360068147004d0076001800d15da003e00280090006003c1a9801d07b608dc85e90d90a0e03fc03880231a3a09f4695401d8012000c0078d1d148600e40388cbd10220ff2007c003000a00b41a9802508be003c01881fb0056087c00e80b500e2290a00ec00303aa06fc1d38e3701260072007c00500120d4c012845f005a0f6c01780711d62)) (q (ReplayFast.packedGroup 4 0x8ac788804b0c9a1dec3c088370f82010c22f819f004a04240578156804b43ec05e92e725a6287c7b7400b802a0004179801d0022006400f821f0a560edc87d845f00a6067c382916512e6002c50f80b9292a035a00ac00105e600740088019003e3f4485e8e111c1e439c28f803b004e16a410f8f11205e0134024803d0f2a1efc020877b106e010c847895305fa0bec01487c72006213400a8024808319347e8403d804e140c00082f3003a004400c801f1fa2439c01d8bfd04c2100c87e402985fa0bec3e385f7109a1dec5038344804f00041798050804b3ac4124855701aa0c7480181a31d51007e0cc916b00a1005e115805505d60ef2002c001004600d40138005002d006600f8001003a0bcc83983cb0d463bac0258029007a089400c916b20c23e047668024807b000400e90730796121435180110b4602ac0fc823d05023eac83580b70a561b4c124878503c6204c01e8fe88053000400e82f320e60f2c35183db0d22071410b852b20e241840278f80803f000400e82f3003d00960279070803f08b48b5801e80230004008401d810a090c018401180ea094402082f3005100060398001002200741dd83db0796121409f934e800300741dd8001004a0042000c001077600740a2849d015204040758147001a11140318035005e) (q (ReplayFast.packedGroup 3 0x4400a800308be3abc01f807b03aa0a0c26e400380160f6c1e586910032000400e80050d7e0e0422f86df05a6008c01a802f0056000c0044005800a002c1ed83cb0d22121400082f30032004422f848700f6023c05b81e1033a0d6c10b801705c5005600583cb00020bcc00c801501b2092200ac01500160f2c00082f3090a06dc1ed86910032007400f814f08be06fc71b805502fe0b8c019831f00ba008405883271ed5008600e80310042002401c401f817e006200ac00b00020bcc00c838108ba0922005c00b002a004400c800105e6007c00e802504560bcc0ae80bd0382117a012c2f321f200dc7e890bd2006) (ReplayFast.packedGroup 2 0x8c0018147000206840074003800211d40d0800d005a053c06080571e8e3d4c7b7845f07b60f2c16e8f51008e3d6400d8207064e004c01884b108ca16e400380388003000400c82f3000645ac00280e30491001600c81a50007002c1ed83cb0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34340 : (runProg 6 (evenMask 217) (s34340,get4 s34340 0) p34340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h78 h80 h87 h90 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u74 := (R u110 (R u80 (R u78 Z710 78) 80) 110)
  have u70 := (R u110 (R u80 (R u78 Z712 78) 80) 110)
  have u94 := (R u110 (R u80 (R u78 Z713 78) 80) 110)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,Z7553,(R u1 Z3 1)⟩,⟨(R Z1091 u87 87),(R (R Z4953 u26 26) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1888,(R Z5475 u106 106),Z1888,Z1888⟩,⟨(R Z2835 u87 87),Z5989,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z188 u72 72),Z3879,(R (R Z7686 u24 24) u64 64),(R Z188 u72 72)⟩,⟨Z1371,(R Z5044 u106 106),Z1371,Z1371⟩,⟨(R Z2177 u46 46),(R (R Z5551 u87 87) u102 102),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u43 Z3002 43),Z6843,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z7848 u64 64),(R u107 Z557 107)⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨(R u113 Z2515 113),(R (R (R Z5631 u26 26) u90 90) u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3246,(R Z7011 u70 70),Z3246,Z3246⟩⟩,⟨⟨Z941,(R Z4548 u126 126),Z941,Z941⟩,⟨Z1669,(R Z5376 u106 106),Z1669,Z1669⟩,⟨Z2670,(R Z5752 u126 126),Z2670,Z2670⟩,⟨Z3493,(R (R Z7232 u24 24) u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7599 u94 94),(R u65 Z30 65)⟩,⟨Z1128,(R (R Z4971 u87 87) u102 102),Z1128,Z1128⟩,⟨(R Z1967 u46 46),(R Z5495 u106 106),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2869,(R (R Z6730 u64 64) u70 70),Z2869,Z2869⟩⟩,⟨⟨(R Z272 u14 14),Z4088,(R Z7762 u64 64),(R Z272 u14 14)⟩,⟨Z1400,Z5198,Z1400,Z1400⟩,⟨(R u107 Z2239 107),(R (R (R Z5579 u87 87) u112 112) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3047,(R Z6862 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4423 u26 26) u90 90),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1573,(R Z5289 u102 102),Z1573,Z1573⟩,⟨(R u113 Z2549 113),(R (R Z5647 u26 26) u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,Z7068,Z3317,Z3317⟩⟩,⟨⟨Z991,Z4612,Z991,Z991⟩,⟨Z1756,(R Z5411 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2708 113),(R Z5780 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3553,Z7419,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R Z7647 u24 24),(R u65 Z71 65)⟩,⟨Z1168,(R (R Z4988 u26 26) u90 90),Z1168,Z1168⟩,⟨(R Z2047 u111 111),(R (R (R Z5511 u26 26) u87 87) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2887,(R Z6781 u24 24),Z2887,Z2887⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4207,(R (R Z7790 u64 64) u94 94),(R (R Z350 u72 72) u87 87)⟩,⟨Z1433,Z5219,Z1433,Z1433⟩,⟨(R u107 Z2278 107),(R (R Z5598 u26 26) u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3093,(R (R (R Z6905 u24 24) u70 70) u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4449 u26 26) u90 90) u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1589,(R Z5319 u102 102),Z1589,Z1589⟩,⟨(R u49 Z2591 49),(R Z5675 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3357,(R (R Z7109 u24 24) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z1022,(R Z4698 u112 112),Z1022,Z1022⟩,⟨(R u107 Z1827 107),(R Z5430 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2757,(R Z5807 u112 112),Z2757,Z2757⟩,⟨Z3602,(R (R Z7460 u64 64) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R Z7667 u24 24),(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),(R Z5013 u102 102),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2064 8),(R (R Z5530 u87 87) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2952,(R Z6819 u24 24),Z2952,Z2952⟩⟩,⟨⟨Z463,(R (R Z4317 u26 26) u90 90),(R Z7817 u64 64),Z463⟩,⟨(R Z1461 u90 90),(R (R (R Z5239 u26 26) u90 90) u102 102),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5614 u26 26) u90 90),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3121 45),(R Z6967 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z883,(R (R Z4467 u26 26) u90 90),Z883,Z883⟩,⟨(R Z1622 u87 87),(R (R (R Z5346 u26 26) u90 90) u106 106),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2646,Z5722,Z2646,Z2646⟩,⟨Z3418,Z7152,Z3418,Z3418⟩⟩,⟨⟨Z1039,Z4928,Z1039,Z1039⟩,⟨Z1866,(R Z5448 u106 106),Z1866,Z1866⟩,⟨Z2796,(R Z5843 u112 112),Z2796,Z2796⟩,⟨Z3641,(R Z7501 u24 24),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7565 u64 64),(R u1 Z18 1)⟩,⟨Z1100,Z4959,Z1100,Z1100⟩,⟨(R u45 Z1904 45),(R Z5479 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2839 u87 87),(R Z6565 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z193 u72 72),Z3883,Z7706,(R Z193 u72 72)⟩,⟨Z1387,(R (R Z5049 u112 112) u126 126),Z1387,Z1387⟩,⟨(R u43 Z2214 43),(R (R (R Z5561 u87 87) u102 102) u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3011 43),(R Z6847 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z567,(R Z4384 u87 87),Z567,Z567⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),Z5268,(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2520 113),(R (R Z5635 u26 26) u90 90),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7018 u70 70),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z959,(R Z4568 u106 106),Z959,Z959⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5381,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2674,(R Z5761 u102 102),Z2674,Z2674⟩,⟨Z3500,(R Z7279 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,Z7608,(R u1 Z36 1)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4976 u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2017,(R Z5499 u112 112),Z2017,Z2017⟩,⟨Z2873,(R Z6736 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z305 8),Z4108,(R Z7770 u94 94),(R u8 Z305 8)⟩,⟨Z1410,(R Z5206 u126 126),Z1410,Z1410⟩,⟨(R u43 Z2243 43),(R (R Z5586 u87 87) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3074 u64 64),Z6869,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4427 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1577,Z5295,Z1577,Z1577⟩,⟨(R u113 Z2553 113),(R (R Z5651 u26 26) u90 90),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3322,Z7078,Z3322,Z3322⟩⟩,⟨⟨Z998,(R (R Z4632 u102 102) u112 112),Z998,Z998⟩,⟨(R Z1780 u102 102),(R (R (R Z5418 u26 26) u87 87) u90 90),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2734,(R Z5786 u126 126),Z2734,Z2734⟩,⟨Z3575,(R Z7426 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R (R Z7652 u24 24) u94 94),(R u1 Z91 1)⟩,⟨(R Z1173 u24 24),(R Z4994 u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2051,(R (R (R (R Z5515 u26 26) u87 87) u90 90) u106 106),Z2051,Z2051⟩,⟨Z2892,Z6789,Z2892,Z2892⟩⟩,⟨⟨(R u8 Z360 8),(R Z4224 u102 102),(R (R Z7795 u64 64) u94 94),(R u8 Z360 8)⟩,⟨Z1438,(R Z5223 u87 87),Z1438,Z1438⟩,⟨(R u45 Z2309 45),(R (R (R Z5602 u26 26) u90 90) u106 106),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3099,(R (R Z6937 u70 70) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4453 u26 26) u90 90),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1594,(R Z5330 u87 87),Z1594,Z1594⟩,⟨(R u113 Z2605 113),(R Z5688 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3378,(R Z7114 u24 24),Z3378,Z3378⟩⟩,⟨⟨Z1026,Z4712,Z1026,Z1026⟩,⟨Z1843,(R (R Z5434 u26 26) u90 90),Z1843,Z1843⟩,⟨(R (R Z2781 u102 102) u126 126),Z5811,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3614,(R Z7467 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3859,(R (R Z7672 u24 24) u64 64),(R u8 Z148 8)⟩,⟨Z1299,(R Z5019 u126 126),Z1299,Z1299⟩,⟨(R u8 Z2068 8),(R (R Z5536 u87 87) u106 106),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2963,(R Z6823 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4325,(R Z7826 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1465 u90 90),(R (R Z5243 u26 26) u90 90),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u49 Z2495 49),(R (R (R Z5619 u26 26) u90 90) u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6975 u24 24) u70 70),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4480,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1626,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1626,Z1626⟩,⟨Z2651,(R Z5728 u102 102),Z2651,Z2651⟩,⟨Z3437,Z7159,Z3437,Z3437⟩⟩,⟨⟨Z1044,Z4933,Z1044,Z1044⟩,⟨Z1875,(R Z5452 u126 126),Z1875,Z1875⟩,⟨Z2807,(R Z5852 u126 126),Z2807,Z2807⟩,⟨Z3654,(R Z7506 u24 24),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7570 u24 24),(R u65 Z22 65)⟩,⟨Z1104,Z4963,Z1104,Z1104⟩,⟨Z1950,(R (R Z5483 u102 102) u112 112),Z1950,Z1950⟩,⟨Z2846,(R Z6671 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z200 1),Z4054,(R Z7733 u94 94),(R u1 Z200 1)⟩,⟨Z1391,Z5053,Z1391,Z1391⟩,⟨(R u43 Z2222 43),(R (R Z5566 u87 87) u106 106),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3031 107),(R Z6851 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4404 u87 87) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1528,(R Z5275 u126 126),Z1528,Z1528⟩,⟨(R u49 Z2524 49),(R (R (R Z5639 u26 26) u90 90) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3297,(R (R Z7026 u64 64) u70 70),Z3297,Z3297⟩⟩,⟨⟨Z971,(R Z4581 u126 126),Z971,Z971⟩,⟨Z1731,(R (R Z5392 u102 102) u112 112),Z1731,Z1731⟩,⟨Z2679,(R (R Z5766 u102 102) u126 126),Z2679,Z2679⟩,⟨Z3517,(R Z7399 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R Z7626 u64 64),(R u1 Z40 1)⟩,⟨Z1160,(R (R Z4980 u26 26) u90 90),Z1160,Z1160⟩,⟨Z2022,Z5503,Z2022,Z2022⟩,⟨Z2877,Z6741,Z2877,Z2877⟩⟩,⟨⟨(R u8 Z310 8),Z4195,(R Z7777 u94 94),(R u8 Z310 8)⟩,⟨Z1418,Z5210,Z1418,Z1418⟩,⟨(R u43 Z2247 43),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3078 u64 64),(R Z6873 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z736,(R (R Z4436 u26 26) u90 90),Z736,Z736⟩,⟨Z1581,(R Z5304 u112 112),Z1581,Z1581⟩,⟨(R u113 Z2557 113),(R Z5661 u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3326,Z7087,Z3326,Z3326⟩⟩,⟨⟨Z1005,(R Z4648 u102 102),Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R Z5422 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2746,(R (R Z5790 u102 102) u106 106),Z2746,Z2746⟩,⟨Z3581,(R (R Z7433 u24 24) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R (R Z7656 u24 24) u94 94),(R u65 Z115 65)⟩,⟨Z1245,(R Z5000 u126 126),Z1245,Z1245⟩,⟨(R u8 Z2056 8),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2916,Z6798,Z2916,Z2916⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4248 u126 126),(R Z7802 u64 64),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1447,(R (R Z5230 u87 87) u112 112),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3103,(R (R Z6945 u64 64) u70 70),Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4458 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1605,(R (R Z5338 u87 87) u126 126),Z1605,Z1605⟩,⟨(R u113 Z2616 113),(R (R Z5700 u112 112) u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩,⟨⟨Z1030,Z4728,Z1030,Z1030⟩,⟨Z1851,(R (R Z5439 u26 26) u90 90),Z1851,Z1851⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z5820 u102 102),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨Z3618,(R Z7478 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3864,(R Z7676 u24 24),(R u8 Z159 8)⟩,⟨(R Z1305 u90 90),(R Z5032 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R Z5541 u87 87),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨(R Z2972 u26 26),Z6829,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4338 u102 102),Z7833,(R u43 Z530 43)⟩,⟨Z1469,Z5247,Z1469,Z1469⟩,⟨(R u113 Z2507 113),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,(R (R (R Z6981 u24 24) u64 64) u70 70),Z3211,Z3211⟩⟩,⟨⟨Z925,(R Z4508 u126 126),Z925,Z925⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5358 u112 112),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2662,(R Z5742 u106 106),Z2662,Z2662⟩,⟨Z3462,Z7164,Z3462,Z3462⟩⟩,⟨⟨Z1067,(R Z4938 u87 87),Z1067,Z1067⟩,⟨Z1879,(R Z5458 u106 106),Z1879,Z1879⟩,⟨Z2813,(R (R Z5858 u106 106) u126 126),Z2813,Z2813⟩,⟨Z3679,Z7525,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,Z7584,(R u65 Z26 65)⟩,⟨Z1114,(R Z4967 u87 87),Z1114,Z1114⟩,⟨Z1959,(R Z5487 u102 102),Z1959,Z1959⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6721 u70 70),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z244 u70 70) u77 77) u101 101),(R (R Z4070 u26 26) u90 90),Z7746,(R (R (R Z244 u70 70) u77 77) u101 101)⟩,⟨Z1395,(R Z5194 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2228 107),(R (R (R Z5575 u87 87) u106 106) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z6857,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4416 u87 87) u126 126),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1543 u14 14),Z5281,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u49 Z2529 49),(R (R (R Z5643 u26 26) u90 90) u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3313 u112 112) u126 126),(R (R Z7035 u64 64) u70 70),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4589 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1748,(R (R Z5406 u106 106) u126 126),Z1748,Z1748⟩,⟨(R u49 Z2686 49),(R (R Z5774 u106 106) u112 112),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3525,(R Z7411 u24 24),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7637 u24 24),(R u1 Z44 1)⟩,⟨Z1164,(R (R Z4984 u26 26) u90 90),Z1164,Z1164⟩,⟨Z2041,Z5507,Z2041,Z2041⟩,⟨Z2882,(R (R Z6752 u24 24) u74 74),Z2882,Z2882⟩⟩,⟨⟨Z344,(R (R Z4203 u26 26) u90 90),(R Z7783 u94 94),Z344⟩,⟨Z1423,Z5215,Z1423,Z1423⟩,⟨(R u43 Z2251 43),(R (R Z5594 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3085,(R Z6888 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4444 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1585,Z5311,Z1585,Z1585⟩,⟨(R u49 Z2576 49),(R Z5667 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3337,Z7101,Z3337,Z3337⟩⟩,⟨⟨Z1018,(R (R Z4688 u106 106) u126 126),Z1018,Z1018⟩,⟨Z1807,(R (R Z5426 u87 87) u112 112),Z1807,Z1807⟩,⟨Z2751,(R Z5795 u102 102),Z2751,Z2751⟩,⟨Z3591,(R Z7452 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R Z7663 u24 24),(R u65 Z125 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5007 u112 112),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2060,(R (R Z5524 u87 87) u102 102),Z2060,Z2060⟩,⟨(R (R Z2942 u105 105) u125 125),Z6808,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u1 Z414 1),Z4268,(R Z7807 u64 64),(R u1 Z414 1)⟩,⟨Z1457,(R (R Z5235 u26 26) u90 90),Z1457,Z1457⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z5610 u26 26) u90 90),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u45 Z3113 45),(R (R Z6959 u24 24) u70 70),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4463 u26 26) u90 90) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1614,(R (R Z5342 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2633,(R Z5707 u126 126),Z2633,Z2633⟩,⟨Z3412,Z7146,Z3412,Z3412⟩⟩,⟨⟨Z1034,(R (R Z4924 u26 26) u90 90),Z1034,Z1034⟩,⟨Z1859,Z5443,Z1859,Z1859⟩,⟨Z2790,(R (R Z5831 u102 102) u112 112),Z2790,Z2790⟩,⟨Z3633,(R Z7487 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,Z3874,(R (R Z7681 u24 24) u64 64),Z175⟩,⟨Z1362,(R Z5037 u112 112),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5546 u87 87) u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2996 u90 90) u106 106),(R Z6839 u94 94),(R (R Z2996 u90 90) u106 106),(R (R Z2996 u90 90) u106 106)⟩⟩,⟨⟨(R u107 Z547 107),Z4367,(R Z7839 u64 64),(R u107 Z547 107)⟩,⟨Z1473,(R Z5253 u112 112),Z1473,Z1473⟩,⟨(R u113 Z2511 113),(R (R (R (R Z5627 u26 26) u90 90) u102 102) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3236 u64 64),(R (R Z7003 u70 70) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z932,(R Z4524 u102 102),Z932,Z932⟩,⟨(R u80 Z1659 80),Z5363,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2666,(R Z5746 u112 112),Z2666,Z2666⟩,⟨Z3467,(R (R Z7215 u24 24) u74 74),Z3467,Z3467⟩⟩,⟨⟨Z1078,(R Z4947 u112 112),Z1078,Z1078⟩,⟨Z1884,(R Z5462 u126 126),Z1884,Z1884⟩,⟨Z2821,(R (R Z5866 u112 112) u126 126),Z2821,Z2821⟩,⟨Z3686,(R (R Z7538 u64 64) u94 94),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3712,(R Z7556 u64 64),(R u1 Z8 1)⟩,⟨Z1093,Z4954,Z1093,Z1093⟩,⟨Z1889,(R Z5476 u112 112),Z1889,Z1889⟩,⟨(R Z2836 u87 87),Z5991,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z189 u72 72),Z3880,(R (R Z7687 u24 24) u64 64),(R Z189 u72 72)⟩,⟨Z1383,(R Z5046 u106 106),Z1383,Z1383⟩,⟨(R Z2178 u46 46),(R (R Z5554 u87 87) u112 112),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u43 Z3005 43),Z6844,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4376 u87 87),(R Z7850 u64 64),(R u107 Z558 107)⟩,⟨Z1503,(R Z5260 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2516 113),(R (R (R Z5632 u26 26) u90 90) u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3255,(R Z7012 u70 70),Z3255,Z3255⟩⟩,⟨⟨Z954,Z4552,Z954,Z954⟩,⟨(R u80 Z1670 80),(R Z5377 u112 112),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2671,(R Z5753 u102 102),Z2671,Z2671⟩,⟨Z3495,(R (R Z7234 u24 24) u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7601 u94 94),(R u65 Z32 65)⟩,⟨Z1134,(R (R Z4973 u87 87) u106 106),Z1134,Z1134⟩,⟨(R Z1969 u46 46),(R Z5496 u106 106),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2870,(R Z6731 u74 74),Z2870,Z2870⟩⟩,⟨⟨Z300,(R Z4092 u102 102),(R Z7765 u64 64),Z300⟩,⟨Z1401,Z5199,Z1401,Z1401⟩,⟨(R u107 Z2240 107),(R (R Z5580 u87 87) u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3052,Z6863,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4424 u26 26) u90 90),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1574,(R (R Z5290 u102 102) u126 126),Z1574,Z1574⟩,⟨(R u113 Z2550 113),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨Z992,(R Z4616 u126 126),Z992,Z992⟩,⟨Z1773,(R Z5415 u126 126),Z1773,Z1773⟩,⟨(R u113 Z2714 113),(R (R Z5781 u112 112) u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3557,(R Z7422 u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3816,(R Z7648 u24 24),(R (R Z87 u70 70) u74 74)⟩,⟨(R Z1169 u24 24),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R (R Z5512 u26 26) u87 87) u90 90),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z2888,Z6783,Z2888,Z2888⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4208,(R Z7791 u94 94),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1434 u26 26),(R Z5220 u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z5599 u26 26) u90 90),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3094,(R (R (R Z6916 u64 64) u70 70) u74 74),Z3094,Z3094⟩⟩,⟨⟨Z767,(R (R (R Z4450 u26 26) u90 90) u112 112),Z767,Z767⟩,⟨Z1590,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1590,Z1590⟩,⟨(R u113 Z2602 113),(R (R Z5682 u102 102) u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3359,(R Z7110 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z1023,(R Z4700 u112 112),Z1023,Z1023⟩,⟨(R u107 Z1828 107),(R (R Z5431 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2759,(R Z5808 u112 112),Z2759,Z2759⟩,⟨Z3603,Z7462,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z141,Z3848,(R Z7668 u24 24),Z141⟩,⟨Z1292,(R Z5015 u106 106),Z1292,Z1292⟩,⟨(R u8 Z2065 8),(R Z5531 u87 87),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2957,(R (R Z6820 u24 24) u94 94),Z2957,Z2957⟩⟩,⟨⟨Z474,(R (R Z4319 u26 26) u90 90),Z7819,Z474⟩,⟨(R Z1462 u90 90),(R (R Z5240 u26 26) u90 90),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u49 Z2490 49),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3165,(R (R Z6972 u24 24) u70 70),Z3165,Z3165⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4468 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1623 u87 87),(R (R (R Z5347 u26 26) u90 90) u112 112),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2647,(R Z5723 u126 126),Z2647,Z2647⟩,⟨Z3432,Z7155,Z3432,Z3432⟩⟩,⟨⟨Z1040,(R Z4929 u102 102),Z1040,Z1040⟩,⟨Z1867,(R Z5449 u112 112),Z1867,Z1867⟩,⟨Z2797,(R Z5844 u112 112),Z2797,Z2797⟩,⟨Z3644,(R Z7502 u24 24),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7566 u64 64),(R u65 Z19 65)⟩,⟨Z1101,(R Z4960 u106 106),Z1101,Z1101⟩,⟨Z1913,Z5480,Z1913,Z1913⟩,⟨Z2840,(R (R Z6597 u64 64) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z194,Z3884,Z7708,Z194⟩,⟨Z1388,(R Z5050 u112 112),Z1388,Z1388⟩,⟨(R u43 Z2216 43),(R (R Z5562 u87 87) u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3016 43),(R Z6848 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z568,(R Z4388 u87 87),Z568,Z568⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),(R Z5271 u106 106),(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2521 113),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3262 u111 111),(R (R Z7021 u64 64) u70 70),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z960,(R Z4572 u112 112),Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5382 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2675,(R (R Z5763 u102 102) u112 112),Z2675,Z2675⟩,⟨Z3501,(R (R Z7282 u64 64) u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R Z7611 u64 64),(R u1 Z37 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z4977 u87 87) u126 126),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2018,(R Z5500 u112 112),Z2018,Z2018⟩,⟨Z2874,Z6737,Z2874,Z2874⟩⟩,⟨⟨(R u8 Z306 8),(R Z4116 u126 126),(R Z7772 u94 94),(R u8 Z306 8)⟩,⟨Z1411,Z5207,Z1411,Z1411⟩,⟨(R u43 Z2244 43),(R (R Z5587 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3075 u64 64),Z6870,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4428 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R Z5296 u126 126),Z1578,Z1578⟩,⟨(R u113 Z2554 113),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3323,(R Z7081 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z999,(R Z4636 u102 102),Z999,Z999⟩,⟨(R Z1781 u106 106),(R Z5419 u87 87),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2736,Z5787,Z2736,Z2736⟩,⟨Z3577,(R Z7428 u24 24),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R (R Z7653 u24 24) u94 94),(R u1 Z92 1)⟩,⟨Z1238,(R Z4996 u106 106),Z1238,Z1238⟩,⟨Z2052,(R (R (R (R Z5516 u26 26) u87 87) u90 90) u112 112),Z2052,Z2052⟩,⟨Z2893,(R Z6792 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z366 8),(R Z4232 u106 106),(R (R Z7796 u64 64) u94 94),(R u8 Z366 8)⟩,⟨Z1444,(R Z5224 u87 87),Z1444,Z1444⟩,⟨(R u45 Z2310 45),(R (R (R Z5603 u26 26) u90 90) u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3100,(R Z6938 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4454 u26 26) u90 90),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1599,(R Z5331 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2612 113),(R Z5691 u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3380,(R Z7116 u24 24),Z3380,Z3380⟩⟩,⟨⟨Z1027,(R Z4716 u126 126),Z1027,Z1027⟩,⟨Z1847,(R (R (R Z5435 u26 26) u90 90) u102 102),Z1847,Z1847⟩,⟨(R Z2782 u126 126),Z5815,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3615,(R Z7473 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3860,(R Z7673 u24 24),(R u8 Z152 8)⟩,⟨(R Z1301 u90 90),(R Z5024 u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2069 8),(R (R Z5537 u87 87) u112 112),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2968 u26 26),(R Z6824 u24 24),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z512,Z4326,(R Z7829 u64 64),Z512⟩,⟨Z1466,(R (R Z5244 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u49 Z2499 49),(R (R (R Z5620 u26 26) u90 90) u112 112),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6976 u24 24) u70 70),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4484 u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z5351 u26 26) u90 90),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2652,(R (R Z5730 u102 102) u126 126),Z2652,Z2652⟩,⟨Z3439,Z7160,Z3439,Z3439⟩⟩,⟨⟨Z1063,Z4934,Z1063,Z1063⟩,⟨Z1876,Z5453,Z1876,Z1876⟩,⟨Z2808,(R (R Z5854 u106 106) u112 112),Z2808,Z2808⟩,⟨Z3656,(R Z7507 u24 24),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7572 u24 24),(R u65 Z23 65)⟩,⟨Z1105,(R Z4964 u126 126),Z1105,Z1105⟩,⟨Z1953,(R Z5484 u102 102),Z1953,Z1953⟩,⟨Z2852,(R Z6685 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z201 1),Z4056,(R Z7735 u94 94),(R u1 Z201 1)⟩,⟨Z1392,(R Z5054 u126 126),Z1392,Z1392⟩,⟨(R u43 Z2223 43),(R (R Z5567 u87 87) u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3033 107),(R Z6852 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4408 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1534,Z5276,Z1534,Z1534⟩,⟨(R u49 Z2525 49),(R (R (R Z5640 u26 26) u90 90) u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3299,(R (R Z7030 u64 64) u70 70),Z3299,Z3299⟩⟩,⟨⟨Z982,(R Z4583 u126 126),Z982,Z982⟩,⟨Z1742,(R Z5398 u112 112),Z1742,Z1742⟩,⟨Z2680,(R Z5768 u106 106),Z2680,Z2680⟩,⟨Z3519,Z7403,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z7629 u64 64),(R u1 Z41 1)⟩,⟨Z1161,(R (R Z4981 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2028,(R Z5504 u126 126),Z2028,Z2028⟩,⟨Z2879,Z6742,Z2879,Z2879⟩⟩,⟨⟨Z320,(R Z4200 u87 87),(R Z7778 u94 94),Z320⟩,⟨Z1419,Z5211,Z1419,Z1419⟩,⟨(R u43 Z2248 43),(R (R Z5591 u26 26) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3080,(R Z6877 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4437 u26 26) u90 90) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1582,(R (R Z5305 u112 112) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2558 113),Z5662,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3327,Z7089,Z3327,Z3327⟩⟩,⟨⟨Z1009,(R (R Z4676 u106 106) u112 112),Z1009,Z1009⟩,⟨(R u43 Z1792 43),(R (R Z5423 u87 87) u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2748,(R (R Z5791 u102 102) u112 112),Z2748,Z2748⟩,⟨Z3582,Z7441,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R (R Z7658 u24 24) u94 94),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5001,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2057,(R (R (R Z5520 u26 26) u87 87) u90 90),Z2057,Z2057⟩,⟨(R u113 Z2921 113),Z6800,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4252,Z7803,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1448,(R Z5232 u87 87),Z1448,Z1448⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5607 u26 26) u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3104,(R Z6951 u70 70),Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4460 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1608,(R Z5339 u87 87),Z1608,Z1608⟩,⟨(R u113 Z2617 113),(R Z5701 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3395,(R Z7139 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z1031,(R Z4732 u126 126),Z1031,Z1031⟩,⟨Z1853,(R (R Z5440 u26 26) u90 90),Z1853,Z1853⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z5828 u102 102) u112 112),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,⟨Z3619,(R Z7482 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3866,(R (R Z7677 u24 24) u64 64),(R u8 Z160 8)⟩,⟨Z1306,(R Z5033 u102 102),Z1306,Z1306⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R Z5543 u87 87) u102 102),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R (R Z2993 u106 106) u126 126),Z6831,(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4340 u102 102),(R Z7836 u64 64),(R u43 Z531 43)⟩,⟨Z1470,Z5248,Z1470,Z1470⟩,⟨(R u113 Z2508 113),(R (R Z5624 u26 26) u90 90),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),(R (R Z6991 u64 64) u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z928,Z4512,Z928,Z928⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5360,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨Z2663,(R Z5743 u112 112),Z2663,Z2663⟩,⟨Z3463,(R Z7166 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1068,(R (R Z4939 u26 26) u90 90),Z1068,Z1068⟩,⟨Z1880,(R Z5459 u112 112),Z1880,Z1880⟩,⟨Z2815,(R (R Z5860 u106 106) u126 126),Z2815,Z2815⟩,⟨Z3680,(R Z7530 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R Z7587 u64 64),(R u65 Z27 65)⟩,⟨Z1115,(R Z4968 u87 87),Z1115,Z1115⟩,⟨Z1962,(R Z5489 u112 112),Z1962,Z1962⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6723 u70 70),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4072 u26 26) u90 90),(R Z7753 u64 64),(R u8 Z251 8)⟩,⟨Z1397,(R (R Z5195 u26 26) u90 90),Z1397,Z1397⟩,⟨(R u107 Z2229 107),(R (R Z5576 u87 87) u106 106),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z6858,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4420 u87 87),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5283 u126 126),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u49 Z2530 49),(R (R (R Z5644 u26 26) u90 90) u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3314 u112 112) u126 126),(R (R Z7036 u64 64) u70 70),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z986,(R Z4592 u102 102),Z986,Z986⟩,⟨Z1749,(R Z5408 u112 112),Z1749,Z1749⟩,⟨(R u49 Z2687 49),(R Z5776 u106 106),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3536,(R Z7414 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R (R Z7643 u24 24) u94 94),(R u1 Z45 1)⟩,⟨Z1165,(R (R (R Z4985 u26 26) u90 90) u106 106),Z1165,Z1165⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z5508 u126 126),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z2884,(R Z6754 u74 74),Z2884,Z2884⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4204 u26 26) u90 90),(R Z7784 u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨Z1430,(R Z5216 u106 106),Z1430,Z1430⟩,⟨(R u43 Z2252 43),(R (R Z5595 u26 26) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3087,(R Z6895 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z750,(R (R (R Z4445 u26 26) u90 90) u106 106),Z750,Z750⟩,⟨Z1586,(R Z5312 u126 126),Z1586,Z1586⟩,⟨(R u49 Z2578 49),Z5669,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3339,Z7103,Z3339,Z3339⟩⟩,⟨⟨Z1019,(R Z4690 u106 106),Z1019,Z1019⟩,⟨(R u107 Z1815 107),(R Z5427 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2754,(R Z5797 u112 112),Z2754,Z2754⟩,⟨Z3598,(R Z7455 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R Z7664 u24 24),(R u65 Z126 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5009,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2061,(R (R Z5526 u87 87) u106 106),Z2061,Z2061⟩,⟨Z2946,(R Z6809 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z417 1),Z4280,(R Z7811 u64 64),(R u1 Z417 1)⟩,⟨Z1458,(R (R Z5236 u26 26) u90 90),Z1458,Z1458⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R Z5611 u26 26) u90 90) u106 106),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u45 Z3115 45),(R (R Z6962 u70 70) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,(R (R Z5343 u26 26) u90 90),Z1617,Z1617⟩,⟨Z2639,(R Z5712 u112 112),Z2639,Z2639⟩,⟨Z3413,Z7147,Z3413,Z3413⟩⟩,⟨⟨Z1036,Z4925,Z1036,Z1036⟩,⟨Z1862,Z5445,Z1862,Z1862⟩,⟨Z2791,(R (R Z5833 u102 102) u126 126),Z2791,Z2791⟩,⟨Z3635,(R Z7488 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z177,Z3875,(R Z7682 u24 24),Z177⟩,⟨Z1365,Z5039,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5548 u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),Z6840,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4369 u26 26) u87 87) u90 90),(R Z7841 u64 64),(R u107 Z548 107)⟩,⟨Z1474,Z5255,Z1474,Z1474⟩,⟨(R u113 Z2512 113),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,(R (R Z7005 u70 70) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z933 u90 90),(R Z4532 u106 106),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1660,(R Z5365 u102 102),Z1660,Z1660⟩,⟨Z2667,(R Z5748 u126 126),Z2667,Z2667⟩,⟨Z3488,(R (R Z7226 u64 64) u74 74),Z3488,Z3488⟩⟩,⟨⟨Z1088,Z4949,Z1088,Z1088⟩,⟨Z1885,Z5463,Z1885,Z1885⟩,⟨Z2827,(R Z5867 u112 112),Z2827,Z2827⟩,⟨Z3688,(R Z7545 u64 64),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R Z7560 u64 64),(R u1 Z9 1)⟩,⟨(R Z1094 u87 87),Z4955,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1892 45),Z5477,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2837 u87 87),Z6005,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z190 u72 72),Z3881,(R Z7701 u94 94),(R Z190 u72 72)⟩,⟨Z1384,(R Z5047 u112 112),Z1384,Z1384⟩,⟨(R u43 Z2212 43),(R Z5556 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3007 43),Z6845,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z559,(R Z4379 u87 87),(R Z7851 u64 64),Z559⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z5262 u106 106),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u113 Z2517 113),(R (R (R Z5633 u26 26) u90 90) u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7015 u64 64) u70 70),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z957,Z4556,Z957,Z957⟩,⟨(R u80 Z1671 80),Z5379,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨Z2672,(R Z5756 u112 112),Z2672,Z2672⟩,⟨Z3496,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7604 u64 64) u94 94),(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z4974 u87 87) u112 112),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1996,(R (R Z5497 u106 106) u126 126),Z1996,Z1996⟩,⟨Z2871,Z6734,Z2871,Z2871⟩⟩,⟨⟨(R u8 Z302 8),(R Z4100 u106 106),(R Z7767 u64 64),(R u8 Z302 8)⟩,⟨Z1403,(R Z5203 u112 112),Z1403,Z1403⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z5584 u87 87) u126 126),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3067,Z6866,Z3067,Z3067⟩⟩,⟨⟨(R Z615 u74 74),(R (R Z4425 u26 26) u90 90),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1575,(R Z5291 u102 102),Z1575,Z1575⟩,⟨(R u113 Z2551 113),(R (R Z5649 u26 26) u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3320,Z7074,Z3320,Z3320⟩⟩,⟨⟨Z993,Z4620,Z993,Z993⟩,⟨(R (R Z1778 u102 102) u106 106),Z5416,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R u113 Z2720 113),(R Z5782 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3561,(R Z7424 u24 24),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R Z7650 u24 24),Z88⟩,⟨(R Z1171 u24 24),(R (R Z4990 u26 26) u90 90),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2049,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z2049,Z2049⟩,⟨Z2889,Z6785,Z2889,Z2889⟩⟩,⟨⟨(R u8 Z354 8),Z4212,(R Z7792 u94 94),(R u8 Z354 8)⟩,⟨(R Z1435 u26 26),Z5221,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2306 45),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3096,(R Z6933 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R (R Z4451 u26 26) u90 90) u112 112),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1591,(R Z5328 u87 87),Z1591,Z1591⟩,⟨(R u113 Z2603 113),(R Z5684 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3372,(R Z7111 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z1024,(R (R Z4704 u112 112) u126 126),Z1024,Z1024⟩,⟨Z1837,(R (R Z5432 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2764,(R (R Z5809 u112 112) u126 126),Z2764,Z2764⟩,⟨Z3609,Z7464,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3854,(R Z7669 u24 24),(R u8 Z146 8)⟩,⟨Z1293,(R Z5016 u112 112),Z1293,Z1293⟩,⟨Z2066,(R Z5532 u87 87),Z2066,Z2066⟩,⟨Z2958,(R Z6821 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4321,Z7821,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1463 u90 90),(R (R (R Z5241 u26 26) u90 90) u106 106),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u49 Z2491 49),(R (R Z5616 u26 26) u90 90),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3167,(R (R (R Z6973 u24 24) u70 70) u94 94),Z3167,Z3167⟩⟩,⟨⟨(R Z905 u26 26),Z4472,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1624 u87 87),(R (R Z5348 u26 26) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2649,(R Z5725 u102 102),Z2649,Z2649⟩,⟨Z3433,(R Z7157 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z1041,Z4930,Z1041,Z1041⟩,⟨Z1869,Z5450,Z1869,Z1869⟩,⟨Z2802,(R (R Z5845 u112 112) u126 126),Z2802,Z2802⟩,⟨Z3649,(R (R Z7503 u24 24) u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7568 u24 24),(R u65 Z20 65)⟩,⟨Z1102,(R Z4961 u112 112),Z1102,Z1102⟩,⟨Z1944,(R Z5481 u102 102),Z1944,Z1944⟩,⟨Z2841,(R (R Z6599 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R Z7711 u64 64),(R u1 Z195 1)⟩,⟨Z1389,Z5051,Z1389,Z1389⟩,⟨(R u43 Z2217 43),(R (R Z5563 u87 87) u102 102),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3018 43),(R Z6849 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z579,(R (R Z4392 u87 87) u102 102),Z579,Z579⟩,⟨Z1521,(R Z5272 u112 112),Z1521,Z1521⟩,⟨Z2522,(R (R Z5637 u26 26) u90 90),Z2522,Z2522⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7023 u70 70),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z962,Z4576,Z962,Z962⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5385 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2676,(R Z5764 u102 102),Z2676,Z2676⟩,⟨Z3505,(R (R Z7289 u64 64) u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z7617 u64 64),(R u1 Z38 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4978 u87 87),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2020,(R (R Z5501 u112 112) u126 126),Z2020,Z2020⟩,⟨Z2875,Z6738,Z2875,Z2875⟩⟩,⟨⟨(R u8 Z308 8),Z4120,(R (R Z7775 u64 64) u94 94),(R u8 Z308 8)⟩,⟨Z1412,(R Z5208 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2245 43),(R (R Z5588 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3076,Z6871,Z3076,Z3076⟩⟩,⟨⟨(R Z639 u14 14),(R (R Z4430 u26 26) u90 90),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1579,(R (R Z5298 u106 106) u112 112),Z1579,Z1579⟩,⟨(R u113 Z2555 113),Z5653,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3324,Z7082,Z3324,Z3324⟩⟩,⟨⟨Z1003,(R Z4640 u102 102),Z1003,Z1003⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z5420 u87 87),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2742,(R Z5788 u126 126),Z2742,Z2742⟩,⟨Z3578,(R Z7429 u24 24),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R (R Z7654 u24 24) u94 94),(R u1 Z100 1)⟩,⟨Z1240,(R Z4997 u112 112),Z1240,Z1240⟩,⟨(R u8 Z2053 8),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u49 Z2898 49),(R Z6794 u24 24),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4236 u112 112),Z7797,(R (R u8 Z375 8) u16 16)⟩,⟨Z1445,(R Z5225 u87 87),Z1445,Z1445⟩,⟨(R u45 Z2311 45),(R (R Z5604 u26 26) u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3101,(R Z6940 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4455 u26 26) u90 90),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1601,(R (R Z5335 u87 87) u112 112),Z1601,Z1601⟩,⟨(R u113 Z2613 113),(R (R Z5693 u106 106) u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3382,(R (R Z7117 u24 24) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1028,Z4720,Z1028,Z1028⟩,⟨Z1849,(R (R (R Z5437 u26 26) u90 90) u106 106),Z1849,Z1849⟩,⟨(R Z2783 u102 102),(R (R Z5818 u102 102) u112 112),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3616,Z7474,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z156,Z3861,(R Z7674 u24 24),Z156⟩,⟨(R Z1302 u90 90),Z5028,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,(R Z5539 u87 87),Z2081,Z2081⟩,⟨(R Z2970 u26 26),(R Z6827 u24 24),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u43 Z519 43),Z4327,(R Z7831 u64 64),(R u43 Z519 43)⟩,⟨Z1467,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1467,Z1467⟩,⟨(R u49 Z2505 49),(R (R Z5621 u26 26) u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6978 u24 24) u70 70),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z921,(R Z4492 u106 106),Z921,Z921⟩,⟨(R (R Z1648 u16 16) u64 64),Z5352,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2659,(R Z5733 u112 112),Z2659,Z2659⟩,⟨Z3447,Z7161,Z3447,Z3447⟩⟩,⟨⟨Z1064,(R Z4935 u126 126),Z1064,Z1064⟩,⟨Z1877,Z5455,Z1877,Z1877⟩,⟨Z2809,(R (R (R Z5855 u106 106) u112 112) u126 126),Z2809,Z2809⟩,⟨Z3670,(R Z7508 u24 24),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7574 u24 24),(R u65 Z24 65)⟩,⟨Z1112,Z4965,Z1112,Z1112⟩,⟨Z1955,(R Z5485 u102 102),Z1955,Z1955⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6687 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z4060,(R Z7737 u94 94),(R u1 Z206 1)⟩,⟨Z1393,Z5055,Z1393,Z1393⟩,⟨(R u43 Z2224 43),(R (R Z5570 u87 87) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3035 107),(R (R Z6855 u64 64) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4412 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5277 u102 102),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2526 49),(R (R (R (R Z5641 u26 26) u90 90) u106 106) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3308,(R Z7032 u70 70),Z3308,Z3308⟩⟩,⟨⟨(R Z983 u87 87),(R Z4584 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1744,Z5400,Z1744,Z1744⟩,⟨Z2681,(R Z5769 u112 112),Z2681,Z2681⟩,⟨Z3521,Z7405,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R Z7631 u64 64),(R u1 Z42 1)⟩,⟨Z1162,(R (R Z4982 u26 26) u90 90),Z1162,Z1162⟩,⟨Z2029,Z5505,Z2029,Z2029⟩,⟨Z2880,Z6745,Z2880,Z2880⟩⟩,⟨⟨Z326,(R (R Z4201 u26 26) u90 90),(R (R Z7781 u64 64) u94 94),Z326⟩,⟨Z1420,Z5213,Z1420,Z1420⟩,⟨(R u43 Z2249 43),(R (R (R Z5592 u26 26) u90 90) u106 106),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3082,(R Z6880 u64 64),Z3082,Z3082⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4439 u26 26) u90 90) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1583,(R Z5306 u112 112),Z1583,Z1583⟩,⟨Z2574,(R Z5664 u102 102),Z2574,Z2574⟩,⟨Z3328,(R Z7094 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1016,(R Z4680 u106 106),Z1016,Z1016⟩,⟨(R u43 Z1801 43),(R Z5424 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2749,(R Z5792 u102 102),Z2749,Z2749⟩,⟨Z3583,(R Z7443 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R (R (R Z7659 u24 24) u64 64) u94 94),(R u65 Z117 65)⟩,⟨(R Z1249 u87 87),(R Z5004 u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u8 Z2058 8),(R Z5522 u87 87),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u113 Z2928 113),(R Z6805 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R Z4260 u87 87),Z7804,Z406⟩,⟨Z1449,(R (R Z5233 u87 87) u126 126),Z1449,Z1449⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5608 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R Z6953 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4461 u26 26) u90 90) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1610,(R (R Z5340 u26 26) u90 90),Z1610,Z1610⟩,⟨Z2626,(R Z5705 u126 126),Z2626,Z2626⟩,⟨Z3397,(R Z7141 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z1032,Z4922,Z1032,Z1032⟩,⟨Z1856,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1856,Z1856⟩,⟨Z2787,(R (R Z5829 u102 102) u112 112),Z2787,Z2787⟩,⟨Z3620,(R Z7485 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3868,(R Z7678 u24 24),Z161⟩,⟨Z1360,(R (R Z5034 u102 102) u126 126),Z1360,Z1360⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R Z5544 u87 87),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6833,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4356,Z7837,(R u107 Z542 107)⟩,⟨Z1471,Z5249,Z1471,Z1471⟩,⟨(R u113 Z2509 113),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),(R (R Z7000 u64 64) u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),Z4516,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1656,(R Z5361 u126 126),Z1656,Z1656⟩,⟨Z2664,(R Z5744 u112 112),Z2664,Z2664⟩,⟨Z3464,(R Z7169 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z1076,Z4940,Z1076,Z1076⟩,⟨Z1881,Z5460,Z1881,Z1881⟩,⟨Z2818,(R Z5863 u112 112),Z2818,Z2818⟩,⟨Z3683,(R Z7533 u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7588 u94 94),(R u65 Z28 65)⟩,⟨Z1122,(R Z4969 u87 87),Z1122,Z1122⟩,⟨(R Z1964 u46 46),Z5491,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6725 u70 70),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u8 Z260 8),Z4076,Z7755,(R u8 Z260 8)⟩,⟨Z1398,Z5196,Z1398,Z1398⟩,⟨(R u107 Z2230 107),(R (R Z5577 u87 87) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),Z6859,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z599,(R (R Z4421 u26 26) u90 90),Z599,Z599⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5287 u102 102) u112 112),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u49 Z2531 49),(R (R (R (R Z5645 u26 26) u90 90) u112 112) u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3315 u112 112),(R (R Z7041 u24 24) u74 74),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4600 u106 106),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1754,(R Z5409 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2688 49),(R (R Z5777 u106 106) u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3540,Z7415,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R Z7645 u24 24),(R u65 Z64 65)⟩,⟨Z1166,(R (R (R Z4986 u26 26) u90 90) u112 112),Z1166,Z1166⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R (R Z5509 u26 26) u87 87) u90 90),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z2885,(R Z6756 u74 74),Z2885,Z2885⟩⟩,⟨⟨(R Z348 u72 72),Z4205,(R (R Z7786 u64 64) u94 94),(R Z348 u72 72)⟩,⟨Z1431,(R Z5217 u112 112),Z1431,Z1431⟩,⟨(R u107 Z2276 107),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,(R Z6898 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4447 u26 26) u90 90) u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1587,(R Z5313 u87 87),Z1587,Z1587⟩,⟨(R u49 Z2579 49),(R Z5670 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3351,(R Z7107 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z1020,(R Z4692 u106 106),Z1020,Z1020⟩,⟨(R u107 Z1818 107),(R Z5428 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2755,(R (R Z5802 u106 106) u112 112),Z2755,Z2755⟩,⟨Z3599,(R Z7457 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R Z7665 u24 24),(R u65 Z127 65)⟩,⟨Z1254,(R Z5010 u126 126),Z1254,Z1254⟩,⟨(R u8 Z2062 8),(R (R Z5527 u87 87) u112 112),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2947,Z6811,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z446 65),(R Z4296 u112 112),(R Z7814 u64 64),(R u65 Z446 65)⟩,⟨Z1459,(R (R Z5237 u26 26) u90 90),Z1459,Z1459⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z5612 u26 26) u90 90) u112 112),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u45 Z3117 45),(R Z6963 u70 70),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4465 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1619 u87 87),(R (R (R Z5344 u26 26) u90 90) u102 102),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2640,Z5714,Z2640,Z2640⟩,⟨Z3415,Z7148,Z3415,Z3415⟩⟩,⟨⟨Z1037,Z4926,Z1037,Z1037⟩,⟨Z1863,(R Z5446 u102 102),Z1863,Z1863⟩,⟨Z2792,(R (R Z5835 u102 102) u126 126),Z2792,Z2792⟩,⟨Z3637,(R Z7489 u24 24),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z183,Z3877,(R Z7683 u24 24),Z183⟩,⟨Z1368,(R Z5040 u126 126),Z1368,Z1368⟩,⟨Z2175,(R (R Z5549 u87 87) u126 126),Z2175,Z2175⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z6841,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z7842 u64 64),(R u107 Z551 107)⟩,⟨Z1475,(R Z5256 u126 126),Z1475,Z1475⟩,⟨(R u113 Z2513 113),(R (R (R Z5629 u26 26) u90 90) u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3242,(R (R (R Z7008 u64 64) u70 70) u94 94),Z3242,Z3242⟩⟩,⟨⟨(R Z934 u90 90),Z4540,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u80 Z1661 80),Z5373,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨Z2668,(R Z5750 u126 126),Z2668,Z2668⟩,⟨Z3489,(R (R Z7228 u24 24) u74 74),Z3489,Z3489⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4950 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1886,(R Z5465 u102 102),Z1886,Z1886⟩,⟨Z2830,(R (R Z5868 u112 112) u126 126),Z2830,Z2830⟩,⟨Z3707,(R Z7551 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7563 u64 64),(R u1 Z12 1)⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨(R u45 Z1898 45),Z5478,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2838 u87 87),Z6007,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z192 u72 72),Z3882,(R (R Z7704 u64 64) u94 94),(R Z192 u72 72)⟩,⟨Z1385,(R Z5048 u112 112),Z1385,Z1385⟩,⟨(R u43 Z2213 43),(R (R Z5557 u87 87) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3009 43),Z6846,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z565,(R Z4380 u87 87),(R Z7852 u64 64),Z565⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R Z5263 u112 112),(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2518 113),(R (R Z5634 u26 26) u90 90),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7016 u70 70),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z958,(R Z4560 u102 102),Z958,Z958⟩,⟨(R Z1673 u94 94),(R Z5380 u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2673,Z5758,Z2673,Z2673⟩,⟨Z3498,(R (R Z7261 u74 74) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z7606,Z35⟩,⟨(R Z1143 u94 94),(R Z4975 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2015,(R Z5498 u106 106),Z2015,Z2015⟩,⟨Z2872,Z6735,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z303 8),(R Z4104 u112 112),(R Z7768 u64 64),(R u8 Z303 8)⟩,⟨Z1409,Z5205,Z1409,Z1409⟩,⟨Z2242,(R Z5585 u87 87),Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R Z6868 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4426 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1576,(R Z5293 u112 112),Z1576,Z1576⟩,⟨(R u113 Z2552 113),(R (R (R Z5650 u26 26) u90 90) u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩,⟨⟨Z997,(R (R Z4628 u102 102) u106 106),Z997,Z997⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z5417 u126 126),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z5784 u126 126),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,⟨Z3572,(R (R Z7425 u24 24) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R (R Z7651 u24 24) u64 64),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),Z4991,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2050,(R (R (R Z5514 u26 26) u87 87) u90 90),Z2050,Z2050⟩,⟨Z2891,Z6787,Z2891,Z2891⟩⟩,⟨⟨(R u8 Z357 8),Z4216,(R (R Z7793 u64 64) u94 94),(R u8 Z357 8)⟩,⟨(R Z1437 u26 26),(R (R (R Z5222 u26 26) u87 87) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2308 45),(R (R Z5601 u26 26) u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3097,(R (R Z6934 u24 24) u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R (R Z4452 u26 26) u90 90) u112 112),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1592,(R Z5329 u87 87),Z1592,Z1592⟩,⟨(R u113 Z2604 113),(R (R Z5685 u102 102) u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3375,(R Z7112 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z1025,(R Z4708 u112 112),Z1025,Z1025⟩,⟨Z1840,(R (R Z5433 u26 26) u90 90),Z1840,Z1840⟩,⟨Z2773,(R Z5810 u112 112),Z2773,Z2773⟩,⟨Z3613,Z7465,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3858,(R Z7671 u24 24),(R u8 Z147 8)⟩,⟨Z1296,Z5018,Z1296,Z1296⟩,⟨(R u8 Z2067 8),(R (R Z5534 u87 87) u102 102),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2960,(R Z6822 u24 24),Z2960,Z2960⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4323,(R Z7822 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1464,(R (R (R Z5242 u26 26) u90 90) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2492 49),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3176,(R (R Z6974 u24 24) u70 70),Z3176,Z3176⟩⟩,⟨⟨Z906,Z4476,Z906,Z906⟩,⟨Z1625,(R (R Z5349 u26 26) u90 90),Z1625,Z1625⟩,⟨Z2650,(R (R Z5727 u102 102) u112 112),Z2650,Z2650⟩,⟨Z3434,Z7158,Z3434,Z3434⟩⟩,⟨⟨Z1042,(R Z4932 u112 112),Z1042,Z1042⟩,⟨Z1874,Z5451,Z1874,Z1874⟩,⟨Z2805,(R Z5846 u112 112),Z2805,Z2805⟩,⟨Z3651,(R Z7504 u24 24),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R Z7569 u24 24) u94 94),(R u65 Z21 65)⟩,⟨Z1103,Z4962,Z1103,Z1103⟩,⟨Z1949,(R (R Z5482 u102 102) u106 106),Z1949,Z1949⟩,⟨Z2843,(R Z6669 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z199 1),Z3886,(R Z7722 u64 64),(R u1 Z199 1)⟩,⟨Z1390,(R Z5052 u126 126),Z1390,Z1390⟩,⟨(R u43 Z2221 43),(R (R (R Z5564 u87 87) u102 102) u126 126),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3028 107),(R Z6850 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4400 u87 87) u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1523,Z5274,Z1523,Z1523⟩,⟨(R u49 Z2523 49),(R (R (R (R Z5638 u26 26) u90 90) u106 106) u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3295,(R Z7024 u70 70),Z3295,Z3295⟩⟩,⟨⟨Z970,Z4580,Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5388 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2677,(R Z5765 u102 102),Z2677,Z2677⟩,⟨Z3506,Z7398,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7622 u64 64),(R u1 Z39 1)⟩,⟨Z1159,(R (R Z4979 u26 26) u90 90),Z1159,Z1159⟩,⟨Z2021,(R Z5502 u112 112),Z2021,Z2021⟩,⟨Z2876,Z6740,Z2876,Z2876⟩⟩,⟨⟨(R u8 Z309 8),Z4193,(R Z7776 u94 94),(R u8 Z309 8)⟩,⟨Z1413,(R (R Z5209 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u43 Z2246 43),(R (R Z5589 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3077 u64 64),Z6872,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4432 u26 26) u90 90),Z724,Z724⟩,⟨Z1580,(R Z5303 u112 112),Z1580,Z1580⟩,⟨(R u113 Z2556 113),(R Z5658 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3325,(R Z7086 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1004,(R (R Z4644 u102 102) u126 126),Z1004,Z1004⟩,⟨Z1784,(R Z5421 u87 87),Z1784,Z1784⟩,⟨Z2745,(R Z5789 u102 102),Z2745,Z2745⟩,⟨Z3579,(R Z7430 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R (R Z7655 u24 24) u94 94),(R u1 Z104 1)⟩,⟨Z1242,Z4999,Z1242,Z1242⟩,⟨Z2054,(R (R (R Z5518 u26 26) u87 87) u90 90),Z2054,Z2054⟩,⟨(R u49 Z2902 49),Z6796,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4240,Z7798,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1446,(R (R Z5227 u87 87) u102 102),Z1446,Z1446⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z5605 u26 26) u90 90),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3102,(R Z6942 u70 70),Z3102,Z3102⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R Z4456 u26 26) u90 90),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨Z1602,(R Z5337 u87 87),Z1602,Z1602⟩,⟨(R u113 Z2614 113),(R Z5699 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3392,(R Z7127 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z1029,(R Z4724 u126 126),Z1029,Z1029⟩,⟨Z1850,(R (R (R Z5438 u26 26) u90 90) u112 112),Z1850,Z1850⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z5819 u102 102),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,⟨Z3617,Z7475,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3863,(R Z7675 u24 24),(R u8 Z158 8)⟩,⟨(R Z1304 u90 90),(R (R Z5031 u102 102) u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R Z5540 u87 87) u126 126),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R Z2971 u26 26),(R (R Z6828 u24 24) u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4337 u102 102),(R Z7832 u64 64),(R u43 Z522 43)⟩,⟨Z1468,(R (R Z5246 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u113 Z2506 113),(R (R Z5622 u26 26) u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z6980 u24 24) u70 70),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z922,(R Z4496 u112 112),Z922,Z922⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5353,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2661,(R Z5736 u126 126),Z2661,Z2661⟩,⟨Z3460,(R Z7162 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1065,Z4936,Z1065,Z1065⟩,⟨Z1878,Z5457,Z1878,Z1878⟩,⟨Z2810,(R (R Z5856 u106 106) u112 112),Z2810,Z2810⟩,⟨Z3672,(R (R Z7511 u24 24) u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R (R Z7577 u24 24) u64 64),(R u65 Z25 65)⟩,⟨Z1113,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1113,Z1113⟩,⟨Z1956,(R (R Z5486 u102 102) u126 126),Z1956,Z1956⟩,⟨(R Z2863 u24 24),(R (R Z6719 u24 24) u70 70),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4068 u87 87),(R (R Z7740 u64 64) u94 94),(R u65 Z232 65)⟩,⟨Z1394,(R Z5056 u126 126),Z1394,Z1394⟩,⟨(R u43 Z2225 43),(R (R (R Z5572 u87 87) u106 106) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),Z6856,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4414 u87 87) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5280 u112 112),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u49 Z2528 49),(R (R (R Z5642 u26 26) u90 90) u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3311 u112 112) u126 126),(R (R Z7033 u64 64) u70 70),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R Z984 u87 87),Z4588,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1745,(R (R Z5403 u106 106) u112 112),Z1745,Z1745⟩,⟨(R u49 Z2682 49),(R Z5772 u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3524,(R Z7410 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R Z7632 u64 64),(R u1 Z43 1)⟩,⟨Z1163,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1163,Z1163⟩,⟨Z2032,(R Z5506 u126 126),Z2032,Z2032⟩,⟨Z2881,Z6746,Z2881,Z2881⟩⟩,⟨⟨Z341,(R (R Z4202 u26 26) u90 90),(R Z7782 u94 94),Z341⟩,⟨Z1421,(R Z5214 u102 102),Z1421,Z1421⟩,⟨(R u43 Z2250 43),(R (R (R Z5593 u26 26) u90 90) u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3083,(R Z6883 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4440 u26 26) u90 90) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,(R Z5310 u126 126),Z1584,Z1584⟩,⟨Z2575,(R Z5666 u106 106),Z2575,Z2575⟩,⟨Z3333,(R Z7095 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z1017,(R Z4684 u106 106),Z1017,Z1017⟩,⟨(R u43 Z1802 43),(R (R Z5425 u87 87) u106 106),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2750,(R Z5793 u102 102),Z2750,Z2750⟩,⟨Z3585,Z7447,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R Z7661 u24 24),(R u65 Z118 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5005,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u8 Z2059 8),(R Z5523 u87 87),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u113 Z2934 113),(R Z6806 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4262 u26 26) u90 90),Z7806,(R u1 Z411 1)⟩,⟨Z1456,(R Z5234 u87 87),Z1456,Z1456⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5609 u26 26) u90 90) u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3111 45),(R (R Z6958 u64 64) u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1611,(R (R Z5341 u26 26) u90 90),Z1611,Z1611⟩,⟨Z2628,Z5706,Z2628,Z2628⟩,⟨Z3399,(R (R Z7144 u64 64) u94 94),Z3399,Z3399⟩⟩,⟨⟨Z1033,(R Z4923 u87 87),Z1033,Z1033⟩,⟨Z1858,(R (R Z5442 u26 26) u90 90),Z1858,Z1858⟩,⟨Z2789,(R (R (R Z5830 u102 102) u112 112) u126 126),Z2789,Z2789⟩,⟨Z3632,Z7486,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z165,Z3873,(R Z7679 u24 24),Z165⟩,⟨Z1361,(R Z5035 u102 102),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5545 u87 87) u106 106),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2995 u90 90) u106 106) u126 126),(R Z6838 u64 64),(R (R (R Z2995 u90 90) u106 106) u126 126),(R (R (R Z2995 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4365,Z7838,(R u107 Z545 107)⟩,⟨Z1472,(R Z5250 u102 102),Z1472,Z1472⟩,⟨(R u113 Z2510 113),(R (R (R (R Z5626 u26 26) u90 90) u102 102) u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),(R (R Z7001 u70 70) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4520,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u80 Z1657 80),Z5362,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2665,(R (R Z5745 u112 112) u126 126),Z2665,Z2665⟩,⟨Z3465,(R Z7172 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1077,Z4942,Z1077,Z1077⟩,⟨Z1882,Z5461,Z1882,Z1882⟩,⟨Z2819,(R (R Z5864 u112 112) u126 126),Z2819,Z2819⟩,⟨Z3684,(R Z7535 u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R Z7597 u94 94),(R u65 Z29 65)⟩,⟨Z1125,(R Z4970 u87 87),Z1125,Z1125⟩,⟨(R Z1965 u46 46),(R (R Z5494 u106 106) u112 112),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2868,(R Z6729 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u8 Z263 8),Z4080,(R Z7758 u64 64),(R u8 Z263 8)⟩,⟨Z1399,Z5197,Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R (R Z5578 u87 87) u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),Z6861,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4422 u26 26) u90 90),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1572,(R Z5288 u102 102),Z1572,Z1572⟩,⟨(R u49 Z2532 49),(R (R (R Z5646 u26 26) u90 90) u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7047 u74 74),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z989,(R Z4604 u112 112),Z989,Z989⟩,⟨Z1755,(R (R Z5410 u112 112) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2694 49),(R Z5779 u112 112),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3542,Z7417,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R Z7646 u24 24),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z4987 u26 26) u90 90),Z1167,Z1167⟩,⟨(R (R Z2046 u101 101) u111 111),(R (R (R Z5510 u26 26) u87 87) u90 90),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z2886,(R Z6758 u74 74),Z2886,Z2886⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4206,(R Z7787 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨Z1432,Z5218,Z1432,Z1432⟩,⟨(R u107 Z2277 107),(R (R Z5597 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3091,(R (R Z6900 u64 64) u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4448 u26 26) u90 90) u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1588,(R (R Z5314 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u49 Z2588 49),Z5671,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3352,(R Z7108 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z1021,(R Z4696 u112 112),Z1021,Z1021⟩,⟨(R u107 Z1819 107),(R (R Z5429 u87 87) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2756,(R Z5804 u106 106),Z2756,Z2756⟩,⟨Z3601,(R Z7458 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,(R (R Z7666 u24 24) u64 64),(R u65 Z128 65)⟩,⟨(R Z1276 u26 26),Z5011,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2063,(R Z5529 u87 87),Z2063,Z2063⟩,⟨Z2949,Z6812,Z2949,Z2949⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u105 105),Z4312,(R Z7816 u64 64),(R (R (R Z455 u74 74) u77 77) u105 105)⟩,⟨(R Z1460 u90 90),(R (R Z5238 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z5613 u26 26) u90 90),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u45 Z3119 45),(R Z6965 u70 70),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4466 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1620 u87 87),(R (R Z5345 u26 26) u90 90),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2645,(R Z5720 u112 112),Z2645,Z2645⟩,⟨Z3417,(R Z7151 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1038,Z4927,Z1038,Z1038⟩,⟨Z1864,Z5447,Z1864,Z1864⟩,⟨Z2795,(R (R Z5838 u106 106) u112 112),Z2795,Z2795⟩,⟨Z3639,(R Z7492 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z187,Z3878,(R (R Z7684 u24 24) u64 64),Z187⟩,⟨Z1369,(R (R Z5042 u106 106) u112 112),Z1369,Z1369⟩,⟨(R Z2176 u46 46),(R Z5550 u87 87),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2999,Z6842,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4371 u26 26) u87 87) u90 90),(R Z7845 u64 64),(R u107 Z556 107)⟩,⟨Z1477,Z5257,Z1477,Z1477⟩,⟨(R u113 Z2514 113),(R (R (R (R Z5630 u26 26) u90 90) u102 102) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3244,(R Z7010 u70 70),Z3244,Z3244⟩⟩,⟨⟨Z936,Z4544,Z936,Z936⟩,⟨(R u80 Z1668 80),(R Z5374 u102 102),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2669,Z5751,Z2669,Z2669⟩,⟨Z3491,(R (R (R Z7229 u24 24) u74 74) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4952 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1887,Z5474,Z1887,Z1887⟩,⟨Z2834,(R Z5872 u126 126),Z2834,Z2834⟩,⟨Z3708,Z7552,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34340 ok34340)
