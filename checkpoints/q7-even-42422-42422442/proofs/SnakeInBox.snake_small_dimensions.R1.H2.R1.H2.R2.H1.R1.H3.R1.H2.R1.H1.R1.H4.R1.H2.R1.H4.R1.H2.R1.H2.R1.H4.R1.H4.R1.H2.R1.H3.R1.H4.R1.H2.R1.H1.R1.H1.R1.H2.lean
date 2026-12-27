import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900825489529700416) (lf 57349) (lf 57349)) (node (lf 61026184060943) (lf 131948912001054) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465229) (lf 74770817318920) (lf 5436465229) (lf 5436465229)) (node (lf 3187075) (lf 855781789896507442) (lf 3187075) (lf 3187075))) (node (node (lf 2885787659) (lf 9150341744470226436112) (lf 2885787659) (lf 2885787659)) (node (lf 93694038668630720082395158) (lf 8855301938875533361192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885013) (lf 855774093314916364) (lf 16711885013) (lf 16711885013)) (lf 3424585)) (node (node (lf 1253401) (lf 9371873810140984098832) (lf 1253401) (lf 1253401)) (node (lf 1423172670715281460) (lf 8855364991469339918380) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 128108608430249) (lf 6494001601647080685604) (lf 128108608430249) (lf 128108608430249)) (lf 107212047810576)) (node (node (lf 31338833158153) (lf 9371810764144247308312) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 9150449851752004452406) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192074449) (lf 828753594928267302) (lf 132507192074449) (lf 132507192074449)) (lf 1116999921246863400))) (node (node (node (lf 11074084997) (lf 1080973874818842696) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 954875276826345502) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436416017) (lf 6494001586253917896712) (lf 5436416017) (lf 5436416017)) (node (lf 3490073) (lf 8560172056890246201400) (lf 3490073) (lf 3490073))) (node (node (lf 113809185431687) (lf 79168729890832) (lf 113809185431687) (lf 113809185431687)) (node (lf 9076653869361651826838) (lf 94561892679724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1056857) (lf 1071950177184858124) (lf 1056857) (lf 1056857)) (lf 3490135)) (node (node (lf 532511) (lf 927825091356770328) (lf 532511) (lf 532511)) (node (lf 34638576082975) (lf 864791188308672558) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040943787) (lf 765702105196740644) (lf 16040943787) (lf 16040943787)) (lf 774708756306296856)) (node (node (lf 128105521160359) (lf 864783491727163422) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 1080973869248479290) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147447) (lf 6567833617236861780010) (lf 8121147447) (lf 8121147447)) (lf 1080971124496269356))) (node (node (node (lf 13356032135) (lf 684626312090026000) (lf 13356032135) (lf 13356032135)) (node (lf 91882494582086001678942224) (lf 7379472340983537303592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823225868432) (lf 7674638242969750470664) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3326247) (lf 1071984262045827132) (lf 3326247) (lf 3326247))) (node (node (lf 44533509398543) (lf 1143993478645448720) (lf 44533509398543) (lf 44533509398543)) (node (lf 66524279119913) (lf 1144008871808237612) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990819) (lf 6125057700878335901710) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 7084324427007554584600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592317) (lf 864791188308672564) (lf 4362592317) (lf 4362592317)) (node (lf 110621361574202983892762670) (lf 828752499980042276) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 13086605342)) (node (node (lf 8560118009301034123400) (lf 1080958476085461022) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 8855355995265201438784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13872528070710259286072) (lf 936842186350624810) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 136350381572142))) (node (node (node (lf 110512261111943) (lf 927820693310259216) (lf 110512261111943) (lf 110512261111943)) (node (lf 1080969475564863632) (lf 1116985074618105896) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1777815) (lf 7674701293364533772296) (lf 1777815) (lf 1777815)) (lf 3408183)) (node (node (lf 114358941237384) (lf 8855301925681393827856) (lf 114358941237384) (lf 114358941237384)) (node (lf 1116998273120780456) (lf 7527136367765052981292) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16577781927) (lf 792711603769704462) (lf 16577781927) (lf 16577781927)) (lf 3416479)) (node (node (lf 8486322021408760414342) (lf 1080947480969248792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96718788228421268288241712) (lf 1080976068271767604) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129856913457) (lf 6567806593440074252326) (lf 62129856913457) (lf 62129856913457)) (lf 131954482479134)) (node (node (lf 26941055082509) (lf 113254932578334) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 8855365006862502707272) (lf 44535523106831) (lf 44535523106831)) (node (lf 14093889002893308969022) (lf 7010591507102250238000) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 954863187500105782)))) (node (node (node (node (lf 1597573) (lf 927848738507571264) (lf 1597573) (lf 1597573)) (node (lf 34637770743823) (lf 918839882200645662) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434569) (lf 6493893499862860808200) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211529) (lf 7674701316454277955634) (lf 3211529) (lf 3211529))) (node (node (lf 9887797105876965343236) (lf 6715389541134645952528) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957927) (lf 8855337967672552390696) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711884953) (lf 90168543707148) (lf 16711884953) (lf 16711884953)) (lf 3359055)) (node (node (lf 12416393367) (lf 9150666003643397701648) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244527) (lf 9150539918246993887276) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904835670185) (lf 7010510435711887654948) (lf 136904835670185) (lf 136904835670185)) (lf 107212047859728)) (node (node (lf 57728186064937) (lf 8855364980474223640600) (lf 57728186064937) (lf 57728186064937)) (node (lf 954873085387358340) (lf 8855355989767643299894) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175145137) (lf 855775192826740774) (lf 16175145137) (lf 16175145137)) (lf 107213926858796))) (node (node (node (lf 13221798021) (lf 1080976073842098252) (lf 13221798021) (lf 13221798021)) (node (lf 26941189333009) (lf 1080977167783411742) (lf 26941189333009) (lf 26941189333009)) (node (lf 132505178595533) (lf 7010510420318724866056) (lf 132505178595533) (lf 132505178595533)) (node (lf 3473695) (lf 882809985133166652) (lf 3473695) (lf 3473695))) (node (node (lf 13825605775) (lf 954842291477266448) (lf 13825605775) (lf 13825605775)) (node (lf 31339772813353) (lf 927836086473179180) (lf 31339772813353) (lf 31339772813353)) (node (lf 876645) (lf 1044931877552914444) (lf 876645) (lf 876645)) (lf 3408225)) (node (node (lf 303139) (lf 1143997876691779608) (lf 303139) (lf 303139)) (node (lf 69823216672815) (lf 918839882200645678) (lf 69823216672815) (lf 69823216672815)) (node (lf 1974477) (lf 7674638258362913259556) (lf 1974477) (lf 1974477)) (lf 878301993096364056)) (node (node (lf 128104984289445) (lf 1080956277062172702) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 1080980466318344250) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114800375) (lf 7674638261661448142890) (lf 17114800375) (lf 17114800375)) (lf 1144021519279570988))) (node (node (node (lf 40133852274697) (lf 8855121781696298680336) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390276241) (lf 9371720700947792756776) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544200349672429731908) (lf 7674647250169005228040) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3244331) (lf 8560226103384309628990) (lf 3244331) (lf 3244331))) (node (node (lf 3288473613) (lf 8855256889685120040976) (lf 3288473613) (lf 3288473613)) (node (lf 66524279021593) (lf 7527091331768779194412) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 7674584203072756809742) (lf 7047258149) (lf 7047258149)) (lf 3457393)) (node (node (lf 774711505958748292) (lf 7822194189957278826520) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362592305) (lf 131948912001076) (lf 4362592305) (lf 4362592305)) (node (lf 140203907735759) (lf 1044925280483246116) (lf 140203907735759) (lf 140203907735759)) (lf 107214597963806)) (node (node (lf 90068884478223274941366282) (lf 100059182383134) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 8855365002464456196160) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712130745) (lf 7674701312056231444522) (lf 16712130745) (lf 16712130745)) (lf 10939220020))) (node (node (node (lf 110512261111941) (lf 1143993478645268496) (lf 110512261111941) (lf 110512261111941)) (node (lf 63225878470707) (lf 7379517376979811090472) (lf 63225878470707) (lf 63225878470707)) (node (lf 135254427353238) (lf 8781587002582412951560) (lf 135254427353238) (lf 135254427353238)) (lf 3391803)) (node (node (lf 114361021636744) (lf 7600959357463881646096) (lf 114361021636744) (lf 114361021636744)) (node (lf 34638710399027) (lf 9150449846254446313516) (lf 34638710399027) (lf 34638710399027)) (node (lf 66528037642313) (lf 7674674275065304383502) (lf 66528037642313) (lf 66528037642313)) (lf 3441023)) (node (node (lf 31338833174565) (lf 9150404799263056248856) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953567408) (lf 1144046255204073524) (lf 12953567408) (lf 12953567408)) (node (lf 70926084153425) (lf 765703204708368422) (lf 70926084153425) (lf 70926084153425)) (lf 139651063988254)) (node (node (lf 11611234469) (lf 139646432870430) (lf 11611234469) (lf 11611234469)) (node (lf 12322920481182758551566) (lf 8855365009061525962828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114775742) (lf 882802288551755824) (lf 17114775742) (lf 17114775742)) (lf 1116992774085738550)))) (node (node (node (node (lf 1089541) (lf 1080971125838446656) (lf 1089541) (lf 1089541)) (node (lf 61027123585063) (lf 1116998268757737502) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434513) (lf 6272631650169745866760) (lf 62127843434513) (lf 62127843434513)) (node (lf 3178765) (lf 936846587618525234) (lf 3178765) (lf 3178765))) (node (node (lf 9887797121270329483268) (lf 7527046280379342618640) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107859607) (lf 8855392010868080934952) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 792726996127137804) (lf 680011) (lf 680011)) (lf 3375445)) (node (node (lf 14564139161) (lf 774702701744472088) (lf 14564139161) (lf 14564139161)) (node (lf 35738356211743) (lf 9372062976718496792620) (lf 35738356211743) (lf 35738356211743)) (node (lf 1117020816129196200) (lf 6494019616045590200356) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 954852740864573456)) (node (node (lf 97318121824421) (lf 9150666008041444212760) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 9372062982216054931510) (lf 13893181639) (lf 13893181639)) (node (lf 2023667) (lf 1071947978161750054) (lf 2023667) (lf 2023667)) (lf 107213926907948))) (node (node (node (lf 2617368583) (lf 1144046259834699888) (lf 2617368583) (lf 2617368583)) (node (lf 35737416605737) (lf 1117024657037197342) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595473) (lf 6494019600652427411464) (lf 132505178595473) (lf 132505178595473)) (node (lf 3227941) (lf 104462195081276) (lf 3227941) (lf 3227941))) (node (node (lf 1140973581) (lf 819734300642934800) (lf 1140973581) (lf 1140973581)) (node (lf 66524816023607) (lf 1144008871808188460) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 104457765879820) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 1351843) (lf 6715371531134182948888) (lf 1351843) (lf 1351843)) (node (lf 140200686117047) (lf 1116998268757737518) (lf 140200686117047) (lf 140200686117047)) (node (lf 131957100478636) (lf 7010564478907416199204) (lf 131957100478636) (lf 131957100478636)) (lf 900827138058944536)) (node (node (lf 101716705222793) (lf 94561490010142) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147913) (lf 7527172407557188288576) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880247) (lf 7010564482205951082538) (lf 16577880247) (lf 16577880247)) (lf 10939220014))) (node (node (node (lf 79791760605864921497911300) (lf 774698303697960976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132503030833297) (lf 900812289283047464) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745093) (lf 8560117987306438590472) (lf 1745093) (lf 1745093)) (node (lf 3506479) (lf 936856483223175236) (lf 3506479) (lf 3506479))) (node (node (lf 5435957257) (lf 954842291477364752) (lf 5435957257) (lf 5435957257)) (node (lf 101717107875993) (lf 9150404810258172526636) (lf 101717107875993) (lf 101717107875993)) (node (lf 7449927719) (lf 747675607495917582) (lf 7449927719) (lf 7449927719)) (lf 3375481)) (node (node (lf 30239724216359) (lf 83566373748760) (lf 30239724216359) (lf 30239724216359)) (node (lf 70922862567481) (lf 927847081589604404) (lf 70922862567481) (lf 70922862567481)) (node (lf 1144046262788374758) (lf 8560145024297365651492) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 107215269134366)) (node (node (lf 1417261) (lf 131948911902750) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9150539929242110165056) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711884985) (lf 8560226092389193351210) (lf 16711884985) (lf 16711884985)) (lf 131952334995508))) (node (node (node (lf 110512261243017) (lf 6715371526736136437776) (lf 110512261243017) (lf 110512261243017)) (node (lf 16241811618) (lf 900812289283145768) (lf 16241811618) (lf 16241811618)) (node (lf 8120901717) (lf 792711602964119564) (lf 8120901717) (lf 8120901717)) (lf 3211583)) (node (node (lf 14228324484) (lf 9371846788543219826704) (lf 14228324484) (lf 14228324484)) (node (lf 11584834534455804051498) (lf 7822320301741961707564) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 108807751488355205487820872) (lf 936826793187835918) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 734170311808974864)) (node (node (lf 26940786663433) (lf 1116976278525132824) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 1080963973643714614) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323209264) (lf 7674638259462424887334) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 92369915904040)) (node (node (lf 34637904994347) (lf 918834384642424862) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532684431) (lf 9150666036628746534988) (lf 131405532684431) (lf 131405532684431)) (node (lf 8658083961) (lf 96765613670448) (lf 8658083961) (lf 8658083961)) (lf 112161125400634)))) (node (node (node (node (lf 2483134469) (lf 1144021520621748288) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 954873077803057182) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965261) (lf 7010501413119470108680) (lf 7583965261) (lf 7583965261)) (node (lf 3326221) (lf 1044936275599523896) (lf 3326221) (lf 3326221))) (node (node (lf 43433863667727) (lf 9150359758868735950864) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 9372026945722454507560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 855777391849848844) (lf 761941) (lf 761941)) (lf 3539285)) (node (node (lf 2080579601) (lf 83566776270872) (lf 2080579601) (lf 2080579601)) (node (lf 69823350956063) (lf 113254932578350) (lf 69823350956063) (lf 69823350956063)) (node (lf 8255266859) (lf 7010528450110397169700) (lf 8255266859) (lf 8255266859)) (lf 1116982327450206224)) (node (node (lf 101716705222823) (lf 92362064068638) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893165191) (lf 954868679756480570) (lf 13893165191) (lf 13893165191)) (node (lf 2040021) (lf 855775197255942182) (lf 2040021) (lf 2040021)) (lf 927836092177694764))) (node (node (node (lf 13355786375) (lf 6346364587667236257808) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 774711498374479912) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080978823360118984) (lf 8781415865796572561416) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3162407) (lf 107760730013756) (lf 3162407) (lf 3162407))) (node (node (lf 26939175854089) (lf 927820693310439440) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953542185) (lf 900814488306352172) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990891) (lf 130849266171916) (lf 1990891) (lf 1990891)) (lf 3211625)) (node (node (lf 1351717) (lf 774702701878804504) (lf 1351717) (lf 1351717)) (node (lf 139650863194294) (lf 1117024657037197358) (lf 139650863194294) (lf 139650863194294)) (node (lf 62129856700463) (lf 7010591500505180471332) (lf 62129856700463) (lf 62129856700463)) (lf 1116999920173121560)) (node (node (lf 6789194545579406164104) (lf 900814488306286622) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 9150485886046581620800) (lf 128106595131529) (lf 128106595131529)) (node (lf 2039929) (lf 828755793951522858) (lf 2039929) (lf 2039929)) (lf 112163272884270))) (node (node (node (lf 92918464454791) (lf 79168729759760) (lf 92918464454791) (lf 92918464454791)) (node (lf 132504104607889) (lf 1144006672784932904) (lf 132504104607889) (lf 132504104607889)) (node (lf 974871) (lf 936823494652952584) (lf 974871) (lf 974871)) (lf 3244337)) (node (node (lf 114908697059465) (lf 7379562399781945344016) (lf 114908697059465) (lf 114908697059465)) (node (lf 136902151184553) (lf 954857684640153644) (lf 136902151184553) (lf 136902151184553)) (node (lf 15638257831) (lf 765690006005432334) (lf 15638257831) (lf 15638257831)) (lf 3473785)) (node (node (lf 127005875314855) (lf 1116976278525034520) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362543153) (lf 1144019866924613684) (lf 4362543153) (lf 4362543153)) (node (lf 1144045712696983758) (lf 936838891037130788) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 113262784528414)) (node (node (lf 33538124898341) (lf 3892740126) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493409292) (lf 9372062987713613070400) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 70927023726655) (lf 7010564485504485965872) (lf 70927023726655) (lf 70927023726655)) (lf 139648916504628))) (node (node (node (lf 7379454317793297612932) (lf 7527028265980833103888) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538930286629) (lf 7379562412976084877352) (lf 33538930286629) (lf 33538930286629)) (node (lf 729113) (lf 792723697592205324) (lf 729113) (lf 729113)) (lf 3547567)) (node (node (lf 10268893319) (lf 9150503874056812068880) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026797) (lf 7822338316140471222316) (lf 35738222026797) (lf 35738222026797)) (node (lf 108807751488355205353373736) (lf 8560145012202737745934) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 774708755769425936)) (node (node (lf 57727112241161) (lf 7600923333064909127704) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734143692805) (lf 7527136373262611120182) (lf 46734143692805) (lf 46734143692805)) (node (lf 13577380161131920359472) (lf 7010564480006927826982) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 878307491728326696)) (node (node (lf 26941189316623) (lf 1144014369366392862) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416623758) (lf 8590614588) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8658034801) (lf 7010591508201761865778) (lf 8658034801) (lf 8658034801)) (lf 131954482479162))))) (node (node (node (node (node (lf 90119) (lf 900827140743299136) (lf 90119) (lf 90119)) (node (lf 34637770743847) (lf 136347495383070) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434573) (lf 936823494652559368) (lf 62127843434573) (lf 62127843434573)) (node (lf 3219847) (lf 1044932977064640562) (lf 3219847) (lf 3219847))) (node (node (lf 2885804043) (lf 9371702673355143708688) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407855654) (lf 9150449844055423057960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 936838887815544844) (lf 14564368537) (lf 14564368537)) (lf 3375437)) (node (node (lf 3825410057) (lf 8855391997673941401616) (lf 3825410057) (lf 3825410057)) (node (lf 1423172670715281452) (lf 9150512896649229615148) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 136905372803273) (lf 6567788577942053109796) (lf 136905372803273) (lf 136905372803273)) (lf 819744752043212816)) (node (node (lf 57728185999397) (lf 8855337958876459368472) (lf 57728185999397) (lf 57728185999397)) (node (lf 954875284611965122) (lf 9371810780636921724982) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 132507192074417) (lf 7674674288259443916838) (lf 132507192074417) (lf 132507192074417)) (lf 94568939110444))) (node (node (node (lf 13221568645) (lf 927853686511222860) (lf 13221568645) (lf 13221568645)) (node (lf 26941189365777) (lf 1080976068271767582) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843385361) (lf 6567788562548890320904) (lf 62127843385361) (lf 62127843385361)) (node (lf 3359007) (lf 8560226100085774745656) (lf 3359007) (lf 3359007))) (node (node (lf 9664848006) (lf 864770297587679248) (lf 9664848006) (lf 9664848006)) (node (lf 9076653868811560468630) (lf 864785690750468140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1056849) (lf 93467078639628) (lf 1056849) (lf 1056849)) (lf 3359067)) (node (node (lf 204817) (lf 954846689523646488) (lf 204817) (lf 204817)) (node (lf 69823216705583) (lf 105557411708974) (lf 69823216705583) (lf 69823216705583)) (node (lf 1974507) (lf 6789194542823244169252) (lf 1974507) (lf 1974507)) (lf 878296495538143256)) (node (node (lf 128104447402121) (lf 900812289282998302) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1117002666804314170) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800691) (lf 6789194546121779052586) (lf 8523800691) (lf 8523800691)) (lf 1116987276527599660))) (node (node (node (lf 7305658333200028598407) (lf 7084234350616960499728) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91882494649641645491159056) (lf 7822194198753371848744) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 696403) (lf 8560081958509419560968) (lf 696403) (lf 696403)) (node (lf 3457321) (lf 127551939608636) (lf 3457321) (lf 3457321))) (node (node (lf 1140957193) (lf 819734300911386640) (lf 1140957193) (lf 1140957193)) (node (lf 66524279119897) (lf 819749694074175532) (lf 66524279119897) (lf 66524279119897)) (node (lf 1597603) (lf 6272631653468280750094) (lf 1597603) (lf 1597603)) (lf 3342703)) (node (node (lf 95119098552453) (lf 7379472332187444281368) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862583869) (lf 1080963973643681844) (lf 70922862583869) (lf 70922862583869)) (node (lf 140203907735787) (lf 855774093315112996) (lf 140203907735787) (lf 140203907735787)) (lf 10939170846)) (node (node (lf 8560118009301034107016) (lf 1116987273641295902) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 9150503900445091135552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13872496543862660726840) (lf 1044928579018129450) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 139648916504622))) (node (node (node (lf 84122371432581) (lf 954842291477135376) (lf 84122371432581) (lf 84122371432581)) (node (lf 1080969475564830864) (lf 1144006672784982056) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 2023623) (lf 8560145008904202862600) (lf 2023623) (lf 2023623)) (lf 3424567)) (node (node (lf 936845489248256136) (lf 9150449830861283524624) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1116998273120780440) (lf 7600923344060025405484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15503777959) (lf 6789203537927871021070) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 1035927981061849222) (lf 1116976278525083672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 1080977167783411764) (lf 106115691389105) (lf 106115691389105)) (node (lf 70926084202577) (lf 6789167522324991524902) (lf 70926084202577) (lf 70926084202577)) (lf 136350381572126)) (node (node (lf 33538393350157) (lf 116553870114846) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028331806735) (lf 8855392028460266979400) (lf 61028331806735) (lf 61028331806735)) (node (lf 14093884496544902529086) (lf 7674674293757002055728) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 954870335600754742)))) (node (node (node (node (lf 1335431) (lf 954868685058244672) (lf 1335431) (lf 1335431)) (node (lf 61027123585067) (lf 927847081589604382) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523123217) (lf 639585917903945736) (lf 44535523123217) (lf 44535523123217)) (node (lf 3227913) (lf 8560145031993947045938) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017446539126980612) (lf 774698304637599760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091751) (lf 9150485872852442087464) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 765703198936973324) (lf 761939) (lf 761939)) (lf 3408207)) (node (node (lf 101715094462601) (lf 9372026932528314974224) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244511) (lf 9371900847131911159852) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117024664621465800) (lf 7674593222366639472676) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 864780748316999696)) (node (node (lf 57727649128457) (lf 9371873814539030609944) (lf 57727649128457) (lf 57727649128457)) (node (lf 954875284410613892) (lf 8855392018564662329398) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16174948529) (lf 882796790993616934) (lf 16174948529) (lf 16174948529)) (lf 819749701120606252))) (node (node (node (lf 1105927) (lf 1080980469741125716) (lf 1105927) (lf 1105927)) (node (lf 62125695688745) (lf 1080980466318344222) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858316945) (lf 7674593206973476683784) (lf 114912858316945) (lf 114912858316945)) (node (lf 3490079) (lf 936853181466918972) (lf 3490079) (lf 3490079))) (node (node (lf 13825597574) (lf 1080943082922688528) (lf 13825597574) (lf 13825597574)) (node (lf 31339772813337) (lf 954857684640055340) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 96765613572108) (lf 876647) (lf 876647)) (lf 3440993)) (node (node (lf 319523) (lf 6346436649659320827928) (lf 319523) (lf 319523)) (node (lf 69823216672799) (lf 927847081589604398) (lf 69823216672799) (lf 69823216672799)) (node (lf 1974445) (lf 8560081973902582349860) (lf 1974445) (lf 1974445)) (lf 107212584730648)) (node (node (lf 101716168319113) (lf 1116985074618007582) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 1117024657037197370) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712130791) (lf 792727001495896106) (lf 16712130791) (lf 16712130791)) (lf 10939170862))) (node (node (node (lf 40134926016521) (lf 9150269686876188377104) (lf 40134926016521) (lf 40134926016521)) (node (lf 132503030833321) (lf 92362466770984) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531274456747122770) (lf 8560090965708674318344) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 3309867) (lf 936853184688291902) (lf 3309867) (lf 3309867))) (node (node (lf 5435957261) (lf 9150404794865009737744) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719529) (lf 7600878308063751618604) (lf 106115288719529) (lf 106115288719529)) (node (lf 6778560549) (lf 738668412804562958) (lf 6778560549) (lf 6778560549)) (lf 3482023)) (node (node (lf 92370051022980) (lf 8855211858086892765208) (lf 92370051022980) (lf 92370051022980)) (node (lf 70922862583857) (lf 139646432919604) (lf 70922862583857) (lf 70922862583857)) (node (lf 140203773485263) (lf 1071946878650122276) (lf 140203773485263) (lf 140203773485263)) (lf 10939219998)) (node (node (lf 90068884532266470469812234) (lf 3892690974) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443753096) (lf 9150512907644345892928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905775456441) (lf 8781505956480817807402) (lf 136905775456441) (lf 136905775456441)) (lf 105564055535668))) (node (node (node (lf 92919001391241) (lf 6346436645261274316816) (lf 92919001391241) (lf 92919001391241)) (node (lf 92487031319406406334308386) (lf 7822239234749645635624) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1777753) (lf 936823497874341896) (lf 1777753) (lf 1777753)) (lf 3522875)) (node (node (lf 1253509) (lf 7822320286348798918672) (lf 1253509) (lf 1253509)) (node (lf 34638710399019) (lf 9371810775139363586092) (lf 34638710399019) (lf 34638710399019)) (node (lf 66528037642281) (lf 828740405352136718) (lf 66528037642281) (lf 66528037642281)) (lf 3473791)) (node (node (lf 22542605918217) (lf 9371765728147973521432) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953518256) (lf 1144050653250650164) (lf 12953518256) (lf 12953518256)) (node (lf 70926084153393) (lf 6567833615037838524454) (lf 70926084153393) (lf 70926084153393)) (lf 774711505823563816)) (node (node (lf 11879686309) (lf 100059450884126) (lf 11879686309) (lf 11879686309)) (node (lf 12322920481182758518798) (lf 8855392030659290234956) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114710206) (lf 936845484885508144) (lf 17114710206) (lf 17114710206)) (lf 1116999922186387510)))) (node (node (node (node (lf 872488965) (lf 1116998271643877440) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 1144019866924613662) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 6493992579054663139336) (lf 5436448841) (lf 5436448841)) (node (lf 3195149) (lf 1071954576439885874) (lf 3195149) (lf 3195149))) (node (node (lf 1171471) (lf 7600833256674315042832) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 9150539916047970631720) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007699) (lf 801734195516096524) (lf 1007699) (lf 1007699)) (lf 3391829)) (node (node (lf 972878684850667656) (lf 83565970964504) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823350956087) (lf 100059182432302) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117024664621220008) (lf 6567806592340562624548) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 954870333050617872)) (node (node (lf 101716168335525) (lf 9372026936926361485336) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 900825483422728250) (lf 15503794375) (lf 15503794375)) (node (lf 1990835) (lf 91268055531558) (lf 1990835) (lf 1990835)) (lf 864785697394393132))) (node (node (node (lf 9597689991) (lf 1144050657881211000) (lf 9597689991) (lf 9597689991)) (node (lf 26941055115281) (lf 1144046255204073502) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724066449) (lf 765686707470549000) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260709) (lf 936856480001851452) (lf 3260709) (lf 3260709))) (node (node (lf 26939175854093) (lf 79168729939984) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772715033) (lf 819749693805723692) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 107756703416332) (lf 1990887) (lf 1990887)) (lf 3539297)) (node (node (lf 1368227) (lf 7084306412609045069848) (lf 1368227) (lf 1368227)) (node (lf 12886466742) (lf 1144019866924613678) (lf 12886466742) (lf 12886466742)) (node (lf 1957999) (lf 8781451909986754379812) (lf 1957999) (lf 1957999)) (lf 918841536568459288)) (node (node (lf 128105521225897) (lf 819749693805658142) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035269) (lf 7600959383852160712768) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114783975) (lf 8560090984400371990570) (lf 17114783975) (lf 17114783975)) (lf 105564055535662))) (node (node (node (lf 79791760605869320014209030) (lf 79167924453392) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 106114751733905) (lf 954855485616799784) (lf 106114751733905) (lf 106114751733905)) (node (lf 729159) (lf 828737106817253384) (lf 729159) (lf 729159)) (node (lf 3522863) (lf 8781695128555888640080) (lf 3522863) (lf 3522863))) (node (node (lf 44533509398537) (lf 1080943082922786832) (lf 44533509398537) (lf 44533509398537)) (node (lf 136901614297257) (lf 9371765739143089799212) (lf 136901614297257) (lf 136901614297257)) (node (lf 16040927463) (lf 747675612059320334) (lf 16040927463) (lf 16040927463)) (lf 3408249)) (node (node (lf 88859811084653856798556166) (lf 864774695634190360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575921) (lf 954868679756480564) (lf 4362575921) (lf 4362575921)) (node (lf 1080995317913796814) (lf 8781505953182282924068) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 109964249595934)) (node (node (lf 26941055131685) (lf 136347495284766) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493458500) (lf 9371900858127027437632) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1121531562716496056) (lf 936842189572014122) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 131954482479156))) (node (node (node (lf 6198790635083801870468) (lf 756683906128085008) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538930286643) (lf 954855485616898088) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973385241) (lf 78069352218636) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 1237015) (lf 7600977371862391160848) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091634) (lf 8855337969871575646252) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 108807751488355205487820840) (lf 1044913185855340558) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 878285499884830736)) (node (node (lf 57727649128487) (lf 1143997876692008984) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 1116992771199549494) (lf 1613893) (lf 1613893)) (node (lf 13577312605488242360368) (lf 8560081975002093977638) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 819747502097350696)) (node (node (lf 26941189349391) (lf 954863182198259742) (lf 26941189349391) (lf 26941189349391)) (node (lf 130855844044998) (lf 9372026965513663807564) (lf 130855844044998) (lf 130855844044998)) (node (lf 70927023808577) (lf 7674701315354766327856) (lf 70927023808577) (lf 70927023808577)) (lf 116559171977274)))) (node (node (node (node (lf 4630618117) (lf 918844288233209928) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 1080973869248479262) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448785) (lf 7674584199774221926408) (lf 5436448785) (lf 5436448785)) (node (lf 3162383) (lf 1071957873766400056) (lf 3162383) (lf 3162383))) (node (node (lf 81604190059559036492267526) (lf 9371720687753653223440) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9076653869361651925158) (lf 9372062974519473537064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761933) (lf 882798990016725004) (lf 761933) (lf 761933)) (lf 3359063)) (node (node (lf 4362330137) (lf 864774695634059288) (lf 4362330137) (lf 4362330137)) (node (lf 34638576148527) (lf 116553870114862) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181262891) (lf 7674611236765148987428) (lf 7181262891) (lf 7181262891)) (lf 1144003925214478352)) (node (node (lf 97318121824393) (lf 92362466721822) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 1080969471201902650) (lf 15503777927) (lf 15503777927)) (node (lf 16644980948) (lf 8560226090190170095654) (lf 16644980948) (lf 16644980948)) (lf 954857689941966892))) (node (node (node (lf 10134610055) (lf 684626311284719632) (lf 10134610055) (lf 10134610055)) (node (lf 62125695639569) (lf 6715389554328785485864) (lf 62125695639569) (lf 62125695639569)) (node (lf 941365585509941392) (lf 6789194527430081380360) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211559) (lf 1044949469739221052) (lf 3211559) (lf 3211559))) (node (node (lf 44531361898505) (lf 954842291477315600) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542169) (lf 954857684640104492) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925315) (lf 8590426124) (lf 1925315) (lf 1925315)) (lf 3228009)) (node (node (lf 29140078370853) (lf 774702702281457688) (lf 29140078370853) (lf 29140078370853)) (node (lf 17047216310) (lf 1144046255204073518) (lf 17047216310) (lf 17047216310)) (node (lf 69826438094895) (lf 7674674287159932289060) (lf 69826438094895) (lf 69826438094895)) (lf 107213658325022)) (node (node (lf 8560118009301034123428) (lf 918828887084204062) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668971721) (lf 9371846814931498893376) (lf 128107668971721) (lf 128107668971721)) (node (lf 70926621024313) (lf 828755798514925610) (lf 70926621024313) (lf 70926621024313)) (lf 116561319460910))) (node (node (node (lf 110510650499207) (lf 864770297587548176) (lf 110510650499207) (lf 110510650499207)) (node (lf 864788446778294416) (lf 864783491727261736) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12618104419557378146326) (lf 1044909887320457224) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3309873)) (node (node (lf 114910844559503) (lf 7527136352371890192400) (lf 114910844559503) (lf 114910844559503)) (node (lf 136902151184537) (lf 1080958476085575724) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577847527) (lf 7010528438015769264142) (lf 16577847527) (lf 16577847527)) (lf 3506553)) (node (node (lf 819747502366670982) (lf 819738698689445912) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 70922862534705) (lf 1080973869248479284) (lf 70922862534705) (lf 70922862534705)) (node (lf 1974385) (lf 1044925282094219300) (lf 1974385) (lf 1974385)) (lf 116559171977246)) (node (node (lf 24741897609229) (lf 105557411659806) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432133) (lf 7600977402648716738632) (lf 14027432133) (lf 14027432133)) (node (lf 14093889002893577470062) (lf 8560090987698906873904) (lf 14093889002893577470062) (lf 14093889002893577470062)) (lf 100066497347638))) (node (node (node (lf 7379454317793767399558) (lf 7600815242275805528080) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1499191) (lf 7527136365566029725736) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 801730896981164044) (lf 8120901705) (lf 8120901705)) (lf 3195205)) (node (node (lf 12282175639) (lf 9371864802941729341456) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504365) (lf 8855355984270085161004) (lf 33539064504365) (lf 33539064504365)) (node (lf 136905372803303) (lf 8560226076996030562318) (lf 136905372803303) (lf 136905372803303)) (lf 878296495001272336)) (node (node (lf 31339370061861) (lf 7822284261949826400280) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194345) (lf 7674647266661679644710) (lf 16175194345) (lf 16175194345)) (lf 1080956280485314600)) (node (node (lf 61026184060967) (lf 105557411708958) (lf 61026184060967) (lf 61026184060967)) (node (lf 130855776862350) (lf 639585914816921608) (lf 130855776862350) (lf 130855776862350)) (node (lf 70926621089857) (lf 7674674294856513683506) (lf 70926621089857) (lf 70926621089857)) (lf 136350381572154))))) (node (node (node (node (node (lf 1106053) (lf 918839888039215168) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 139646432919582) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523155985) (lf 74775380721672) (lf 44535523155985) (lf 44535523155985)) (node (lf 3252619) (lf 1071954575231516722) (lf 3252619) (lf 3252619))) (node (node (lf 42334217707533) (lf 774698303832293392) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 9371810772940340330536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 1044925280483049484) (lf 16711885001) (lf 16711885001)) (lf 3391821)) (node (node (lf 10330573028832560988168) (lf 9150539902853831098384) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 9371873825534146887724) (lf 1564735) (lf 1564735)) (node (lf 136905372803241) (lf 6789149506826970382372) (lf 136905372803241) (lf 136905372803241)) (lf 878301992559493136)) (node (node (lf 57727112224777) (lf 7822338305145354944536) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 8855337975369133785142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507191877809) (lf 8560118003799113007142) (lf 132507191877809) (lf 132507191877809)) (lf 107213926809644))) (node (node (node (lf 1351813) (lf 954875282128011340) (lf 1351813) (lf 1351813)) (node (lf 62125695688749) (lf 1117004865827602462) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965201) (lf 6789149491433807593480) (lf 7583965201) (lf 7583965201)) (node (lf 3408159) (lf 936849886153408568) (lf 3408159) (lf 3408159))) (node (node (lf 113259362508934) (lf 900799095143514128) (lf 113259362508934) (lf 113259362508934)) (node (lf 1515577) (lf 900814488306303020) (lf 1515577) (lf 1515577)) (node (lf 1585337443753328720) (lf 96761050169356) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3318163)) (node (node (lf 532505) (lf 1080947480969068568) (lf 532505) (lf 532505)) (node (lf 69823216705567) (lf 139646432919598) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925325) (lf 792723698397610020) (lf 1925325) (lf 1925325)) (lf 89620398637080)) (node (node (lf 101716705222821) (lf 918826688060915742) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259970569) (lf 954875276826345530) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800631) (lf 792726996932493354) (lf 8523800631) (lf 8523800631)) (lf 1116999921515298860))) (node (node (node (lf 1122313) (lf 7526956208386795044880) (lf 1122313) (lf 1122313)) (node (lf 91882494649641645356941328) (lf 8855211866882985787432) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1744981) (lf 8781442887394336833544) (lf 1744981) (lf 1744981)) (node (lf 3162411) (lf 130850474541116) (lf 3162411) (lf 3162411))) (node (node (lf 26939175837705) (lf 7084369458605781860368) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023593) (lf 7084369473998944649260) (lf 66524816023593) (lf 66524816023593)) (node (lf 1089999768120737954) (lf 738668408241160206) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3375473)) (node (node (lf 774711505958748292) (lf 7527046284777389129752) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362592313) (lf 1144014369366392884) (lf 4362592313) (lf 4362592313)) (node (lf 132507192090831) (lf 882795691481989156) (lf 132507192090831) (lf 132507192090831)) (lf 13086654494)) (node (node (lf 32438747504683) (lf 1144008871808172062) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 9371864829330008408128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 113643749955258445145505848) (lf 1071950177185005610) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 100066497314868))) (node (node (node (lf 92918464454789) (lf 1080943082922557456) (lf 92918464454789) (lf 92918464454789)) (node (lf 8855301943827363070096) (lf 819747495050919976) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1630359) (lf 8781505937789120135176) (lf 1630359) (lf 1630359)) (lf 3506487)) (node (node (lf 114361021636750) (lf 9371810759746200797200) (lf 114361021636750) (lf 114361021636750)) (node (lf 1116994424628641944) (lf 7822284272944942678060) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9076870068535266164902) (lf 801718807587864590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707)) (node (node (lf 1384489) (lf 7084369463003828371480) (lf 1384489) (lf 1384489)) (node (lf 106115624272048) (lf 1080980466318344244) (lf 106115624272048) (lf 106115624272048)) (node (lf 70926084202545) (lf 765703200144965670) (lf 70926084202545) (lf 70926084202545)) (lf 136352529055774)) (node (node (lf 33538124849165) (lf 131948911951902) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551622) (lf 9150666034429723279432) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140204310388927) (lf 8560118009296671146032) (lf 140204310388927) (lf 140204310388927)) (lf 1080963977066709046)))) (node (node (node (node (lf 1597575) (lf 954870336271843392) (lf 1597575) (lf 1597575)) (node (lf 61026049810447) (lf 954868679756480542) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965263) (lf 7674485120582419595272) (lf 7583965263) (lf 7583965263)) (node (lf 3293449) (lf 855781794325708850) (lf 3293449) (lf 3293449))) (node (node (lf 9887797121270329483274) (lf 7084324422609508073488) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015777091735) (lf 9371846801737359360040) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 828753594659684364) (lf 761931) (lf 761931)) (lf 3457359)) (node (node (lf 12416393353) (lf 9372062961325334003728) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956091) (lf 9150666019036560490540) (lf 69823350956091) (lf 69823350956091)) (node (lf 1117024664621465768) (lf 8560036937906308562980) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 878307490117713936)) (node (node (lf 57728185999369) (lf 8855392002071987912728) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 132506789224625) (lf 936839987327369254) (lf 132506789224625) (lf 132506789224625)) (lf 878301994438541356))) (node (node (node (lf 1006706695) (lf 1080980471888609364) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622097) (lf 1117009263874179102) (lf 35737416622097) (lf 35737416622097)) (node (lf 132505178595529) (lf 8560036922513145774088) (lf 132505178595529) (lf 132505178595529)) (node (lf 3178789) (lf 1044939574134423612) (lf 3178789) (lf 3178789))) (node (node (lf 1187857) (lf 1116971880478523408) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 1080958476085477420) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 97860561813516) (lf 942187) (lf 942187)) (lf 3473761)) (node (node (lf 352291) (lf 756688303369289752) (lf 352291) (lf 352291)) (node (lf 69823216607263) (lf 954868679756480558) (lf 69823216607263) (lf 69823216607263)) (node (lf 16174915757) (lf 792723702961012772) (lf 16174915757) (lf 16174915757)) (lf 864780748853870616)) (node (node (lf 128105521160357) (lf 1144006672784883742) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 1144046255204073530) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712130743) (lf 6789203553321033809962) (lf 16712130743) (lf 16712130743)) (lf 13086654510))) (node (node (node (lf 40134926082057) (lf 9371630615761105649680) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751766673) (lf 819747494782418984) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368581) (lf 828737102253850632) (lf 14564368581) (lf 14564368581)) (node (lf 3326251) (lf 1071961173509652542) (lf 3326251) (lf 3326251))) (node (node (lf 44533509398541) (lf 9371765723749927010320) (lf 44533509398541) (lf 44533509398541)) (node (lf 106115288719513) (lf 7822239236948668891180) (lf 106115288719513) (lf 106115288719513)) (node (lf 7449944167) (lf 6272640660667535507470) (lf 7449944167) (lf 7449944167)) (lf 3506545)) (node (node (lf 94569074278532) (lf 9150359763266782461976) (lf 94569074278532) (lf 94569074278532)) (node (lf 35738222010417) (lf 900825483422728244) (lf 35738222010417) (lf 35738222010417)) (node (lf 140203773452495) (lf 90168543903780) (lf 140203773452495) (lf 140203773452495)) (lf 13086703646)) (node (node (lf 128654404575394) (lf 105557411610654) (lf 128654404575394) (lf 128654404575394)) (node (lf 5302231115) (lf 9371873836529263165504) (lf 5302231115) (lf 5302231115)) (node (lf 16712016089) (lf 855777396279197738) (lf 16712016089) (lf 16712016089)) (lf 107215269134388))) (node (node (node (lf 110511187435657) (lf 756683905322778640) (lf 110511187435657) (lf 110511187435657)) (node (lf 12215279778) (lf 9150404808059149271080) (lf 12215279778) (lf 12215279778)) (node (lf 729173) (lf 1044909888931430408) (lf 729173) (lf 729173)) (lf 3178813)) (node (node (lf 1745049) (lf 8855337954478412857360) (lf 1745049) (lf 1745049)) (node (lf 33539064487979) (lf 7527172396562072010796) (lf 33539064487979) (lf 33539064487979)) (node (lf 62129453998121) (lf 855761998687207438) (lf 62129453998121) (lf 62129453998121)) (lf 3506559)) (node (node (lf 57727112241189) (lf 864774695634288664) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 864791188308705334) (lf 565315) (lf 565315)) (node (lf 62129454063665) (lf 6789194543922755797030) (lf 62129454063665) (lf 62129454063665)) (lf 878296496611885096)) (node (node (lf 96768634470564) (lf 864791188308672542) (lf 96768634470564) (lf 96768634470564)) (node (lf 131405666967751) (lf 9150539935839179931724) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204243271870) (lf 1044931877553012784) (lf 140204243271870) (lf 140204243271870)) (lf 105564055535674)))) (node (node (node (node (lf 2483101701) (lf 1116999922857476160) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585039) (lf 918844280247222302) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843418185) (lf 6789140484234552836104) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244301) (lf 855785088431390776) (lf 3244301) (lf 3244301))) (node (node (lf 25840603766799) (lf 7822194185559232315408) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015642841255) (lf 9371900844932887904296) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 828755793682972684) (lf 1007691) (lf 1007691)) (lf 3473749)) (node (node (lf 4228112399) (lf 83566373617688) (lf 4228112399) (lf 4228112399)) (node (lf 35738356146207) (lf 105557411659822) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925227) (lf 6789167521225479897124) (lf 1925227) (lf 1925227)) (lf 1080953530431176720)) (node (node (lf 92919941079177) (lf 9372062965723380514840) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 918839882200645690) (lf 13490512007) (lf 13490512007)) (node (lf 2040051) (lf 7674701309857208188966) (lf 2040051) (lf 2040051)) (lf 878307491996762156))) (node (node (node (lf 10134560903) (lf 684626310210977808) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446957) (lf 1144050653250650142) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 7010528434717234380808) (lf 132505178579089) (lf 132505178579089)) (node (lf 3309861) (lf 1044942872669356092) (lf 3309861) (lf 3309861))) (node (node (lf 44531361898509) (lf 864770297587728400) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279136297) (lf 94561892728876) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 114354578489356) (lf 1892547) (lf 1892547)) (lf 3162467)) (node (node (lf 1400995) (lf 8855193843688383250456) (lf 1400995) (lf 1400995)) (node (lf 139650863194294) (lf 1080973869248479278) (lf 139650863194294) (lf 139650863194294)) (node (lf 69826572574799) (lf 801730902215770148) (lf 69826572574799) (lf 69826572574799)) (lf 1080953530968047640)) (node (node (lf 128104984289417) (lf 94561892663326) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 7822320312737077985344) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114783927) (lf 8781451913285289263146) (lf 17114783927) (lf 17114783927)) (lf 107215269134382))) (node (node (node (lf 79791760605869320014209028) (lf 79168327106576) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 132504104607913) (lf 1080956277062221864) (lf 132504104607913) (lf 132504104607913)) (node (lf 974937) (lf 855758700152324104) (lf 974937) (lf 974937)) (lf 3178801)) (node (node (lf 5436219409) (lf 1116971880478621712) (lf 5436219409) (lf 5436219409)) (node (lf 136901614297241) (lf 864785690750566444) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577798375) (lf 6494019603950962294798) (lf 16577798375) (lf 16577798375)) (lf 3424633)) (node (node (lf 88859811120682653817520134) (lf 900803493190025240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862567473) (lf 1080969471201902644) (lf 70922862567473) (lf 70922862567473)) (node (lf 1144046262788374734) (lf 8560172045895129923620) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 112161125400606)) (node (node (lf 33538393350187) (lf 139646432821278) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344237589254090412032012) (lf 9150666030031676768320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523833403) (lf 1044928580629102634) (lf 8523833403) (lf 8523833403)) (lf 136350381572148))) (node (node (node (lf 7379382255801213173892) (lf 7084306408210998558736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638579237) (lf 1080956277062320168) (lf 31339638579237) (lf 31339638579237)) (node (lf 729161) (lf 747687700647411724) (lf 729161) (lf 729161)) (lf 3375425)) (node (node (lf 3691192343) (lf 7822338300747308433424) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751533025091626) (lf 9150485875051465343020) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 108807456308923179341512744) (lf 1071934784022216718) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 107212047630352)) (node (node (lf 31338833174537) (lf 7379562404179991855128) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 1144014369366425654) (lf 46734412161093) (lf 46734412161093)) (node (lf 13577380161132323012656) (lf 8781442903887011250214) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 92369915953192)) (node (node (lf 61026184060971) (lf 1080963973643681822) (lf 61026184060971) (lf 61026184060971)) (node (lf 114363102445710) (lf 9372026969911710318676) (lf 114363102445710) (lf 114363102445710)) (node (lf 8658083953) (lf 8560226095687728234544) (lf 8658083953) (lf 8658083953)) (lf 116561319460922)))) (node (node (node (node (lf 4630814725) (lf 927851487487967304) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1117002666804314142) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 8560027915313891016712) (lf 62127843418129) (lf 62127843418129)) (node (lf 3211535) (lf 101163660181560) (lf 3211535) (lf 3211535))) (node (node (lf 81605370723237347941498886) (lf 79168327237648) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653869361651925142) (lf 94561490026540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 936842186350477324) (lf 6241820749) (lf 6241820749)) (lf 3424599)) (node (node (lf 253977) (lf 900803493189894168) (lf 253977) (lf 253977)) (node (lf 34638576148511) (lf 131948911951918) (lf 34638576148511) (lf 34638576148511)) (node (lf 1958123) (lf 8560054952304818077732) (lf 1958123) (lf 1958123)) (lf 89620398456856)) (node (node (lf 128104984289447) (lf 819747494782369822) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 1116998268757737530) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 1044926381605847078) (lf 2023543) (lf 2023543)) (lf 954870334929666092))) (node (node (node (lf 11208351879) (lf 684626311687372816) (lf 11208351879) (lf 11208351879)) (node (lf 91880723694654925561987088) (lf 774711498777133096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080978823360118928) (lf 792708305234821128) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227943) (lf 1071971067906097212) (lf 3227943) (lf 3227943))) (node (node (lf 3288473615) (lf 1080943082922737680) (lf 3288473615) (lf 3288473615)) (node (lf 66524816023605) (lf 1080958476085526572) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 114357799878668) (lf 1925283) (lf 1925283)) (lf 3309929)) (node (node (lf 88253503491431971867082756) (lf 6715389545532692463640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 1144050653250650158) (lf 1581121) (lf 1581121)) (node (lf 110621361578709332567834670) (lf 8560118002699601379364) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 94568939094046)) (node (node (lf 8560081976655523119240) (lf 927836086473162782) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119311039013001) (lf 7600977398250670227520) (lf 119311039013001) (lf 119311039013001)) (node (lf 13872528070710259417176) (lf 855777391849996330) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 131952334995502))) (node (node (node (lf 92919001325703) (lf 900799095143383056) (lf 92919001325703) (lf 92919001325703)) (node (lf 1080969475564863656) (lf 900812289283096616) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777863) (lf 1071931485487333384) (lf 1777863) (lf 1777863)) (lf 3162419)) (node (node (lf 114910844559497) (lf 7600923328666862616592) (lf 114910844559497) (lf 114910844559497)) (node (lf 136901614182553) (lf 1116987273641410604) (lf 136901614182553) (lf 136901614182553)) (node (lf 16040911047) (lf 7674611224670521081870) (lf 16040911047) (lf 16040911047)) (lf 3187075)) (node (node (lf 1035927981128999074) (lf 864774695634239512) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8657575993) (lf 1117002666804314164) (lf 8657575993) (lf 8657575993)) (node (lf 70926084202601) (lf 1071946879858491428) (lf 70926084202601) (lf 70926084202601)) (lf 116561319460894)) (node (node (lf 33538124898317) (lf 109955995041822) (lf 33538124898317) (lf 33538124898317)) (node (lf 13960323268) (lf 7822338331533634011208) (lf 13960323268) (lf 13960323268)) (node (lf 14093889002893577470014) (lf 801737499285536816) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 864791194952532022))) (node (node (node (lf 7379454317793767399556) (lf 7822176171160722800656) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339772796967) (lf 7600923341861002149928) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 828752495148040204) (lf 8120901657) (lf 8120901657)) (lf 3227973)) (node (node (lf 12282159239) (lf 7822347307946563190800) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977645) (lf 9150503889449974857772) (lf 35738221977645) (lf 35738221977645)) (node (lf 136904835915977) (lf 936826796409225230) (lf 136904835915977) (lf 136904835915977)) (lf 89619861717008)) (node (node (lf 26940786647049) (lf 8855301930079440338968) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194321) (lf 8560090982201348735014) (lf 16175194321) (lf 16175194321)) (lf 1080971124227833896)) (node (node (lf 34637904994319) (lf 109955995090974) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 765686706262343688) (lf 1712209) (lf 1712209)) (node (lf 8658034753) (lf 8781478939281100046386) (lf 8658034753) (lf 8658034753)) (lf 136352529055802))))) (node (node (node (node (node (lf 1335429) (lf 918841539252813888) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 900825483422728222) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 6272532570977943535624) (lf 5436465225) (lf 5436465225)) (node (lf 3514795) (lf 97865125298226) (lf 3514795) (lf 3514795))) (node (node (lf 9887652990688889487364) (lf 774698304234946576) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407757334) (lf 7822320299542938452008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564270233) (lf 1071946878649925644) (lf 14564270233) (lf 14564270233)) (lf 3457357)) (node (node (lf 10268893321) (lf 9371900831738748370960) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244535) (lf 8855392013067104190508) (lf 35738356244535) (lf 35738356244535)) (node (lf 132506789159081) (lf 747687702123823140) (lf 132506789159081) (lf 132506789159081)) (lf 89619861815312)) (node (node (lf 31339370061833) (lf 8855355973274968883224) (lf 31339370061833) (lf 31339370061833)) (node (lf 918844288368394372) (lf 7822338321638029361206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175145169) (lf 828753599491670054) (lf 16175145169) (lf 16175145169)) (lf 94568939159596))) (node (node (node (lf 1613957) (lf 954875284275494988) (lf 1613957) (lf 1613957)) (node (lf 35737416622121) (lf 1144026463994478622) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858317001) (lf 747672308961034248) (lf 114912858317001) (lf 114912858317001)) (node (lf 3440927) (lf 1044936277210497080) (lf 3440927) (lf 3440927))) (node (node (lf 113259362508934) (lf 918813493921431568) (lf 113259362508934) (lf 113259362508934)) (node (lf 35737953558581) (lf 918828887084220460) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 855780690384781324) (lf 843877) (lf 843877)) (lf 3375457)) (node (node (lf 532497) (lf 1116976278524903448) (lf 532497) (lf 532497)) (node (lf 34638307647519) (lf 900825483422728238) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925293) (lf 7010555471708161441828) (lf 1925293) (lf 1925293)) (lf 107212584681496)) (node (node (lf 97318121808009) (lf 954855485616750622) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 1080976068271767610) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130803) (lf 7010555475006696325162) (lf 16712130803) (lf 16712130803)) (lf 1144008874291871788))) (node (node (node (lf 22541666230281) (lf 7822104113566684741648) (lf 22541666230281) (lf 22541666230281)) (node (lf 106114751766697) (lf 9150359772062875484200) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544200349672429731908) (lf 801715504489578504) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3195179) (lf 7674728344649111994430) (lf 3195179) (lf 3195179))) (node (node (lf 44531361882121) (lf 7822239221555506102288) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023577) (lf 7379517379178834346028) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 7010501416418004992014) (lf 7047258181) (lf 7047258181)) (lf 3408241)) (node (node (lf 94569275629730) (lf 7600833261072361553944) (lf 94569275629730) (lf 94569275629730)) (node (lf 70922862583865) (lf 105557411708980) (lf 70922862583865) (lf 70922862583865)) (node (lf 140203907735783) (lf 936838887815741476) (lf 140203907735783) (lf 140203907735783)) (lf 100066497314846)) (node (node (lf 90067113590792198824411146) (lf 3490037790) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262138234951729288) (lf 7822347334334842257472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13872528070709319761976) (lf 93467078787114) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 107214597963828))) (node (node (node (lf 110510650499205) (lf 1116971880478392336) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439284441139) (lf 7084369471799921393704) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023575) (lf 8560226073697495678984) (lf 2023575) (lf 2023575)) (lf 3522871)) (node (node (lf 936845489248256136) (lf 7527172381168909221904) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1116998273120665752) (lf 8855301941074556616748) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1908841) (lf 828740400788733966) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 26940786663461) (lf 8855256894083166552088) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953567416) (lf 1117024657037197364) (lf 12953567416) (lf 12953567416)) (node (lf 62129856716849) (lf 7674611237864660615206) (lf 62129856716849) (lf 62129856716849)) (lf 139648916504606)) (node (node (lf 11879686315) (lf 136347495333918) (lf 11879686315) (lf 11879686315)) (node (lf 12322785372643846045710) (lf 9372026963314640552008) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 17114775790) (lf 855780690384879664) (lf 17114775790) (lf 17114775790)) (lf 1080971125167358006)))) (node (node (node (node (lf 106663500628100) (lf 1080969474624847936) (lf 106663500628100) (lf 106663500628100)) (node (lf 34637770711055) (lf 1080969471201902622) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465169) (lf 6125057697579801018376) (lf 5436465169) (lf 5436465169)) (node (lf 3326217) (lf 8560226096787239862322) (lf 3326217) (lf 3326217))) (node (node (lf 9887797121270128132100) (lf 7379472327789397770256) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505339063) (lf 8855355982071061905448) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007709) (lf 91263491948556) (lf 1007709) (lf 1007709)) (lf 3490127)) (node (node (lf 14563877001) (lf 756688302966554648) (lf 14563877001) (lf 14563877001)) (node (lf 35738356211759) (lf 9372026947921477763116) (lf 35738356211759) (lf 35738356211759)) (node (lf 1080992019110232232) (lf 747687706687225892) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 918841536031588368)) (node (node (lf 89464347826477860678582280) (lf 9150539907251877609496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302198343) (lf 9372026953419035902006) (lf 5302198343) (lf 5302198343)) (node (lf 1085498367650955440) (lf 1044926379994873894) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 94568939208748))) (node (node (node (lf 2617319431) (lf 1117024662070427760) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688721) (lf 1144030862041055262) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858284177) (lf 747672313524437000) (lf 114912858284177) (lf 114912858284177)) (node (lf 3195173) (lf 1071961172301299772) (lf 3195173) (lf 3195173))) (node (node (lf 9346855575561) (lf 1143993478645399568) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558569) (lf 1116987273641312300) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 101159096745996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490145)) (node (node (lf 417827) (lf 756688303771942936) (lf 417827) (lf 417827)) (node (lf 96114251527134608856891438) (lf 1080969471201902638) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1679533) (lf 801730897652367396) (lf 1679533) (lf 1679533)) (lf 878307490654584856)) (node (node (lf 128104447385737) (lf 94561087356958) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 1144050653250650170) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114783987) (lf 801734196187250730) (lf 17114783987) (lf 17114783987)) (lf 100066497314862))) (node (node (node (lf 79790579942186610048679940) (lf 756683904920043536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 132504104607917) (lf 864783491727212584) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777877) (lf 7674674271766769500168) (lf 1777877) (lf 1777877)) (node (lf 3457327) (lf 8560226106682844512324) (lf 3457327) (lf 3457327))) (node (node (lf 3288473609) (lf 864770297587777552) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 8855256905078282829868) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274535) (lf 6494001589552452780046) (lf 7047274535) (lf 7047274535)) (lf 3252619)) (node (node (lf 1368103) (lf 9371720692151699734552) (lf 1368103) (lf 1368103)) (node (lf 4362575929) (lf 918839882200645684) (lf 4362575929) (lf 4362575929)) (node (lf 9372026984762366017742) (lf 7674701308757696561188) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 105564055535646)) (node (node (lf 15704875170) (lf 109955994992670) (lf 15704875170) (lf 15704875170)) (node (lf 1679437) (lf 8855392024062220468288) (lf 1679437) (lf 1679437)) (node (lf 16712016057) (lf 8560172049193664806954) (lf 16712016057) (lf 16712016057)) (lf 116561319460916))) (node (node (node (lf 110512261177481) (lf 756683905725431824) (lf 110512261177481) (lf 110512261177481)) (node (lf 133053122240674) (lf 9371765736944066543656) (lf 133053122240674) (lf 133053122240674)) (node (lf 5973385289) (lf 765690004797243404) (lf 5973385289) (lf 5973385289)) (lf 3277117)) (node (node (lf 1745029) (lf 9150485859658302554128) (lf 1745029) (lf 1745029)) (node (lf 34638576115755) (lf 7600959372857044434988) (lf 34638576115755) (lf 34638576115755)) (node (lf 66527500509225) (lf 882783596854083598) (lf 66527500509225) (lf 66527500509225)) (lf 3539327)) (node (node (lf 31339370061863) (lf 1080947480969297944) (lf 31339370061863) (lf 31339370061863)) (node (lf 1614019) (lf 954863182198292534) (lf 1614019) (lf 1614019)) (node (lf 70926083956785) (lf 792724797909237798) (lf 70926083956785) (lf 70926083956785)) (lf 92369915854888)) (node (node (lf 26941189349415) (lf 900819985864507422) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 9371900864724097204300) (lf 131405666967695) (lf 131405666967695)) (node (lf 70927023808625) (lf 1071953475719888944) (lf 70927023808625) (lf 70927023808625)) (lf 107215269134394)))) (node (node (node (node (lf 4630585349) (lf 1144019869408149568) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 927851479636181022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388905489) (lf 738665109706276872) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293453) (lf 936849882932019256) (lf 3293453) (lf 3293453))) (node (node (lf 43433863553039) (lf 8855211853688846254096) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642742935) (lf 9150666016837537234984) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558312547454173258) (lf 93462515236876) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3490133)) (node (node (lf 1288063580368977934) (lf 819738698689265688) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 69823350956079) (lf 109955995041838) (lf 69823350956079) (lf 69823350956079)) (node (lf 7449960491) (lf 765702100633337892) (lf 7449960491) (lf 7449960491)) (lf 1080971122617221136)) (node (node (lf 128104447402149) (lf 774711497837576222) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 927847081589604410) (lf 15503843527) (lf 15503843527)) (node (lf 1990869) (lf 8560145025396877279270) (lf 1990869) (lf 1990869)) (lf 900814494413422636))) (node (node (node (lf 11208302727) (lf 6198790635077291409424) (lf 11208302727) (lf 11208302727)) (node (lf 35737416572945) (lf 774711497971826728) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178546321) (lf 7674611221371986198536) (lf 132505178546321) (lf 132505178546321)) (node (lf 3326245) (lf 1071964470836232252) (lf 3326245) (lf 3326245))) (node (node (lf 1140973577) (lf 918813493921480720) (lf 1140973577) (lf 1140973577)) (node (lf 66524279136281) (lf 864785690750517292) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 127550328635404) (lf 1892515) (lf 1892515)) (lf 3228003)) (node (node (lf 1466531) (lf 9150341748868272947224) (lf 1466531) (lf 1466531)) (node (lf 17047224511) (lf 1080976068271767598) (lf 17047224511) (lf 17047224511)) (node (lf 69826572574767) (lf 828752495416639524) (lf 69826572574767) (lf 69826572574767)) (lf 1080971123154092056)) (node (node (lf 128105521160329) (lf 864785690750451742) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 8855337980866691924032) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781943) (lf 801734200750653482) (lf 16577781943) (lf 16577781943)) (lf 109964249595950))) (node (node (node (lf 84122371432583) (lf 819734300642754576) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030800529) (lf 1116985074618056744) (lf 132503030800529) (lf 132503030800529)) (node (lf 974919) (lf 882780298319200264) (lf 974919) (lf 974919)) (lf 3211569)) (node (node (lf 97316511015049) (lf 1143993478645497872) (lf 97316511015049) (lf 97316511015049)) (node (lf 106115288604825) (lf 900814488306401324) (lf 106115288604825) (lf 106115288604825)) (node (lf 15638257863) (lf 6789167509130851991566) (lf 15638257863) (lf 15638257863)) (lf 3449251)) (node (node (lf 100616656707719) (lf 1080947480969199640) (lf 100616656707719) (lf 100616656707719)) (node (lf 8657575997) (lf 1116998268757737524) (lf 8657575997) (lf 8657575997)) (node (lf 1144046262788341966) (lf 8560226089090658467876) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 112163272884254)) (node (node (lf 26941055131661) (lf 100059182432286) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052440094493458444) (lf 9372026958916594040896) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2089087) (lf 6789203556619568693296) (lf 2089087) (lf 2089087)) (lf 136352529055796))) (node (node (node (lf 7379454313395251101828) (lf 7379454313390888255504) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538661834789) (lf 1116985074618155048) (lf 33538661834789) (lf 33538661834789)) (node (lf 991321) (lf 765702099425329164) (lf 991321) (lf 991321)) (lf 3522881)) (node (node (lf 3691241495) (lf 8855355968876922372112) (lf 3691241495) (lf 3691241495)) (node (lf 35738222026805) (lf 9371846803936382615596) (lf 35738222026805) (lf 35738222026805)) (node (lf 108807751488355205487591464) (lf 78073915998222) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 756694357259911184)) (node (node (lf 57728185999399) (lf 7527136356769936703512) (lf 57728185999399) (lf 57728185999399)) (node (lf 55531042054213) (lf 7379562420672666271798) (lf 55531042054213) (lf 55531042054213)) (node (lf 111225898279995991730552880) (lf 6789203551122010554406) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 864783498371137576)) (node (node (lf 34637904994343) (lf 1116992771199516702) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855844044942) (lf 9372063014101892137072) (lf 130855844044942) (lf 130855844044942)) (node (lf 8658083905) (lf 936845488106897456) (lf 8658083905) (lf 8658083905)) (lf 131952334995514)))) (node (node (node (node (lf 1122437) (lf 954873085252239432) (lf 1122437) (lf 1122437)) (node (lf 26941189365801) (lf 1144024264971190302) (lf 26941189365801) (lf 26941189365801)) (node (lf 7583965257) (lf 738665114269679624) (lf 7583965257) (lf 7583965257)) (node (lf 3424537) (lf 7674701319752812838968) (lf 3424537) (lf 3424537))) (node (node (lf 81605370723245044590043146) (lf 819734300642885648) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 9076626847213796245654) (lf 819749693805674540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1056861) (lf 1044928579017981964) (lf 1056861) (lf 1056861)) (lf 3473751)) (node (node (lf 253969) (lf 918817891967811608) (lf 253969) (lf 253969)) (node (lf 69823216705591) (lf 100059450884142) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925291) (lf 8781415881189735350308) (lf 1925291) (lf 1925291)) (lf 107212584501272)) (node (node (lf 101716168335497) (lf 92362869375006) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 1144019866924613690) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523817079) (lf 1071947979370119206) (lf 8523817079) (lf 8523817079)) (lf 1080958479508570156))) (node (node (node (lf 11208417415) (lf 6715299469142098378768) (lf 11208417415) (lf 11208417415)) (node (lf 91882494649641645491191848) (lf 7084324435803647606824) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080978823360086160) (lf 7010555456314998652936) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3309863) (lf 114357799878716) (lf 3309863) (lf 3309863))) (node (node (lf 5435957263) (lf 1116971880478572560) (lf 5435957263) (lf 5435957263)) (node (lf 31339638497305) (lf 1116987273641361452) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990851) (lf 127551939608588) (lf 1990851) (lf 1990851)) (lf 3342697)) (node (node (lf 88255274378863047984037892) (lf 774702702684110872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356260921) (lf 100059450884148) (lf 35738356260921) (lf 35738356260921)) (node (lf 110620845065368920025317422) (lf 8781478931584518651940) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 107213926793246)) (node (node (lf 8560118005452542083208) (lf 954857684640038942) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035209) (lf 7822338327135587500096) (lf 128107132035209) (lf 128107132035209)) (node (lf 13872528070710259417144) (lf 882798990016872490) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 131954482479150))) (node (node (node (lf 110511187370119) (lf 918813493921300496) (lf 110511187370119) (lf 110511187370119)) (node (lf 1080961228892078224) (lf 1080956277062271016) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 2023641) (lf 74775381114888) (lf 2023641) (lf 2023641)) (lf 3359031)) (node (node (lf 96766755192968) (lf 7822284257551779889168) (lf 96766755192968) (lf 96766755192968)) (node (lf 864792845495894168) (lf 7379562415175108132908) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16040911015) (lf 8560054940210190172174) (lf 16040911015) (lf 16040911015)) (lf 3219847)) (node (node (lf 1035920284480454790) (lf 918817891967991832) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8657575985) (lf 954875276826345524) (lf 8657575985) (lf 8657575985)) (node (lf 62129856913489) (lf 6494019617145101828134) (lf 62129856913489) (lf 62129856913489)) (lf 131952334995486)) (node (node (lf 33538393350181) (lf 112155286732830) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 8855355999663247949896) (lf 1695823) (lf 1695823)) (node (lf 14093889002893577404478) (lf 828759092486406192) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 878307492667850806))) (node (node (node (lf 1006739467) (lf 8855193839290336739344) (lf 1006739467) (lf 1006739467)) (node (lf 34638307680295) (lf 7822284270745919422504) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 90163980304396) (lf 14564368585) (lf 14564368585)) (lf 3342661)) (node (node (lf 100065759912070) (lf 8855364976076177129488) (lf 100065759912070) (lf 100065759912070)) (node (lf 11658630518499585720364) (lf 7822347323339725979692) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 136904835915945) (lf 6272640672762163413028) (lf 136904835915945) (lf 136904835915945)) (lf 89619861766160)) (node (node (lf 57727649128485) (lf 9150449835259330035736) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 8855301946572114755638) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175194289) (lf 801732001727397926) (lf 16175194289) (lf 16175194289)) (lf 1116985077504344104)) (node (node (lf 61027123601455) (lf 116553870163998) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523156041) (lf 792708304429219848) (lf 44535523156041) (lf 44535523156041)) (node (lf 8657969217) (lf 828760196561436722) (lf 8657969217) (lf 8657969217)) (lf 139648916504634))))))
set_option maxRecDepth 524288 in
private def p27659 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131276dc51d0a613b6676c8a37148e17e424f8a45132e047c08e886b125609641b48a3d14720c1451d80f7146e291c72f865f0dca1a4476346778cf219da76cca3f0242265a76bc6eb0d1b1b2c3464e5f8b420ab472f4ed588ea107c2524ed389b2143a768c01f00ae003a767c2850cc71b5c331461f8dae187a2d3c5ab0b4e131233ac6750dc53b361068dee9d9710ac1ee46af8d621aba764c51d0af614c203ec39508d101ee03d800500f90a5626982949d8f03b4521844308da112a762c2671c0d3b062d485951d8128de51b89969c03099c7004a37946e29240908a3f0b521dac3b685e7023a24ac24482db0ba63b0e269851d1d113b062f38ebf8a86151c2624a37932e048451e8997064a166452184990886175451f846d023a24ac16d836b146e1b84349844a946f28fc3738a37023e21aa51bc259148a28dc2fa8ebd8a6e177a75dc2ab0509199e33c86669d73121428185d29d3b3a743494eb78d4e3ad637286e29d67169418985dc9d5f03ac0074eab87220f22750c26705e53a7637086e69d1b134c2f34e898b2a1312315c6b10c553a1e35786b10db519d63728674827f007409f464789c61384234426d8266138c136426b826609ac149846909c6191a135c13302ba0b842d5826a9d0312f4258803702bd188635886209cef3a043174e7389b23a82635c03d014531a626f855098c312142344c418b1213640ce850c8107145c10680830391300e26c819d1d311b0600680a28ce3028c01d84688cdf1b04337466d89a6154232ec083040a0722323c04102bd19160b68c2a84e304dc138460389aa1312300c36304c512b61ca800e869b0204047426f826e09ba197c07f0166021a181c1371d0d0bfe23f8468852b15ec287426d80820582135c4e308d1072e0138e72802304c44798c41002205947448ea5186e04b473b8193032e313c63381cb18b20d341358c6105d619c432286470c02180c32a823f047a158463484df180602cc606803d02c609ec197426b91e631040088e770326313c62c834d0396065c6338e8902ca09ac32286010caa31ac11f426b839639dc0988eab18920a5413641cb9d4a30dc4798eaf1d1a312474e8eb311e63a947578e8d189230dc13d812d1d120c0c0e584ad04d6197430082ff18b1072e7598ea5186e04b4744830318b2300c040866d03953ace4798c41002239dc0c98359189d3ac632c86bb8d9e1aea757ce771d4a30dc4798c41026207d40f98c69181a137c750c03d02c539de6018ea511e639dc1818ea11881184e36f86129d5b1b943684eab9d4a30dc0968e9d0ce13aa625c85509d4f02cc11e41ff83fe08fa752c1e902623a8e28f81cc9d4303a4064889c9d2f3a2c121401182623a5c008414b8262052a336c6450c020bfe33682fe87170dbc1c54e9f89a6143a74dc4d30a193a6601e815e9d1f184c740c6df0cad00460a38c370262316400882ed1d31004661b83030262052c0028e810022292a740cc3711e631040988e7703ea057c26f8c688023300c62c8011010204b418188f3188219c47408645046e18043088086860723a41818e8f18910c0e74d81e9060630dc74ec2ed18b118e636e86389d3704c40978e9984e231220a3c13103d2051a74bc1d1028d0c0e1818e93826200940a5463d826200a40a5430391d207a47498c370ce219143008e9511e631041818c588117032404546058c0a18f274ac1d111d13a4e7478c4911e63a547498e769d2b23cc62081311d22313c0c98c2b03f6155c6344e938326313c748c27318b13a1e2c9826e98d715ac635467191e63a1c620432f8cae19c411f832f0ab615842eb8c690a3a1542746cc371d1a3102747c13104e13a3673b81f1052a3182745c6390dba1952744cc0311e631040f18c58860719b4181835518d53a1e60181c78102075c0e34e858c763a0e36f86469d0302040ee82ff038e31943364e7f98ca184273ec36f00520e1a72bc36f00520e22632c6dd0c8923ce0f588e98262395a35bc39501e2121c1e446178d4a185a33ec6150c631b3c33e46238262051a0a2c13102890526098802902911486367863084e3164c13844238c0a1adc25744158a420732208c12d006208140a944058dca188a1a8c45b0c4e1b5c34e4347868e108c479841507fe23fa1a3c34711e623b420188e8868f0d1c5ef840517c10d1e20e841117b50cfe19f8e1f1c2e0d0c712433f868e38fc19f8e4a868f0d1c1a88e2a988b04dc13844238846105c2058be891e723cc47b840911cd30fe01784cf02a530e652384ed15e92f962b483a717c930d661a8c39187e082c6224c3983ea07c46324c35986230e40ff8c349cf7142c0e04e798a3e073a73bcc2b188207bc61b4e7593ba279c27489e4876f05cc0b38c1c87570edc1d58468879714842a943c5879611741e24e7386de11441c5414d82620532490c913012e2482347c487022513e635484f78dc21a4a253c4f9094e13da1eac3cd07a9181e303868e9ce30e4421383f49cdf0e441fc4e6d85b60b5c4d54e6b984230ec0bb8c428aaf14840e745558aae12c42aa4e6985aa399e24481129ccb18ac35886ec9cc714942624e618a4e131272fc26705091f1e3e387c50989397623e82b70b81396e72d8121024e219a72dca11023e238a72cce59142204744bf4e59824a04844934e57804a053272ac129027d) (q (ReplayFast.packedGroup 6 0x122416e8ae108ce044c55bc05d1d5d26de5628ae5093211b422584f70da61a443448ab715be1a4c4db8ae90be213bc1608aeb0b862a8c2ce85e6936f26dc3494ae38b5611a256ac3cd092d2b1656f8f57128126de572849908da112c3488f410f261e544a08ec115d6197c55b89b71da239a456282a90b4a0cac07b828504ce2b52551c5330a922b8c551838f1e7e0faa7afc38f0dbd2b86244850505ba174a446c6d515be2b9424c846d12823d74570844b09ee1aa42528421080e22347aa8ae29ebb12642368f5b88260dd47894f598142003a7abc421080e104c4468ae315c23d560758f5387123b2a7a8c03d02c53d3e2778eec9e4b16a42e94f0d8742139c1d28f2495cf1b5456f8ae515ce107c7868f411e9e1b545728ae70bea2bac520894115be107c24c846d1ea201ac73483329ea316a42f3853315ce2b7c34984ed08962a8c34a822b0d9215ca7a7c6d515be2b9c7a089b715ca11b424c8ed50d5213dc224837515c20dcc3538689083e3b2c571838f1e9e0fac04c8aa29e9f14cc29a8aeb1e9b16a42f34f4580d6044a7a1c02707151b5636a89411e8601b47a04f439e8a3d0a7a5c46702253d0e4a08f430a0e14a4075838b07893d2634686ac9e872504349852901d62adc7a18f45886e3d027a1cae11282121c572849908da3d1457482c108961a4427b86890da63d0c27385c30716167422b859f07862bac1c885e715c614cc7a3c4010dbd3d162818f4383960f1236acae50daa3d064db811f11193cf607c800e9cdf0e4421e46d595ce39bc36a8f0d95d217e473546d595ce39bc4a0806d093211b436a8ae11e1a17d457585a90bce14cc55181cb08961a443448f3d085e2b8c1e683e91e7f02644db4f3d890e0f0c1e284650b9e1a3a786cae71cde39ae24c846d09f11b565738e6f1282121c24c846d08661b5478684f705ba14243548e6b094939be4a087930f2a10347378ae31e77028475746d580da10cc36a8f0c9e7312cc2cd429b8536112a79bc6e709ee112a79ac03300e918a6346862880fb00ec03e4f3388f23c52798c3c71e5f118c2e94f2d892a176a2a2c4c50a8a0fca795c01f00e93ca62ea859f0be21772775c2b71dd53c9e1c883f49cd717d473585d29e4b00440e146d58daa3c8e1b98448870b008c1c24f2181fa003a78fc25701d23c7602c8065001d3c6e03780e89e3301bc24285091e113b5e76b83e49e2f0dd422483d30d0f1a1c34a4f15893213e2789c44909ee1aa42524f118c0e1b32748ce9118913bfe04980e09d7f14e41f54ea39caa39dc12244f9894a13e42254c3f84ae03a23e3c4df02c5189e2ea85dc8c4b189431384f70d3a11241c68efe8dcb00a40a646e19d7e179a36fc3cd07c91b7601383868daf14dc19485e08dab14241e246cf8c6a185c04846cb87220f02362c0fd0d8700e423446bf8d121a0a35bc5ef0d891ad600286b68d63165c3e3413f899604fa352c1331d451976095865c882b04d420a43b782e20eda33cc179187d071e09681c682a704ac0a941c9825a07221bdc36d06f50df61b6837c8897110c22541418252050209ec129027919ae33c866a8d431ac4350460b8d9e182a33dc6df0cf518be36f862e8d0f1b2c34346438d96190a34ec6d70d391a8e36b86d48d0b1b8434244978dca125a339c6730d851a7e33986be8cff19cc33f460d8d4a1832257c6dd095d186e36e861a895f1ad425744978d46125a22dc69f08b51a7634e845a8d431a8422d41558256055272ec5a11cb93bce2448ef29ce704cc7394083825a020a74cc1331d3139e609a8e789e1f137c1e54557826a155a1c1c36f07050e261b7838882c304cc0b041638266058a0afc13302bd0576099815c82b704cc0ad438586de0e121c3c36f070d073e09a81ce839b04d40e64c1b8022306a624c271189139a607d8e68980704cc6014f0d80da09740744f0b872611a2784c391085e0f22783c01f01e13c16259850c9d1b16cc7464ebf8b2e3afa4a0c941023a26da781c5231db93c061c884689dff0dcc1e14efd847615da77dc67506c11a0636b86809df3148c2624ef78b8a1b44371c6e50dc6177277ac5d5063e16942ee4ef38b5a0b542e94ef18a923bbe2f385eb0b6a0cca776c2b51dd716842e2444988861122774c51d1db93b9e27584ef15e50ea61c783a89dcb166455d4ec78f3a1e6c7604e6f8832107c2068ae115be39c45714e6b8b522baa524c06d086e039a523c18d183d1a5e35886968d131b9434446c58b3e1b12522c1351d451b1629b85770bc23ad4362440b89de11ec025838f08160ea2364c6cb0d91290e27585c4948316a42f44a3f8cbe1a9a51ccd73031a39aa329c6790ca50a1e0a88286946f10b473749978dd6193e365864e85371dac2e042998532119c14d492b87de02a2435c06d0d1d1a4e4cb8693023a24aa3b5c4f70da51a4e3b58483148612642438a41132e048451f8a3714720b3408f886b0eda291476a86a90dc21a4c24c8ec68edb09641b5476b932e048451f8a39059a047c43580fb0ed61db47688112946f28e451b8a470be22924771c5b5066217a276cc2bd0b8128f61428a3b85e61984334c6e10cd1111e2218375088d197e372865e947328ec4cb80f71db228dc52385a108ee28f418e8a39055a397c770c5c11d5b3ab432f4edf9d6a1b4234dc6e50d36116a76ec5af0b66) (ReplayFast.packedGroup 6 0x99c3c64f6f8f16099c3c747eb8fd639d612683688fd717a42f5851d14823e9c2d987ea8d0b17a42d985eb148207447d3851d0d0a1fae1b4857f0a62154c215845107b91a162f485eb1fd207443428fe51fde3f847f88dc71b7a14a43f58ee31ede2b140998d6504fe39d27b7c5e90bd63fa40e886851fca3fbc7f08ff11b8e14a43f58ee31dd6099c7b787ac9fe310542f54fef83a20ba41768fef03ca105464c4fef83a2105468c4fed9976076c6e34feb8fee1fe45624fe994823e9c0768fcf9f9e048c08e88589fcb14740e885310afe105463c4fe183a20bbc65881db0d0a350a7b7c31b038a36f23f5ca411dc63dbc3f487eb15893dbe5208f6f04ce1fec3fe8ac49fa33db41724f6f94821f543eb8ac49ea304141724f1f957e099c56e445b863a116a342c51d0d0a0532775c5f90fcd39d62fc87e4930f07144c34d119ede17125b8c1791a01261e10f8d1092bf17e45b846219f5e0c7431041f192be07c41018d6a92bf37640f78d7892b717e4706469b823e280a342c00700123b72310c6610cd20bc230fc4df1ea112467d58e54889b113420d8425130d11364248419108910d61e081b70785041616b810512b62452082c95b1eda0b6408289e70e8a1d0c2fc85f113ca1b844f4439f84aa0da2082c95b0596275c310836f08f2256c7b682d901ea279c3a1812310aa113435586a31dd604141bf8e75086a3c7a082c95b05b2279c23c862101ea3db40918855089a1aac3518eeb09ce1aa4342837313be126c08289dd1fca01bc78489e11fa20f341e9410592b6277c16c89e708f2188407a82a50596048c42a844d0d561a8c775861f0d4e1a241298fe1073a104c73a8105008a0e7c34d849101d2037c218809307ce278222dc31b138d113612982cb05b2256c7f0874306de3db4077844d12be0dfc4ee800f00b2116a4afc9df0936129420984191fa227744af89e49ed3141c7b4462182461882313c59f0c4d18864ad862110a93f9e24d84a48c430b2c7b6895b13ae03d412980ef08f20b6415289e70b42397436d86af0c42041402287450e86003c22d89dd1fba3ea44ef89e50917126c20c84a488b7037c074809301420ff44f084a5071e122c246845a9fcb11fc4ee4fe3826604c40de4fe193ce16844eb4fdf896a12ec2a94f8180ca03a24adc95b05ae0b2c7c5833b1f85257e283806f1ed1256e4af811d05ae3db4392872709363f7c4ad85a108ee0a9437089611f0210647b8495f85ae04744af8f8b04a614bc29281cd11d231e449d495b85ae0b2c4ad4fdf85b20b5c08e8962892b12541f24edf8b823b7c2ed4ed78a760e3c1e68ed70bc51b8678186e088b70f9c346845a9fbb10cc0744fdb885a15242c74fd989ea3f5e34f863687ab0dd41ea4fd58baa1b8a7e9c39901420fd27e8c9df080227827e7c919023e21027e6c4b90b353f2e17d8e069f5301bc7d44f8f8b3e3e3a7e4c0f71d9f3bd43338ece9f8f10dc0744fc5863a03dc7d786650c56045a7e1c25306d13f062648ea29f7f183435e4fbd87de10f27ddc3cd07d13ee61118ca49477099c18e8a3b1f5d3ede73c81ec9f6b14cc2f34faf81ee3eba7d9c59b1f6312e42984ebd81323af408b43d9893a0dd41ec495b823a256a7d7c31d1cbd3eb60e28dcc9f57148430a4fa98a0e324621b83c498f331e47d58fa91b4a07946484fab83a607840ef8c969f5307640ed8ca498f33ea46928c7903ba34427d4cfa918ee078c68b4fa983ae075463f4fa5800a03c27c4cf89065a0c8c4f54f8993920c9458f4f879f0e0c7c19589ca9f0f0c9c18d832914093db67c482d91f4a091c12982551f4e3e1c013859b097214c41ee83fd05b20b5c16582a51ed93e9e2f485910b353e967c483689f4704745024fa18b0e03a27cfcedf0b89170e36885c29f3b178475b84a48777127422543ad87760eb42344f9b89ae13542344f998932112a4c7c479131d3e5e3b5844a9f2b264c08e8a329f27270c7c8c11d12992da65b48b6b0bea2d9a7b6cf6b08ee3db408f811d109a25ac4238f8f8be23dea7b6cf6d0be23e362fc8a329edb11dc7b68f1510c53e2e08f811d10793e261b182d905963e1c002801f004e009419d859b096612e42c88163039e179c0de81ed0af614c42a9850b084e0f727c3c2d701e13e160ec81df1b553e0e2d286e38dc612925b4c5f90be22da27c0c5f91eff279408e89609efb167c2d088cc9ef7126414d4f7981ea397a7b6c123023e248c49284251e293dae7b68f6a9eef11c47bac49d05353dce24e85a105353dc62e08f6f9d0e12924b5c59f0b4225aa7b6c123023e249a7b5c84b023a219a333c6670ddd3b3e18f8e5e9d073b3c37446579d06195a7b4c391085a0f227b3c07105a203ec3474f65859e16b475c46e38dc61a9a7b1c4850a060f027b0c4d902c53c5e2378f169eaf14dc2f04ee9845e14dc2bb4ebd8c520faa575c5d506461772574c37307b92b9e2a483f295cb0dd47194adf86463af2280c50109892b162f48ee90bd52a8e33e837a936f14242e949418a121a4a35fc54d0a961312343c5a1055a170a1ecc4490d0e0f621eac49d07aa1a1c22443d78d7e0f5a446c2ad0b811b564a080ed0da91e561c883f28f2713ac16085c68dab223457386d515be2b9424c846d12821e4c3ca844b0d221a2456289b71e7e2ba42f88aeb15463d0678185e69e7f))) (q (q (ReplayFast.packedGroup 6 0x420608f8716a0ff095428281c0882f09341b543d9882e0f6283ec25506d541ee127836aa0f30b641b5507786e21fd62da87f4a0eb37a467781f31b7d208e1fe8f630a522076411840108262072411c823080e206a839c36f06e201b424383c2a0e310c48374833a0e217f42fb8832a0e320542f8881895cb0ffc572506f86e22b9a836cb71188634ac0b58d729ec70dbc1b88f62a0d33b2c1b5824d0a611f3e2fa85ff098a17e483484c50bea00243e788330b3203c416d906d06cd3ff616d85ad01f63bcc7348271053e068c7fe506d867641ae24483710b5a1fd607d84688f9f3b8c13781cf0f9e1d942cd80ed0fc7047439c47cf9dc600242d485991e9a03c429982db05060dac273905d043a1284251849f0ae61b1c27b844b0f9e1fd43ae87e3023e099c3898c7b049a1e72834c8151032412c833c5a906e21224234906581f6418e1998a40a0c304743a8505f83ce14c269fc0fb066534ce699905f1a7e09dc70d505f84ea09cc6a54e05801237f62cc80f09a6734cc6fe82791c0941760a682470295416e40383751019416623684a48d9710b4365445188a20e2282bc4ff0989415608e9053823e20e2828c12310a1413e19583251585413608f8842a09740843a85049823a25e2823d04110d1411608f811d1099410e08e896c91af235c18e88cca083048c494503f8246249281ec11f111540ee00280aaa037406c2f885f5167140e659985f1166134c64d0811d126519e60188d30825704ac33c50378962073281ac135039a12ec0075033824a2442818c4d902b90f5623d83d4a05f06bc816c021028940ae3068634a05312c42984d6183ae3582813c4df02c140967d5832ea04704743b05021823a1cba80fc8690616235a7fbcff71425407626f815ca0372cf480cc5f91675405e01e815aa02b0cb45cf501386320cac590501189b23ff2807c03702bd403601b815aa01700dc804c4d902bd401e80389ad064e29ba803c32d06522672802c39d0871400e23a8bb4a0030c64189830d13d53ffe7d580869ffb057c00684c49ff7185c0434ff986560c7c4fd4fe9805e3fa27fbc31d173d3fd626f815e82ab00bc0aa4edf9dbe213a7f9c517039113d62b084cd09e93fc601b800e9fdf10043714d2f800634ba7f5c103009d3fa626881529fcb0cdc14e4fd982a613d47d3c69f0c813b9e76f890f0246213a76fc11d023e20da32bc65704793a2e26f8e98850712242e94281850611641404e75890a122403c4107820e03fa705c01b06f619f40444e03802a39526ecc041007a0fd26d9c51f03ce07326d8c4cd1b6135860408d609b6313247ec8d7c9b43147426f857d07de154a6bec0191ca9358628b81f50482195e32b81c89a6307e41208d2f9d16054a689c0510cfe183a681c08103de07221f3c38f080e0f9a611c11d024225ea2f7c59f0bde176a5f4c4670bce17a426f829702c52f865f08bdf080e2fa2610c419081a107c5ed4be18802104c5f04c0f81b2110256fc035020e324a1ecc46f07b12b1623a84070949256e2ea8ade88a7103429a84530bb6115422b84a51e920f92229c6eb0dda1a3435783e508a612923d0c02307720e1a3c8c51f03d214c23bac83f023e245a342c59f1dbd07de27582b502a236120f8c1f1158a12ec2f581f706d215fc29882471dc60d9c5208fa701da0b920fbc5eb0a5e105429781f1158a00240a6852f0a521a1477181f7060631ea3b9c6c90d5907de0f88ac51dc61e8418181f1158a29043d286850f2217e46db8e0705d638320f8c6850bd604dc098813503ee31ec3ba857f03e21e0a0fbc3691cea07442f485b31482091c127850d0ee507c609a8133026e07c46d88d6103ee36823bac1370d0a29043d1879f12b61e3c771878b06361e0a3b9c685181e04d40988773043a1dd4609c1ed0d251dd60988133026e05fc0b98d028ee71a1409a8137026204cc3b98c131a2634bc6988d0304063dbc3d847739dc61dcc3ba8693184229043bf81370d0a3764706824f0bf21dea610c31b0edd304e6078007026604dc005816d1846060c039810d1aed303e09a8137026635f47018e0b1b660bac10187b087ab104c1ea4a5d94be13a452e4b7196e205fc0b9818b181d2dc65b8818502da30825b8cb71182532b669681e5195532a66548d49196e07846f64ca9995a32a40ef8c84995b07940f18d2a989705a46ad4c398d263b9c61c8b0c9847312c0c2816d1845312e6be816b1895324e00f807898f731ec6568daf03ca324a656c1d903b632b263dcd131a5e077463d4c839906351c0ed8cb4990707740ec8c829fc3370464e81e51a353dbe69882eb1a251c0e23b84190e05369e12c83689a4f37540ec8d5a99f305b40b98d2496e715ec286495f92be2dca3f5c935023a26a23f4cda71a4e07646f347db8f5e208420c881a8f5f107c20988288e0717e47b846b19ede1e1a342c5eb0a3a29047d386850bd216cc7718fe1158a1c0c35887870f921d0c295831d06d21f443ea8133048e1eac286877102a23f92381cee3148217a43428fa71fc22b1400587eb0b663dbc2958fe90fd21f6c38187e50e8e0da412380a30f5e14343b98095064213ac67c4fe99dc61a1452085e91f4e3f845628f6f0a5616cc1338feb0e960da43fd8133048e1ec4286877502a20c9c7f2c4eb1b2d3f86076836706d20b9408282470f22) (ReplayFast.packedGroup 6 0x3e7e2758f9ea1bb0e6423450db82b6057401f8646a1b3007c1c350d785da36ea86ac39505fd434e19d8368a1a304c409a81eca19f3ad484e50cd88be118414f50cb89d62a1a864c55b09d62972863c24706d5235e22f84610539230e46b83250656230a862c03300e529be2d0859f14dd430e6228298a1830d8c70e50bf8246215a855c4011fcd428e3488405022d428619d8da69f930ff40744fb382b207027b9cdc71b56077c6904f5b87220bfa78dc33106d13b8623b849b1eb539be0e28dc69cbf048c42a4bf59dc6241a5f3c3230dc52f8e489812310a52ea61928626970b024c7934b65966a215c5a1c11d107d2cd608f8123122d28fe2a48f40931b1f943f3800e8e6b1cd44c68a3f08ee126c5db8f5b01da2f3a51fc98d01da1cd4507898d179e121c1e7811f11c201b40758f1507fa10048578391179128a61e38e6f0789263639a8a0f023a25f2446c5a1111926267908f0090570fdc1fd839108811cd639a882b059a03ec076898914563c54209841b143621ac4324989859a03b477180fb093611dc08f898d10d628a45fa8ba913122f8a514c47709363d742258ba117ce2cd4348859f1d6a2baa4c6c8d31216240c192859f0baa3cdc2ee4989864a167c2ea84130dc520ae1e7882b13ea11dc4f282ad13123f9c1fe84130836100450d88651452121c036839101da03ac85749898b421aac35185c090571c0c2dc8477023e20ac0f88989131a0d8c0768111021204342cd84b3097216bc2f384690aa60fc406f498d879e105c0768fb2931322f446488d313070ab4770482b88ee260c41582a501da03ac088810d131226345c78f7317e9263623b849b079e167c4c68f7517163f245d4498d8fa22d245a1800f063a17541ca86e307fa42ba415c3cf01da03ac4c4848710d601b423280f9215e003c1fe8f15105526264c48be71eba2fd24c4c9891eba2e2c5d48fc916c926265c28ba11f922d6a4c1c8bd1192234c7e4890a926b104c476473593061cd4492875f0ec211f424d812310ca24d47718a330b3e279416190a3145603bc23f800f072a016c4e88a010baa2bac19186e90dc61a8c1fe85c509ce0f2249ac735124a27d407a8a0113ca3b3c7ca81f1060a39747568e5e8e6b1cd408e896708ee1684850896f126a1704368865f1f5e258249ac2a5056a28fc1b54735823a3b8c4c1899312de126c23b90a10b3e0c942ea85dd0dc61ba41fe84010d4626241c889610e6a0b0449a82531e350bd617d81c505e91cd639b87350b8a42ac273898d01de11fc007805b079128fe12989349307260c4928a1b08fa126c20984a50d561a8c51f8e5d13e928fe4c1892508fa126c50d8413094a1a9c75a8ee31466167c5008aeb13a1260e85f811d130625844b78967093611dc2098faf147e129285fcee31f2a04742cf898312de126c23b8413217b0c947ea50a1823a047c4244b7586220c2c5ba5001a002428450250bb8a723eea85cc00501453ed62ce8fb4a16f03bc00750b58b42167c5c150b386e211a26f0d0290a190d66090873c86a70e6421c434f82421d721a4c0f900850d1609b8133053d0d061a0834f068a0d646f34341868237841a98e1486830d241a08ddea1630c6418689d8a12b01b484a9084a1430c2c85050af87160f0a708cdd31c220bb471f50ad824e048443150ab88e217022e3c12700ab048442a40538dce19a4179400180a6000402a45bf8b7e11542e350a98da23ad482c4ee18b423b847d750a781f601ac852c2d102251d1e3a38749001d3c9e2178f26a14711f47ba4447893a111a850c307061a27e284fc121024e20d283fc06f1f8d404609990109f1f11dc7c7462184ce188278ac4771e29417e16c907ea027147c82f4ff986263fe27c4c32d2025340e0eb8d0297c330845f046d78b4a1b5a4c7c477131d3e1e7c485d71f0d41662f9909e97d3126482c4b7389a62dca09fc03f17d1041e01a8106825304a409f46a583ce1a9284fc5d5061a427224ac535092a177a84ec59f0bb915e676a841f0d5a1b242bc43e5880e0e3c1f243e7879a0f9a84dc371091216a423444538baa114a834c36f001212fc622876d097612d420b9069029a154c38187450ec21d643a085391a6542660378438a12f1c8c08e873e9ffb0fec21c470f8eda0dbc07684bb097e130c25a859b06ce3ff43875095896a14445b8850ca1271c0c39f509185b616a4141508f886641ca845c59f1fa9422621983dc8e1315441fd47038e121c0c81ac0ed0e4d1cce0d381448e4f12fc2cd47038e0642341b7908b07ba10cc2978709023a00240a684b50a16003481a87390e6e1cac3938723211217e417d8fed1ab51c0e845908d0e12002425d83710a62093420b8369054a03c4227811d0e721cdc399849b0e0616742d08469051a1ca2845d08b211b047408f86f2a1170024006852b206a0964004814d023a31e439150898e7213a4398508789361c0a836c2250d6d2dc621b9072876f2dc483683b71a1a05f4616508586de0dc424383c69fc3320c7f047098b320024384836b05b603c2841c5c908d1420619d83668e13002482e836f0b3212ec07882db20d60d9c38482590e1f41a419d8fdf1e991c2608f84bf188a166425d84c3096a1c4c38087090e0a11b424c8267089613dc35490830a5e14ac387908108321f3c82c50838012003481a8c7b0df5)) (q (ReplayFast.packedGroup 6 0x126c2dc838113122ec40138121216a11dc8a8841915d23dc41568f4a95d32ddc5ac402780da10dc574848705c2044c23290af004e0f0a5d8c989070211dc09080fb10d60a945d88bc5177e167c7bd4bb19312126c1c0806d090e03ec43582a508ee048407591231762167c7bb8bc708022f3685e8b9897632f4c77f8bcc96ef42f45a34a7982422d345dd8a7916ee03dc7678b9294f304845d8849b070226245da8c3f1dda29e261fc12107023e3c8948f15164f0ff45744a7d8702048453e806300ae01b44008803001d29f623b8381024229f45d88b4f164e30fc7768b790b420ab40768f7b177d30fe0908b2717820e045a78a7b0f2603b45df479388ee12643c94b27987e0e042dc910302422d3c53d82c108ee16d44c485e91de22ca45df8305177a126404c8f7b089611648514a7d8702048453e8b271dda262424d84770242454420c84a50d4e1aa432f84f71e960eec5a98faf17313d2e78a8b7c9ddb3d9c8538bb70906456c78a8bb4964f29f424d8121131229e4090915108ee126c20c84a50d4e1a2478a8381090e04840759123178e44345964a7988ee2d3453c8bb722b6446253ec4770702048453e8b27187e200c4008b4d16ee0ab42d086e11eea2ed2593c5b51ece179c7788533164d29f623b8381024216e453e827b05c21acc2f385330a922c9c243843710d611945b983c894fb11dc1c081210b72262477b8a7d22062dda53ec477024216d42f385e91de214cc1828b271dfe29f47764eff88023c52776c43708ee3ddc22c83bb1dfe1a42593c49b164e3bb45d94ef789362df42da85e71de22cb42998bc71ddb02642008fbb1e9212924c4c0ed070125d62ea8ef68d67117c7a5465389d63bb21c0c3810d660484329811d130225b4192852f0daa0cdc4a98a451f59194e090811d130225dc2cf849b083211dc32946b3824245641c091350242454412b811d130225dc359907f12e91ace24d859f024211dc2098653a17a25b21c0d135228a04844c4852f0daa0474397872d12ba25b423b915d12ea10cc0378fdd01c2254c10e8093064207147e289650b6a0e044bd865112f2103429c8be90432194c359465189320e441f986970a66194410c4381886611fc03e8380a2bb048420f915f09d2048429786d522ba10ac4bc822512a54576396872f0702016407080e912a6028410e8f1112f108961128f109313048423b811d12ee10647f386a70cbe1a248ae89751312457e78a897a931325744b68faf12ca16d4077847f12ee1cb43978953221a26244bc515d824204744bb841908ee3f9c35386890cbe2574396872f1dc225ec4b68faf12ca45744bc80ef221545768868952a2b7107c20c8bb0a28b44d4090914522b30474294897ca2af14a44085155880e2f228a2c12122a204744ae897722aa45144ba515588ee104c7f386a70cbe1a24778896d12f23ebc7af89650a66444a8a9c11d12e9454639a8bc0a26b44d409091550a5e1b548a885b905ce04748a98e1ca2ab048423b811d126625744bb849b0832446625286ab0d4644628a8d15112660b044ae515185860b2452d5135824244d48a881210a561b5408e915392ba0bec4b651518e6a2d545e08b9b05f614bc36a5135823a16e4173893312ba0b0470e4451804e1142021c15700850c461889134a29f19cc3204ef78b3e3bda867c6d1091e433a4c1c471130544c6756888ca20710dc8928467220644c28a6cfdd229714bc12e4b7586322dd28a4c7730aed451e0b88fe8a28b01bc61fc437187d450e14585e8850f03dc19382869e230e3c04c85391e2145062998f5ea207118c22f8507220544fe21583f4a27b0c84599513b880202647dd513989d213bc5405137823a25da574c06b187d1a5e3578697094a11241fe8ae8a2670b048994ebf871e3afa1c0c00f07020f727a7c48708660f2223dc47b1e9d3d861c483dc8373070c0dc80f91ec144d618a8b1e9f2f0dd47cb8f5f87fe3d7a899c4ef0b7d0dfe7d28f2a80b70dfc23f911700b60f0a0dbc1b701d13dc623b8f709e2315dc78883eaa2630b84435512f88f644b6274909ca2330b0488c50cb89d2432a53eca7d05822d42895cb5505822a02894cb4d058229e2880c4eb09d229e27cbd1011f2d2e8653884eb1741449e34b86509f2f11c424e84489ed301c47b44f0b8b6e3c2a3c9cf970f25449619985e89df709447e342c5858a0be41188efaa2470e4421790aea243445c1e3511f9d1a131288ece8d0a1542762cf83250baa427437486a30b79446e3028614a23313ac2df511786e212b2836c32d20d944563098608a22716d42f3511183a63532887cb4706422c52158c5a105621702886c403013242ea885c00f1e42055c02c80a10732010a77fc4051dfe045a884c6a30b7d18a62018099022e18a485d51078b2e3982882c24903d9440e03783c8a2031a3434a50ff835643f607483ef01bd43ee3238160a1f312d42854e73837239cc0e150f781f60d1485986c51d5d1c2625a837109761c2287ad00f02250a6e238829a9d0703dc74150f38066028a878c2a1053216c46224fc780da3f1a877c25306d5431e7b690c687670ed41d981c321db00a41c550eb8afa179a874ce8d0a19439e8738527039d439e74981eca1cb0efc28950e380de0702870ca4518f136ee6a08dbb03b238727cfc59f1f3e427286fc4bd0a61) (ReplayFast.packedGroup 6 0x1abc5f4915f14da03dc2d28a610f020a94142826714ed1e060768a93093203ac3c0877f0eda2a5c76a8a8b22c33cf4435515f81f60b34435876d1516107c54b4495865a295a1f5c5df0baa29da08aceb50d1214d41f5811509294576440811f1355427e2e389db023e22d2514d14d14521102826d09f209a246a8accc5f074a38e28a8c393078d45362428440846f453411b823b165d4536455823911452fde1d388ec932b26542ff85f717ed44862fe85f117ad1e7e3cf806d01da3db4347914d1eda03e48348eae8f3f03ac3cf4f43893634423cfc06d090e03b41268fdd1e8644841c9879f078d4486036824d1fba121c0768f43229a3bec2869120a29b0934868502ba05604a2688c4771a2144d60e181bb006e058a5a2c59f0b422d12743c47709d23b5474385bca193044c019801f001d41f6010814a9ac736046b181dd19192d6e082907c94bb432452e84ef16b51efe07b831d022d1d7e0168013015e014233dc4c702560dec33d863a8eb700cc0534607955e181c4d746c785b60dac36391290b124242363c2db06d60d9c363851d1e9a44d2363c5950ebe122436387bf0f9d1b1e3af82db06d603b425b8131026a453477190911e9a14cc2a9875b0d8e14c43c387e108561fce2518fe08fc31d0c08f86fe8eb70dac36384e7043a1d6c6d586950d92128c2b9475b826a04c409b879b0fc21fcc1338c7a8d8f139c25b800b043a093412380a30a1e0e441fa83fd0ae61b1c27b8dab0eb6047c3884daf85f607146d7475f84e21d7c28e9150a2ab044c0758f3ca2a33d348a65145823e225a3afc4890ebe1efe2d58aa50f3f12dc25a8eaf01f23e6a3afc2db06d645347718db322a23a2400580070ebe1efc3cf824d2289454616d90690e2e047c3b04e658262399482e514d85b6452e1b3913506d5451608f8714931b0aa40a882671aed1efe4c687bf0ff21fdc74447bf8f7e3a243de91410fa11efe3df87d38fa645060e282fb04ce36ba89acaa1067544a616d836b06ce1624779833a87d71a2475a83ea8437054410d51198a923d32887cdf71c4a05ec6ac510387e60fdc1cc80a2a17705fc6be50b5806207e40a94d239a4634f40b98d0495ab126c56a4f51867a17cc0134ae18b420ad414342e39ea20b8a1f5c3eb07d2115c7964493859a21aa1a8c49306a2045a553c28b154d2ac61d2837a955307a40a64aa78326056a552c2db05052a8616d80fb1cd216b47798271036a402c14f4a9f8b522b82303c6071493047449c46078f0a42d454f80f70c0e07c455885f1153a3b3c550478582421b52303caa1135e42d419d8a9d216a2a7c2d084770f0a1e0c7d782ad1f8a199432f811f0126181c36888850b8217e45568f03147e09642948a490bce2aa45539141154942d67718ab101f60b344d780ed155617c424c8aa117521bb408f86af110a1db44358aad1daa2a92851cb830bea2dfa83fc0fb0b5a0b541a250018016028a7e8cfd105c52dd620190ba88df2dd4800444788de111a76bc3ff1dad3dee2388f7a88a717d42294f2f88ba3cba7ddc8e30bfe24227d6cfad0bee17fc4854fad91ca17d44704f99833a098a7bbce91189d3dd60a581ec9e9716ac2e94f11801203c2732c0090989178627e85d2892b178422b849497b3172c234499597b217d45ea4991932a17d44c84b7796ee39945db4b77883e2dda77fd0570492070a776c42b01c536ae2368f988bdb14cc2f64c67801a0dc405183f4987f11dc7cc4bcd86422db2574c1dd1b552b9e57388d9084a2eda573c421083e23824c4c67b0d7117b62138794870316d419885ec844b10c4573402793120e041128625004e0484294806b179a0e7402b80631ea639946338eae844b262461f8ae90c4a0e740138381024214bc0758eed0daa3d4c1124eed87fa107c07080931dd930fe61f838115d218941ce90a70906009c090852f01d61b547a98e65044b08942748f15179d08967328f15179e2f1c1128b2c9ccb107c8aa4c3f870203b40908c3f07fa399478a8a7e9ccb009c61f842b07fa04843128ae922723c545e78b2d1cca2f1a77bcb1516a239961158f1098cf3c544064c3f95d2009c8a580e89763319c6ab816b1b35089620482248ca313a42bc462588ee30fc0138bb108660e04243806d15d226240908fdd0a5e087407086d50126399424c8eed0c4a3c54206844b09ee1b4c4468b6d16422dec19081c50ca118962218b41221e03dc2d08625022d3bb65bf8b551f8a2e6a732cb5316fa3f145cc4c3f87022ec40138ae900da3d9c8a64bcd90161f2c3bb8793101d2ec60908ae9176e26245da8381004e03ac78a8f5316ef10345d94ae98a52009a35bc22b0d6d29f61cb8468804f048423b898915d229f40138b79177e16841568f7a804f29f45748989004e0484209849b1dc22df415685a11ee129f64c48027024229f2574c989004e0e040908a7d15d2201c4028bbf16ee2f145d88a7b01d63c54203910b17792ec61608f8e96ef3c5420f840717823bc45de4ae988ee126c0138413024226247708ae917a6167c5e64ae988ee126c0138413094a1a9c344898902420e0453e8ee11016203413d8ef7179e2ba453f80eb165a44348858bc695d311dc24d8413094a1aac351913294fb2d3c7ae8b5294f3399408b402794fa048453c89891762009c5e28b4f16f22efc1568f8e804f)))) (q (q (q (ReplayFast.packedGroup 6 0x35e28a5d1710e421c8c3709154a207452c1668ee32206455408e91698be227128a5d1030bfa1b52881d10322961b52881c2cd1f2538061838e00873f45a48818a41073e1b548b5c5fd229545a61cf86d522420b74092916a873f440c16c81f1073e2c428aac94d0be2253a569cad10be22b4a881d16922060b5c1658f6d22aa45d419d51778be21e9a8bad0970dc245ce390811d0e792c468b98b110bea2c328b9c5f90be22c3a8aad15522e325342fc894aa2ab45548b7c5f922db04744e051038daa45a419982d10bfa440c4a6516985b20b748b4916b8e461c8436a85ff0bee252c760894ea2d30b6409286d49d8f16647635167824a253a8b2c94f22bb04744e25155823a270a8a5c121138544862fb85fd16212b961ce838315c9440e08d89c29f7f00b41d280511f7e129a856c51d0afe14c27ecd1030151042e59785fd0bee2ce47a68b3a806b00d40858072806305b426780311fb1421e0ce8ed2983b133c60e42e783620434173473380421cca7dac01307a22ac27d3c8d90bee23c27c1c3d111cd26264c484a69e6304845134f2d890a3cc277ec4850b5a0b4c4db49f593ea111a76bc50f1de53af620a8eee9cff16a47a685950ba6147482b4b8d89122e326ccc25300d6037a5c7c5d51f052e3616e811297132b1429d86a70d123ad479683e496ff3d1c7da869c93eb1a443448f5e92cf142467247e593ea39fc3f28967023a27d2567c4850ba523262428f008fcb1f94464811f13e91f963f289f48fcf3cf408947e58fca1f9c7688acf05b612248aa4acf823a259c090811f119203ac0768acf16fe2e345c487350be22e3c2cd85911f62179c12690c71717155c7ba4acf8fca1f9c00780ed1da22e2c6cc8f531ec20ff4567845f09122e3478a85f10a4a2e3c2cd8e878bce12cc2a94acf8fca1f9c76889f522aa2b3c5c682db1cff04845bf4acf8fca1f9c768800f22aa0a940768d991ec20ff45c58f8f1e2a2e3c2fe852f0a4a2dfc567814d039a07c41b18c789b3303e42198487222e457c7ee83c908d23e6c0d985cb0a19339624283c899bf0fbc2aa4ccd90fe17d44414ab1898e2ac2603c16502d2060c0c08ccd19be402c60349ab8186021a32ec4d10a2e081c4d544118c72319420884ab0cb9119622e84651f3606d41d8850e98e306cc2874c619b86363c1028cf2827304e46858179176104e609c8185176130760a98fa709e530267228dc7040e364a5ffc2bd0b3e17cc14d4bf580e21a3a590d09b10312c7e2758efc939317c40f889c4920f39fc0e44905977213b45ea4311862224144f5830913912416183830f139519f633e808e920702dc0588bfe8d8703e4361431186160c4247ecc09018631c247acb23139a0c74590427f85de080c13f8b1e91d7143c28685ad18c1237e70e8d4d02d2364a2c1c5831e9923460c081751a0d231e269851d0f9d22ee6c681691a8d22a60d4862290fb0fc405448638b023d32423c10d003e06c406b90c484d7436c148826a8a7f07ec29f45db8d123ad436f84570bb51c4e2fa859f1d0d1c4609d8c1c850f0aa414345c1871e3af217ac2f519ca457217ac5c1120a0bd485688df0be22fd217ac8630b82234408e88470e22241c19282f48e2342b477188de8b83218c8ae88c71176234418e887d120a3ebc7e285a1055a11dc32f86d10b821c4c38885f90be2240c4838a3f11fa0264454487da15a237c36382f585ea22a2029c26700a63bd217acce5120a234443182f5215a237c23b87130e223db4166887d1176231c5708fc501ee197c04c8ecf0da223f44838653147e240a17ad0ad11be23ac47a8ce5120a1c4c388836b05ea241c77188c70b4222544819087055a22ea44acf030afe179a17ad0ad11be23ac47a849b11a2218c672890508ee17542cf8ba90dc61b9c20c86691206093c44a82f51175339685688df05b633948a546efa1b63662178c6e70dd21bbc33486630cee0bc4890828086a30e3c04c83511dad44860f78360a19f01040af4ce599ca3b8c4634ce584f6218c46887130e2216a42f3859511761afc454826f04ce23f405480990d8e3392815ce6905aa03ec2d48f4d1de6165413884d3098a0a7c0d18e809477457c75748eba24240ac48388d10baa14a4481915d0bea14bc44a88bb11d209c443182fb064a458c4828477213a28ec86784eb118e23ac7b3887ca2c7381c6a6827505b638728afc0f900be1a3a867c4770b3e17d42748e87219e16f28aec847023a218a33ac6751de940ae8159121a15a237a2fdc5fb1be140ae454902b1dc6218c46888c70a5e225420a81c52242241445d862185f61882890c8c711a216541379141117540ae38887131b5f149476e85e692eb0c8c4ba4b6b89b23a62549c1d10a610586230829102c126564ca85f9224105861368161007e11a2545cb6b0bfa2d6253bc5890a1919e626881670cf129b60f4902e947b005c81580509357054c00181c8892b121c88b800f00be0f0a02dc43301de016c85b43eb87d624dc08e89aa87d726ac8ae8121150603b407583eb15363b8c5368a7714c2295c133859b0b22164c2f385571b5e1a4c1268f7487d712541f585f5152e1db429582a5059a1a4c5308a6d14ee1e062d280f705f617541338a3c87d712543c083eb15161db454b853714ad2a2e1668a6d1dea29da3c0c49501da2a4c37486ed0cc6) (ReplayFast.packedGroup 6 0x2b143538eb71eba201a75bd1570ea20454411cb2120ca2062404c75921ea04842cc91030eba202441190671d6e2fa2404c5990eba440c2448009097e0dc4006840d17d21a9c75a88090ed21fd413787470e8a0bdc7624809861a2022833c33d0012003483387691dea41ac3a3510389120cf41b885f70ed216a43fa912490471d641fe8407081e208c41090730e2d43d609281210e3d42862cc882c9ec710dc7b148098baa14d42ef4759a14220240908758a1c706bc83e50a18e061d6284bc2db0e1d20761fe9073103941561058b2499d30c2c5d64cc98bf22a62606cce91992060460650198356052a805c2671fb70aa41424f3983d622a278fcc3d14a302f4605495592aa24b40248a5092ab011c02589549dcb34d413c8dfe9d8f17c480c4ebb9eda0daa707cc1702e2341a6fdc46d0dc5375e0a88d7f1ad20bb46c945db8a6a176a6bdc31f0b4a35ec77a4dad82d237926bdc66701eb03d41338eba962316841568f7a92773ce42a947a99382270c27489b88b8314742a9439f826604c40dd435d86ba377a1acc5c1073e0d6436387a88ccb16b4234439f86b2448436a8b11073e19943b6893a8ccb35ec2f886649af70d6408f89c49af3148c7444d77853e338e0d1900a961b03ec581c271053d2bfe07d90f4955b03e408944fb8b5613ec2e94aab9556378c6c181671a752aae5558d2902de342a555c16902f635c22e0c5c10daa0d642fb91668cc330e43304a4980fe26aa49dc89b0be222622e0c5c106b20e7c4e289110bea27043b690508f4b12cc2db8c4505391e7608e89488b830d642e0811d129e17d44a545c1873e1db482a435986b217043ce86d5073e1db43d1d05520a224422e0c79d06b21b54771839f0b821e2c3c68d788b830d6436a85c10f3a1b1c30386c7088a1c9c3d2839f0f4624ec3b68941823e221a3d1c39f0f4635e249dc39f12761db481e493b873e3f1408f80990eda224c37c8a3e8f4b1114393839f0e7a35e23cec3590daa24ec363839f0b820d6436a879d0bf224ec4a08ee3088a1e8c3d2836b023e166c44c84b3097216bc07582530bce3b44007901d0aa63d641cc8348928317e436389c292771e742fc83590daa3b8c1cf893b138626bc4d889b3136a24447a6826705561054251812306060dac6fd885101b635dc671493b86b21b544a0893b14912506771868692770d643ce86d50bf23b8c1cf836b023a047c4a6893f10723d34129830312761a4c80e898c8f3b0d643ce8b0d0daa2b6c4e08aad1dc61f941cf8abd060629147e282ad04ce047c6bb88968f3b1b5436389c10f3704744a543598bfe0d6409089c086b345ac3cd83591d811e6e090873e8b830e7c2e0894116121e743cd85fd0bf21b546bc8b069283250455580ed22de452a555c9c3023a03b44a6494192820e7c3b68aab0dc21cf408f86f8955703b484b49418daa17f43d285ff161a1e8c37045c19e9a14cc52083050b520e7c76385950b323b94583879d0f3617fc35f86d515562bfc771840d159a0c0c4df8ad901ee18a42e0811f15f22bc417a84850866174c58189409aef36b40f982051bae35dc1298dda9563005c5584d79912a0daa6bac25321c535ae00680ff2165333e6c2817f1ad933064688c26987313dc6d54b0384ce0aa46fd4afd9ade33841028da495932b2449d4ad382a235e22e1c15122a912b60a88d5f1ade0bb46b5439f895a170c1cf82d505b6418a1cfc4ad0b9e0e7c2e184ad14823d345688ad30d26188c577c3b70b323c1a569cf4d14820d8c2bf825c95a30a2c80e4ac9823a26c2557c00701e1272614684688b87170c3d4c6d50bee04844e24797821a072c1e34687823a24f22e1c4ad059e0b6c2e18687129e20e42fa90a112951a1e8ae85c3095a0b3c2fa811d22da428442845c3824612b416d811f122112b62e184ad1132199608f89c2895b12b48818b1121421a1a2e1c5f1095a440c5888687067645a408f8da7113512b634390930d0e170c2739103073e1a4c3d485f903e2376c1b189c9095a30e48b7811f22e2225c0368623076d12b64e491030c0e170c3d4839f0d2613bc2568ac70f2e2b5c57086650c561efc04c8a3f15dd12b64e4868703e20d8c8818607073e376c2e184e70d263f6c256800b02621e2c3cc80ab02a20264667817f19812726343839f0d26440c39e84ad895a07c23d4d103073e1ea456886931bb62abc0a8852915fa1e8c3708a3f0b363c7c7818b030b2643ac2008d7a8f53440c56886870b860e7c3498b0d0ad615740f88ddb155e0d8c56e81511aea35bc20a8d5f05da09c46b54687a2060e7c17045c3a2060e7c17085c30d0e1ea42f887a48d0f170c1cf869322061a1c8ba84ad06d22b4c17281110c0e27240a883270b12436c6cb44ad86c60b9431180eb022203b40868109095a0edc79c815c895b166c25985910a2212b423445c38d0e440c1cf85290b861e343c58ac90dc228fc311859b15663c0c56585930bce43ac2008b731c76355c13b8e0e8b87440c303839f1bb61a1c34982a5212645e439e87a308ee1684570865f0b8545e634981511e06179c8758b730946366a8bbc11f1131376e0ae901d0b66179a343cb11073e07c487491030c0e0d8c3498ddb0bf211dc3f289c1157a2b8475686869bb72b445868f1f04560c0c6ed49c99392270a8bad1770f4545561338d798636)) (q (ReplayFast.packedGroup 6 0x2c6e14590168c9b145c5868561099a1934339853c9357185c4d54b179ff6192a586c1f51fe5022e0fa85170392192c30b808a95ff04340784ad5899e42d2555c023071528e62c3850e936f07ec8a3467b874a19ea47ac57f0b8102e601680b900a1218e09089b0903b184c04448199e622f1240ac421084a2f7a404c419084a239a3fac33322260cda3edc517040e3fa474281c88f77004c06380508f73066c34646038b62180a3dac2d304dd1eb635f8f4c8e831eb43da81210e811eb638187408f2716147de416188ce05823c0c31111e919ee00b867a8ee70c743c0475d8bf21e4a380c1e12175016e380805a8e131c2404b47598042406239dd06f012d1c4683880968e1f40dc74c469788da1a5a328c5f90ca10ece1d98382893b127478b46f588e22232379cc67012d160e45e811f13c9101e2d4909105b612240f883310de61bd458e850509f63ae44318f4d0b0615240ae8a4b162e2c642038aab1ae2378c871817500211bd62d485e70d8e14cc37987ab0f5a424427385950b321afc58d8b19081a15de2bb877317d11bce10e82db06d51b7e0d1900e869716ac26c828283ff0d2c0ff468d806e3fd2340c13b182a34f40bc8d048c4b18943408d2902e6355a340c16d02ce37d2312cd9b1ae205fc685416f82de189451c8189030e30b2312c16f184a35b40c58d8482df05bc312817102e63142312c16f187605e46f2416f82de05dc0ba8c428bdf18942f78d2302de05dc69546258c4a333c0bd81831ae518966828d01031234322f7c16702da36b222bc38f152d025e04b85ef0fde048422b45ef8e06115a2e2c36f06e20f0406c83c68af31ee43a8448d85ae3d1222bc0970e991156200849b08aa115c2528f490dbd03ce3538be8814b12141e3409781e6025c0528764846b167c11a440b8baa0ade18f86e2846b11dc2ea85f117cd02963818234812f08d4381809701e640d204bc2b7046a1d6425d800d0816123437a80a50a5214ac3ab81cf0e821cfc0428097038a31ba246c259097612fc25a800d1dc614ac834857904de058c0e787410e7e0714246873b22820412246c151043e357a205c71f08fa0adc11a87590ed217542cf83e70a52369c3ab8305093617c47f743e78e3e048c37a43a99b8236a40ef8d1a856f08d40798759001212d4006876108ee17e415b850d0e7613ac1d4871f07ce42ac09187570dea1c043a980790a5e3a4c02687450e221cfa1f3c2c909d617e423b8009001a1aac35186530b8a1d1c2cf8ee30ed10ea620685f908ee00241b8800d01da1d745f486ab0d5a1a8c34086c90ca61d1c166870f0dea2c7c20585350ea60f9c3b442b787520adc38f43a98eb21d8420685f908ee08d4079800d01da0b5c3ae870f17d21bd405286ab0d461a04246875321f210fc27483a9016e33ea246c009001a3d9c3a3888d0e890ade3ac8761081a17e423b82b70ed2175429a85ef0dd61bb434686af215612940918757091a1bd438083e50ea50ade11a8ee30eb21d842fc8235001212ec25f84b5001a09bc3a382b70c4a041413385530e8214e47094625897638746ff81cf21ad0e3e2f88cc8846b0e3c11a88088af30024006874687ab04942bc423587aa0e3c2fe8235073a189437987b9824a1c7a379c70108ee17f4076806d103a42142738745057a1bcc3dbd1090d551bce7f38be9104d15e609386f287cf121c3fa43d581e60f9c1c74235846a03b487a838e869f12ec25f84c3096a1f3c2fe882e846b0e3c40a85fd07aa08d41c78815069e20844168ee110510d3e1ea82350fb610e41c7881501e643e43ac834f0a721de41b784e91c9e1ee41ba87ba869f03cc3ed843921f20d3c2748fdf1ca50d3e3ed881f10362fa435386890eb21edc8868752846b0e3c1a7838f0ef212641c783d5102a17f4090876109d214bc2bc82350e7d205607983e687ab0e3c1ea877982421d4a1eac77907aa0e3c07983e7024a048438f8ee101da0d3a3bcc779071d202609081270de91de6294870d82421d5a1eac38f01e60f541f3c1210ec90f562fe838f8ea20e3c08f870c871f03cc1c78759102a0f54404881087ab205425a83e710061444825877909de0dbc00484bb0a52201c29580ed0daa07340a2880d20b635541ea81db1b9d0f9e3a8909520410e3e07988150eb20dbc40c870d20c21cbc4db8fa910062b544198529100e0e3c348844715fd0e3e294880706de3ea4401838f04ae1a247a383e70a66444c25d84b5001a1ed40e78163042608041068d5e95ff03b440649b781e6206438689b710212b560138750936f2054404c4bb097e130c25a87510f9e009a1f4c09707d11c1624282d9136d1c061b7908881e7381440480f30e0a0b6c25f827b04de12ec25a836b0d8e399438082671dca458a380c701023e1d12404c0f310121c3440cc11f0ea11c16079906b00120034382811f0e8d03ce4048759212e03ca3e6cc0719ad1a0e16d84890b5a2bfc58643d38d5e3f9a079c4bb097e130c25a8599101a110c236849907a6200c839806d211e2dc41fe9085100e204428483cd0f9e1de42298be91642206435386ab01e603ec520865f0d122dfc3ef83050f9a115c80543d3880e16644068499097612fc26184b51d6e1f3c8ab880720b60f3456a868307a52b562cc880d08861a247af85331e9a20642ea8ad49d6f101c2cc880d0932) (ReplayFast.packedGroup 6 0x118c2d8854494fb17dc5d748958b6e29f239dc8950b161cea413c371104d339e70d8db9041a339a3d2c7a5201d3aa683f848920ee3b022c2c09708620ec2151c5851c7d0a762d68481053a0a8c169826a9d1f0fd404b42bb93ce0aec4934e859bce0d6c70a4e6d890e3da2648c50300da3242732c09307ed394e71d8d4702da3632365c503090a1b2a727c0f900ae044a5f7c4690c8e433a4c2cbef0bd5102620489849c271b146f84de58bce149c76e4da799c23b346d24d778d260d645454bef8a92025a5f5c4b317d52fb635f80a897d712e42a943e58a720f925eec48700da448a35bc4eb0d6d2efe3578d5686a30cb41a84ba5905610f25c3c2f5023e27fa2f1c5d5064a178a5afc4d30ba52be607d82cd1cd216b455282711aed28865228dc68d073bcc28282db091213ec341498581323afa413c3fb012d1db616d876c904b01ec62940539b4e28846d6898500a62e1c5d28bbf17de209c412807909262fac5ee85f508ea3b44734912d17d9014e6d680f7130a2e945df8bef064a175403c8beb16be17d4767805317da0bec16d841715f136b608f82f4930b04744c24bbf974a28840908bbf1dc62e1c08e811f130a0bd403c8beb16be36b45f684771f5e17e48984dad80f23d3416d84171db5369e5df8121144134ae003800b0912121403a4c1398f2304a59ec16d1b012a2e62f8d4d030a390a533cdb9040a339a1d4c3eb0bfa0ea2499ca8b0bee17c45ab493192660aec15389309267299c15589328ab317f42fb8b3c87532a0c2f88a8485cb2e7c2f88b9c83a70ea417281d903a501e612c855900f21db416690d28ab301e43b682db0ab2179c2c88c3181da166a2acc10d04b215f407442e58ab2351a03cc52b00f10a3680b900d01bd06de61e81d9186101e6146825911d231e40db80790eda0b942cc82d90ba23e94078869301fe007c87d83b685cb36b408e80790eda3f442cb82e50a46369c146825911d231e40db87210e4634aa6d6c0790eda3f442cb82e50a46369c146825911d231e40db873d0e7e34ae78e8d2b037936166e2820119b134ae69584c509c2137c2f3833a9a5b005c7df4d2b801a12d40b14d299d62090a656cc331b8a329e4db8d64929f300465c89b7191d1b163628dc703c6328a362c1d703aa32ea0dbc58700f209643b681b701d203940198c930a060b920dbc76d04b2161c0db45598752075469441d39b82074c6f544379ee610dc8888df0886f3e140ea8d2c87630dc41f98096851f06ac1b5428d8a56148c0e641e19962329c0ef8c8081cf039c65681df03c63222073ccbb1a9a07846f8407984b236146d38ee306d60a94146828f05160b3c1658de51b5a14ac349894f01de113c23490b301ce1b1403c83b1216e10dc7808f0b0b1e12f42ac40e781ce0edc21b8d2a9b5b09641b5852b1b59379612c836b03a229146d68c789b9f07e46b24d859b0a07446e78a4504b231e26f1c92f023a266a6e7c2590c46372c2188f810299372e81d814c9b0b14ac6c2876d1b5b0b2c3114d859b4e0964295876d051a0a3c14582cb0d2636147d083b6929f36b408e894f129a3e3c4a44dad938a270c7c789be9b0b00cc00f8c9301563d6c07849739f4625ca6b9c48909f63a226b6c5371b95101e20389509aaf17d42454d5588ee129269ec021029934d656c8325137d19b628e857b0cd934ae7cd85109a47065c311449d879a12725e6c48f06c9266626c900f13312b3e2d48ace809301244d1499981f639a4347851290e7047c4d4486f871e0faa247c247049a348c439884f049e21fc4cc848f10de3b9c07682f51a562f341338d3d07d60c0c3638e071bfe09e47498d349a7b17e44c14d2b849a091c07682f508da1264439886d049e21fc1988ccd11063cdc4ad4d23823e091c126824f1dce26a42128d2301da269a691c247049e26a41268ee71a4634ac29789a49a4717e46914d2b88da3f9c61ccc390d5121be437811f1335348e36383ea9a3712cc7544be788ee22325e6c11f10e126661b3848f848e093424782cd1dcd123e1b182a5049a093c1238be7135226644278bcd121e0b6c7368a9b084a07c44d68537091d2a6e68d8a970bea07c454d4be786c6093412782471dce0b6c1f58be71a3707c41c74be7823e091c1268ee705b60fac1b1886f10e203dc0f888831d9e21ca5e6c1011dcd29e68038be7149919ae33586988d0b10bc2a945e387e60fd4299809314f2178a247c59f08ee3dc424786848f0341340918d1a86230c443c08bcd06360c9c4fd4bcd979a27b268dd04d024a343608e885a903b00cc1f780d9014d182640e86089a1713240c28e548fb702040b581db0fb52aae2978aaa9a0b0fbc06d80a89a0312042344cfb89a614742a885e519920eac234850b090242e41c44cd78246244a667c1a90a1d332601d80a298df31bc59785fd167131be2fc85ff1661319e24283c29627065c745498f88da263a22dc45b1626275a628ce3118a2381a589c31d06422c4a628c2ef1b8d301e6038c26854305641504c4386e2025c38886c10a920fea570cead15c1124e07d8492987707b463c8358980f301c6c74c2d8c3e364a612c205041a364260acc3d02f237b2603c1851a0d2f9e52c832b13310c4e187831316752dfe747824096e3185c064809095ab05cc56a413da04a04f2590c19315a12c7e0b9911b15a9))) (q (q (ReplayFast.packedGroup 6 0x317c04f8df102c2000c70987910ab618bc1c283c4800732ec03b839d013e37c462f80c502c2006c1d6837d1c86062c26384970c2a021c001808100a2371c30781e9082a1a7c27a8e44892f062c35d860b09ea014405c8e45005e33dc6d08d9286fb32ec03b809f1be20e7462f8161075a0ff4062801b17f2161c3c88dc70102021c30a86110c6231940d384a90a32146c1bd837d09362fa424b86a6875b0e7462f80c500360dcc71f83c507a2024430a86110c6231941bd84a9034e371c3c883858a0e051a0d3c0811a0607246c981f309b2065c74c8cf682c332ec6f880c500363534073817d025228f431a80031ff5027e4798c5f1976006c03b839d1a9a132c667809d1c7e2f7c667809f1c861c044d58634813f162c66790131b8e027c04386150a42380c0b2816b0302364c70e8c4109b205842e583ac813f02b4057843d19ee0fbc60187da813b031c1e88e0a80ef32ec0d38df1013a01dc71c8e7d070a008c3d08d4d01ce03b472180190a8e18d430b832f0d7233dc71f80d91e6901de04e81a71be232ec04f8511004201dc487c1d1029901de010855b126a38fc2c3857d1c86391451086110c2e319432d80c9181e33dc019890f01b201da487c165032a243c1204c0f810608046e3824103d22f6e0b2814494431334010801b065e33dc01980d900ee05940ca8d9303f603240438d2f048124d600d8f310d721854308863118ca24d472184c707420dea49ac57b14da3914473cdc701022c32288c09f0ab632ec00d809d034e37c46a680e702f618d430b86b91c7e161c2be8e431c8a05fc06484659ac23bc20bdcd4d0252151c0b2817b02ce390c70e8d9309b2173c288409f9976006c04e81a71be211943c88dc70d8a02044738e3f088210e405680d907be021c67b86110c2e07cc30d865b013e048474981651d4d239e040801b019a1ae447386111c8631940d78b0d1c89119665d801b1be2353407384650c6a185c1978cf70d72303c71f46b9819a3cc404844658252151c0b281671c863b4c6c941af89a606bc287409d9eb6119471f8c5f034e37c465d809d0ab618be2c3857d1c8618bc722409d9976069c6f88c5f08ca38fc00980c508720f7c35c87911b8e1b1404080870c22319430d8b0d1c8a0fbc67b802d03e6027235cccbb18be004c6f880c51a9a039c0be84cb1caa18d430b808701023bc2248ccbb002637c40628d4d01ce05f426584910121119623281a71f9111960d38df11976317c2328e3f0882161c2be855b1c8639147ad862f831603146b08dc70a3e0e9426384f50d7218bc2a38d4d03d20732232cdf1197603142328f5a8abf3cdc20c893488cb0e8c7c141a79976157c23285890b16333c7218e3f21b238e447380ad0abe32ec232858b1c7e3cc42c48e43199e15fc00d88e70742131c207837b17b619fc6d981a70c32371c6a681db011d069e0d3802100ee00e401983fa91cf0e8447344658abe32ec30e8e3f17c23cc440a8f37199e035c479801f1a9a0e1c71c84cb1c160e8472181b5052a11941fc461d81ba11022afccbb18be157c2c4858b199e390c71f83a7018e1874128825711ce38e473e8d4d144235da473c3d1098e382a30ecc5f0b1638fc06385891c860e9c2bf8e450ab6239c1e88e391cfa35345458bdf1b61157e62f8cbb0c3a390c2af8e3f0882036c0568cf7005a3d6c4798c5f074a317c65d8d4d1d6e28f45efc1d11443076c510455f9976333c30e8e4318be157c1e88ed71e8e38e22afc3a7018e004c5ef80890abe185472285210c623ed471c8e7d1a9a3b6c0e88700999f0204476cdb31b8d187662f80132026421c6e38d93010200bc4768e3f088210e406d80ad07be33dc102809d0c3a184c52481d103b640a46678d4c91db404c6e38c5f018e3d1420c841307a223b471c8e7d1a9a3adc0ed8a8904922bca7a2cc5f018e421c6c9802f2026371c0408013011218543058f451eb71b7471c4f4781de0e1a7a2cc5f074601444798eb69e6f23dc20f88e69e630f4486c8e388fb739143ed8d929d6f317c6a68a8b02d6421c6c94227867a089c11b42bb9d6e0aea76bc3d11dad0f2e1f783ca921f07ec6c948a599ee02c465d4047808e2474025890e90db2294026886c809302544aa4047808e0122490c921106924ee28e893a9e2f217443384e910c93c2e0ed8cba985b07bc0f981f518593bc673c8dc69dcb290469f833321363afa76bc3831c713b3e186885899d33b5c7678ce917ad3b5e5078a33061a2802767c319064a2e6a766c02712352f266578d3703b636e25b1c34b1dad06e6035825303721232595cb4f06ea2d3258ecbb706ea2f02333cd4b1972076c6e242878b4a1b5c33382869633009c4704535963214dc29a8b2a96332f2429d8b2e8b6f16dc58e8535163116de29b853b16c5086e115821a8a8b10b42a28f5a854316dc1504c2d9c8a30b467b453d8a2e00bc268820702a6453c29e4353a1aa0d4c2344ec5862e0c344e545018a4e39842809150845b08b452a4ebfa0fe40aa29fc4d10a7d342e0868ebe8f27036c3c94aa780f23bc2380c0151a15152601e8aa68a8f132438045438a8e150c2a4809709893b067a685430a8e446404b8e8895cb0f3c57242f186360bc234bc4990d2d1e5e08887969d7f043c87b4031899200c209cc04502713ade15e82c712293ac688b83c88a8b) (ReplayFast.packedGroup 6 0x32ec0ed802d010e1854721860b09a61eec1ce808b18e23872027cd4d00060f3c1ed8e391976132c0468dc703b600b47d58e028057353402280830002137c47a802b1bb2057c0ce8e430d4a371c78580868057000404184df11ea15fc0018da1084e32ec67b9087009d005e02284df03223a2c0af814919ee00ac71c91591562005c33f860f00a202b405d82a304bd022e01780d11fd5020e0008003079e3914041837d18be022c721808f1b2605e465d8ccf002636cc604867b1fd238e431d83db0c2638fc0638088811f022c721800101060df462f81eb00060f3c0c88149197638e48ac8ccf098e382c04e80ad1c7e162c12f408b80023ce4041cd4d01063fb46a6808b1489013e7218003079e317c54580af009e0e9c8ac83db1c7d020e6a68003079e023c72184c9011a371c0418d9302da32ec0168fab1af9020e0438c5f1c8a145c045800100060f3c0cd86930306387465d8ccf005a18446328083039233dc10583ad202d021e00183cf0e02021c31a408f9a9a39140008003079e02346e38517011e302465d8ccf120e00b2047c0011c8a000c1e78c0319ee020c32580878c2e021a046cdb30001022e722800100060f3c0e881e70a5a32ec6e38ccf0a2e00b430a86110a4231940e480831812082c67b8e311806390c26487011afa317c0b2818301ae180470e4087997600b600c834c800337c40168df1010e38fc0488e430ada023c045800100060f3c65d80cd0136371c05c8081011a184430b8c650cb6071c120816502e606246c98e1d006e409c590828918a102461d5808f81ce35346f8808f1c86021c71f8003079e069a047cd4d01ce37c400180010116023c6c98167010e38fc1e7809f1b8e32ec00c80cd01221854308852118ca39542548d02813f155c045408f89a61b7a045c0010116074469e80e68117021c71f8df11c8a000c1e7808b1b8e32ec0668081011e2c32045c08b00020084554408f88ca192a045c0871c7e37c400183cf1a9a08f46a680871c7e37c47228567011633dc06081530cf2364a045c0871c7e37c4722856700060f3c0458d9302ce07ec65d8019019a2dfc048408b89220002043c00102f60084487817b0002000c65d83db1c72006c6f883cf011639142be82c71c86131c04f8dc70102023c0438615073a181424b8d9315aa33dc06c83ef087d027e000817b011639141638e430042000c65d83db1c72006c6f881e9103a051467b8195065e2c7c6c9408b82f6000c65d83db1c72006c6f883cf013e0204045417b8006039c6a68cbb07b638e400d8df1079e05ec72184ab0a8d05ee00180e719760f6c71c801b000237c41e783bf02f612ae5b886348923068c5b544658c2e02321d5d0e300010b1e1df81ae847b390c0d3ccbb019a0064367854682a7338c0004077821a324a027c01300fe18243af40019be20004016c1d1148a1b12000c3ab18be37c400183cf005a38fc0698cbb0026024430a86110c2e1aec3058c650cb6013c0a98e4303160e9c2b684a7048a1eec03b8001058e00bc67b8e1d1b26064c745415380060eac6f88c5f005a32ec00983cf1c7e034c04886150c0a1844632804f047a371c0d384ab08ca364c017817103de054a232c57b09a614745898197052a0f2e7388552847b000c1d58df118be00b465d8013079e38fc06980910c223194027809b83d21052027ccbb1be2391475288e6805b000c1e783db1c7232ec00b80c50122185430886170c0a18c43058c650cb62ac4721804f1b2600bc0b889b71c8a00b46e381a703de12ac0a9404f99760f6c71c83cf09b2065c51c839d06f612a40d381471b8d00b630d80c50026160426983cb19ee00b403f84651b2605c40fc804f047a046c04d446589a63c3c0cb8e710a1d0eae62f8df100060f3c6a6801502fa32ec0738491018a38e4048836f07b618543088e3f0a4231942a38e031c8612a429784651c8a14742bd84d3082a371c0408d030392364c61681330cda180c744813f0756142a232c0c50ace1192211c0151ffe1c020d7c581035d0eb61458e3085270a4c23443858b1a0efc30e42978abe058620d8814825b26dc8a7853e817307cc0f78cf71b260654745409f9d4a371a001c003039638e203bc0131492445405c40038006027c010890f00ee000c1ce809f070a32ec6f88161077e390c26383fd06da0eb46e3812d0102021c24d850719ee036414b8e450ac207d428b84cd161a193432486bb084613d427885a303123dc2283c08100360cbc30a86110c0a319456a8b0d1b26391424bc1950d190eb601081310f2207a42168145012e018400741619be232ec71f816103a2384c8178791082a163a0b0c3d1019a006c0b080910952131c3088e4318ca29b40d38dc6870b027c001837d83d61cca04fc0031976006c03b839d1a9a132c04f8df101ce058471f83bf1c86151c0bf86350c6e185c34f832f09ea33dc72280d9052f15f47de4161803603341e88aa30121027e65d8d4d013e076c476409f997601dc0018ccf1a9a132c00d839d010e0f4471f83bf077a390c6d98dc7013e39140b08cf7114a2c5c0414161806605840b2818302da38746c98e9902b60a4432341618a2e04a4316863918ca19740e48d930416066c74c90171c620a5c323409f8f261ee467b8d9302da10443168128810f006c33e837a80070dcc03b839d1976)) (q (ReplayFast.packedGroup 6 0x1fca440d0e9203520561dc821101ae0d8c300467f8a7e205433f884788ca117416d859900a3007c028467f902a173c3bf867f0c27128c309467f8cfe14bc12f48158efe14fc40a845d06c608442f5901a902b1dfc29f90e9102a4394304901a902b18041b1821120351f6e4c885f90be2264a3d9c08f0bea17e4486477f8fb630ea29fc53f18751dbe3d985fd0f810eb66b78da5040e37ba0b3c1671ade33e46f6402d875a00b46b7453f8ede14fc131810b01b6182625186088a7f211c40a853f1e9a1cec2fe877e8a7f14fc436c337042120562c488150edd211e2c58589094618247298a4e903b1fcc1ac481588ca211c22e476f87721dbc085c10b18de3d3432ec5ff0cb91dbe3ed853f0ede1cea2b6c56d19a11f6e2c4858b0946394a31dc63b0bfe17f454b46378c6e17fc2fb8a988cf718d4818422989b21432043c0871b4d027e04f8457011e08a46d3408b811637b46ef818d1879013e04f8457011e08a40278d24808b01146928c3d030a37b22d1cc3d19c2377c6f48ded0b7634b2057c0af0b4518d626c9009008218d210ac2150cf51f0e2da8dda8f773bcc1a581628abf128c2af47a1915623fc29d890a8efb22b42f888ae8113022478f4187830e3a5c60089b719711aee35d8c3c8113022405b8ce08e6f0e944c48ab08e03128c71d46df8dbe080c64b80c71b811b7e71580c7196110461028c968177104431640af817632d40578cf08177031c05d8c728d9f33c41028dc083eb07d457e46bb8186329235ccea31a8d05ce60a817302e2316a1d6c02d075a3492009c02f002514462888c73016e300234fc7cf0ef91a36247825e8cff18041c2845c8acf159c647467d97e217c45f9467b8bb22cea068c0d1180119e624084851cad19762fa8b328cab2fcc2fb8bc08c9b323c61380c71b19192e5e285f11785192647185f111c9191e2fa87c28c772a042fc8a828c6f2a042fa8a848c6b00fc47546318696174c242807a8c5f072c514461b9092047c49246198e120ee43de809c8c2b1c241dc87bd20ad139627283630a41005e00b8b368c2722ec70b427f9866309c62a827f188d18462fc88ac8c170d8c305460f86c61174247460b8c02123a304cd8d1b82081c71e460385063cd40df46018c0233046c046018c0205ac4688d368c03305c0b48c4c8a333cbc4b344919866124462e445d88ba146470c81691a91168e62c8c01016a302a272c4e51c8233cc10a8e2c8b1b2554436883a8ab316ec7b543a3874638d41d38c56841308242ac43a387420e8c62d458194ce36022b6ccf302da33122b3cc7f02da32da2b0cc7319a233cc2648cc48abf38ec6a3818518b1083e086828284130824668820319b1082610782091ac915666768d89040a36f22a3cd171a0e081466245198a321172290c5211a92305c0c68d368a4314840c0818318b514fe52785f714b1148670c81851899146e7208dc3041a33ca28cc17702da34da288c0b10186302a283ccb9192e083463944f582b600140a244f19972323c1038c9689cb133c0c28c5d1816085462a44cf9a96331410a8d428993133c26484f31fae35f2232c465180d10ee1678f651e5e0fec21d44aba06e0572232c46502da05e460b44a98b4e174a24bcc3318ba08346054491840e309a232cd4918b605ac6c7421188ca08446c882031b8911966de8e2f040e362222ecd8f1a0e060c6c042118422082c6b240a587f6029421d43cb991e02d466843b9877236446b2820d19a10ee61dc8c25040e33d21dccdc5042633621d6c16b18790eae65280b119c1039e06980e686f7204408dc73702361d821a6c7cf038d0b1e1b5899482cf0b1c0b381731a910b1e683817f1b1d08de0388780845b156481c4227845a089c11b822911c108b643f822d15010a8e08e8848848337040f78d8c847f07440e6423d9c76363471984c7183907fe2098e3283eb07d466c81ef19a107e605981f9191d07d60f98dce81a7034c0628cb4839306ec26f9134838f20442fb8830834f3c8414f4189835a0daa028cfa500e5004e0098050830f32e40fd8c8e82fb064c1b54035806a0daa0bdc8810be2220a0a9d0e91329039e60080cd002102e60628c5c813f3b1c59c409d9d12169c2e9845d09c902460c581711b1d023e48485f1121502366198c5d184e07bc11f86590caa1814632865c8117022c62d81871c31022e0c58189189902260678a50810f36140fa81f319e9020e6e181f51c81013e6f681831bbd01160228c1703163522022c17f02fa316a016ce0f02fa059c613402b833e0daa00bc41b115500562708162800733bc6708cf519da04a473b81fe80030004041801506fa07ac62f88a91c86000c0b28179028a364c0028ff480070004041801503d622a4721837d18be000c1e78cbb199e004c00b8d93005e00ac1ed8e3f018e0e9c044911500a100ae00183cf000200540f5837d18be22a47218cbb199e38e48ac84c70186382a00ac0830002000c1e78d4d002a05940158c5f0f72364c0b68e43052a0e741dc8e39011a0074265837b1b8e19fc30c8cbb03b600b2015cd4d0a3a15fc022816b15163adc6c984d318060f2a00acd4d0106000400183cf002a317c0468dc7197600640ed802d0c2a148472a8129099238e472181b507720a5200acd4d010600042bf8003079e00540158d93005e013c71f808d1b8e) (ReplayFast.packedGroup 6 0x38ac65883d11c5107ee30a81fa848712141bf421186e23a3a0fdc52b002615fc0c4ca45187503060608c72816b338405a8dea825b147c09a82dd216e3cac5558485086a0e4c74440b3816601da060cca5018232d2095c37d0a21034e32585f71031027635d809d0c8d01de0b38d6f1a4a13246f6403980ee2b7c7d280391a01033643a85f7110501a632485fd00d1031e06680b319e102e61af835c814f147c09a85310b2a0d3473140139cf2004a046c08d014e37ac0698c58814f031c0668c3c813b032435d408d994a034c60040698bee2432009c06900260df4096809c805304ac046401380263d3405c809d002601a4098860505b2062479781c120ba16541298005001200a44578f2d0a4a11041f98347014e38ec71e80af0aba1e820c4c013013a181416c806903520daa0c3ca2901ce333205cc069013a004c82f8562813b004c03481311e9a061c05c802102e641f40d58595029a149c04e84b5069905ce295814c8173004c0c38f4d017213c4048863703820b4c0b98f4d066905ce108810a812305cc0488d6e830f004c7a6818710da042a0c3c01300d214142b140b991e601a2009c0690772004c05c812d851e181205cc0b900d2004c01084f1029a179c2d985af0262149c6f280c58f9e0d3c40840b980d2004c27883b90cb22652047c41b196902366f7855d1bd9004e1dc8013011e175c05c809102560234056812d067a090c062412d811a02b400983b9011e175c05c812b09e201a4098810b03f60d64062834f1bc902361dc808f00d204c404688e90e82379205ccd6f1b4a37bc61e8ded02e6157429e408f802613c41dc8995067a023c05680b90122090c062812b8aca15ac72040c5812204ac0c3409182e6024205cc3ad2035023e27883b900d21ecc1c7816501ce1aec05c8565025a020629788e8802713c41dc8069011e004c0c490e8802701a41dc84f10102023c0628013015a04c431d81ad1d1a39ec125842f012e0d7c6f283590487090c2b28dc503ae32e2062c16521d1004e0478081015a13c41dc8d6f1bde0eb461e8ca521d205947f4863f0c1a004c1ce850b09aa179a047c4f1077201a44ca808f031221ba047c06902ca3a4a040c08100d2115c0d683b906d502360fa81fb0d8237941ac4081858e175c0348457035a059427883b90262179c74685af011e02342b287cf1b22371465c8e1b017214540f7808103ae0d6c32b408d91ce19fc0628c33189a075c1ad808c8497179c231845f02620ec41e18de50dc9023e6b78da51bde0eb461e824b09a23fa428b808f0f9e19046f585250ce610f41ef8540817302e465c412d932a0cf43d9843d07be04b4062861901190b1e03483b909e2115c0d682c688af13c41dc806921d20e3e3d980e70eb20e3c22b8a57045e0eb23acc7b30d7608cc11d83590a5e10f41ef80c9025919663ac836a8c0b3a4c03440918122309a122cc431e8104ae122808d0cb218143de8d911b8a39040f7812a8f7b3584653424383f6090c32c8605129e075c656412d9972323c64b8c010a2e04b2073c0e7187a32940638dea8cff32e46478c970a7a3002125c24b1add13c630a806883f70eb427881d703f5061e6528187191d19f6019800e8c8f033c60046158a5623a22b1c52b0c450ee603481eb0772158c308c2530c45158e1dc80690ac6182677789948ac707ac12b8622877301a40f583b9217205321dcc0690ac60df409888270772093c80d80af0bce2e942928edc8ac7158c12a867f11a20ee22b1c069092307ac311406980d230ea0fdcd6503f63712127c6111155092e6d28def0a7a30f2047c5630ade37ba034c24f00d2095c129810b0fea0842034c491049e023c12383590cce01a41c0824b0bd63d342f386c120020d8c23385af0b6609bc7318c7b0c1218542b18fe108822fd42fc8f6a8c2b1f947ec844117ea3f3c0e28d6504fa36e2304c363048e0d642518fe108822fd47b585f91156048c4ab4491849e023c123806904960ee441383591e9a179c2d785b309463f845d28e630f8217e43de408f8496098408583b909e21824034824f0bce14bc29385af0b66110404790010f9d023e7a688e7018608dc24840698496093c476824706b2199c30a808f00d2191c80085950a4a22bc25a87ce8c8f093c12588ed048e0d643338615011e01a432384f10b2a149433e87170e2a22ba323c7410b2a149445786470f7922be16c9057013901a6127824b11da091c1ac86670c2a023c16c90df0a6212ec7ec84410a1206fc0198069001d023e80d84f1011e15743d980c3092206d46c782071b85023e80d84f1011e19f606190f30921186604780850cf918561ac8667049e0ee480d82d911fe0ee480d83590cce093c2ca85250c2a22bc30c46158772406c41386150c8e415a47fc359174a3f842b1801691db098408589950a5e084430484411dfa0ce2475c5690ac63902473c8e10bfa2422468c58b1fb1092e127824b06b21dbe2c587f28cff08b43b7873a8a7f0b4c199424f987619fc29f824f04b209341ac868d077222ee06d87f28d1b29542fc85f514ae3d3452c424f8a7e19fc127868c915f1574440cd49196e076c6e148159a8636f40ed8cb08eff1b1c773424f8a7e162c127881c8cff30ec29f867f049a0d6445284650cfe14fc3bf8815115e173c44048af849a0d6430088a581ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd62978410806300b4018801302562dcc231807d006a00b403e803102561e4405390b9029504ae0fd8017002600b403e86f3006204c43c880a701521afc063c5971d75029e0fa80b5049d01f6018802d002e004c03e8b7308c63a4c0b38a9b152e0cc44d48a750fca03940498fc514bd01f601680c703f500d60b3887310fd00c600b802d002641e41dc87911db600d4231835d1eea00c452a903b03e900d628e84d30062154a016c013005a01f4053803503821474495812b02ce06ec609412b8a5e06ec0a281f5004202441044035814e01f4009802d03823ef413f8017002600d42f281f0806b004c03e843d07da3ef422080a7005a1e440fa824f0112008401a83bd08d1029e03e8013005a1474053836b025604b60dd8c3a825706ac2ab892b0255029e03e8013005a3ef41b583b9035604b203ec013005a070403e80a71d2601f603e842b06d639e461d81ab01be40ec297814c80fb004c00b802d038214740fc8edb0aa610e43cf84dd09b601f40538017002600b40e081f908723b6c3cf851d0aa6137426d8e9300fb3b8c0378d751eda11fc17f80df00fa03fa0fcc013002e00b40e083ef03f208f413fc1670292082211ec013002e00b40e081f907de1e440fa835d0413295c2fc8a5483f30fbc2a681f903f739e461d41f982621e4476d81f50e8239842cb90c683831474269850b0aa60efc1f7842f0112093c73c81f4825b1e44095c1f50112093a016d079005a004c74980a782ce155c60940398a3a0e5a018c54d0a3a00e2016c0130a3a134c2a983ef006241e451c83bf007200b41b582db01123b7a01cc131029600247444031802614742698553085e10ac14a8ec905b2105a00bc0130072005c01880a7025603a40d583b8825704ac01c80a705ba00c409680651bf906ee29781cc825b04ac01c80a70412005c0de8fe303f6004c28e812d07de153c2598081035f025c76d84390ba216648768500825b005c06f8030814f07ec05382090062005c0958039002614740e0839f0b2a0d3425a8f1c814f005c0959079007100c600b812b007207ec009851d0cda154426d8031025a0b6405381c0825b005c009866d03f600c466f851d0aa2136c25a812b00723eb40468033014e06ac61d812d0829029e0dd85d3050600842428f348063004c3368017007204ac01882d9038206ec01081fb0a3a154426d87051a7a2aa429781f5088202d423188aa8063004c0fd851d0aa2136c3368017025600e47d68089016a029c0d58c3b006202ce2978a448063005c01c81fb1f5a0224009812b0cda14742a884db016a029c0d585b902ca3b6c22081d1073a00c432e822f075500c62b08077016607e46478c7f006232da053c5d3014e14bc8a640c18cba2cec2fb8b2e814f029c69e81ba814f134c28481af014e30ea05dcd8f19e6370c05d80c0802f04ac01c81fb002614741d68db30cda15542a88cdf09b6005c12480d706b240a4765823d048706943f9423d8ba619e40df4017802607ec28e83ad0aa2136c66f866d025600e400b82d9048e1c14814859907ba10447b08023037d005e00983ad03f615541f88cdf1a3619b46d9812b0b7200e40b282610a5e090c0d882d319ca0cdc7d6864d04de1b7413f86df005e197400b823c848707ec009826103d614742a884db0cda04ac01c85d30506166412181be875b00e41d6812b03f6004c28e82470aa2166416c84db0e0a19b455288e904a619b41bf81be816302c403d43ad802607ec28e855109b613742aa866d025600e41d682491f5a0f441418780875b0eb413043d1836214421a6c34d1d1104ae01c81fb00262654095855507a20dac87f83b888231b941ee8eda87a307ec09583d10026337c3d990f301190f4609581fb0026406c0a4c55703e904ae0fd89950072004c123825306b2406c3d9812b19be05241be84a3030f32d40618c588293004c01c81fb132a091c1ac901b04a61ecc0958cdf1b661fca095c12b00f6091c28e81cd0163151c0ed80b119b101ee6478c731b66104201cc3d120fa004c0fd814900f600e41e8866d0122188c31e852f030e337c07442c7951e2a44544838306ea0b1a21ac51d19ca13741cb403983f610d431b814908ae01ec009851d09220dac16d85550aa23c9c26d80388923115c03d80de88c7118c2b785691bd9118e6f5856b1c75115e03d81fb07a210d4666907d011110d6104807b06b90f4603d83c180260ee62ab8c3a872f165434f8e88871f1474094c1cd187501ee0fd8013041204a46d98cdf00f6035c1c78491049a20721c7c63704ba07ac232407b802607ec28e81290aa2136c2aa839719be08240a4826304be1244552807b08ca123a03dc07b218a121401183c0825307ec009851d02520e3c12685550aa20e5c1d6d13f20510e3e0a4820902521244423877e84cb30cc0ed8c16825308240fd8013092204a431b851d08ca03742aa8551072e0fd2094c63704ca3eb40f58128841319b4009414980262dcc0fd886f06ba21bc4ca8b730a3a082412685550aa20e5c814842b07ea035c765814908c90826437899516e61ecc12f81e703d6183c2b3901b041234140658e52825315b40588566818f0dac0d580e8818335240948e34816b030406380b480ef01dc652435d82ce41f4048434f9b86075c65b42c79966362c6a284c91c690a3e0428fb88497) (ReplayFast.packedGroup 6 0x7442dc8465086a16641c182c70176308465a8cf118b2351c03f842280ef00bc009851d09a60a547938552807300d4017802d04ba07ac00980dd00ee119401c807b8eee17fc3bd4039806a00bc016801704ba037400980770a5e00e42a68439090a072c8a84039806a00bc016825d03d60374009807708ca00e203bc51d09a61a1414a4035805e00b40408035005e00b400b801300f6023c7de8edb0b7207440588463044e01dc83e808d012221fa058c5a90a3a134c14a8553090a3324780408f802600bc03d80351db6434404780b1016a118c1ae887e8163005c01780130a3a10f42a6835d072d023e009802f00f63b6c86884d30a3a05240584035805e00b4040802f002601ec76d8035002600b4017807b011e118c2dc81d101fe41f40b3807706be2a0207fc03501d1023e14a8ec901d2019c5c54035805e00b401a808182a60d7431d4035805e004c28e807b006a0fbc06c85530872134c24291510b3240ec1c5407b8a3a14bc311812c806b00bc06f80ff20fa30ea017c035005a005c0098081005e01ec13081eb0a5e1e4c04781b10256128c71d81bb1c2d04ae2d48f25159e34ac2ca86030eb600243d6408f811e034603e80cb830e032c068408f837a06fa03dc035005e36cc12480db06b2090c01a8249005e035c04081b4805f020401a8165005a005c017826103a2079c0f5852f00f6074c0d881f518de01f42c08c610256151c2dd83cb0ad213240478bf083eb16a47928acf050612041bf41d380f600d4016802f04c207ac0408017037e02bc03e81bd8a7e290203dc035005a00bc130852f03d6079c0e88081002e0594220807b03620ed456780bb18de16040ddc5bb1cb501ee01a802d005e098404080a70a5e18ba017c035002614741248359005e01ec1be809b839a1fca03dc0e1005f00d41248081005a004c28e80dd1db60f3c1ed809b18de01ec0e6824906b202b40b28c61036a06942a382650032076c6b28dbf005e0e946898ab0836b23a40df409b802e004c28e809b0aa6136c2f4803504920374040802d11d214fc0df409b806a0924009842b2159020601a802d0026134c47a809b07de06d4130852f0102142c0e586f32172400424a8780810300d40da801309a623d404d83f10102005a0dac0350026134c47a809b07de36cc0d482491039026e01a801309a623d40da802d0136098429781bb005a004c28e80af042201f4744870b0bfe1c520ddc4410a12029e288807c8137134c28e82491d9239c4215850b0422166474480071ec102062d485cd0ce100d61e081bd0136004c28e80350aa6134c23180810f2202a405a81f5115500d60de8013006a004c00b854d026206f404d802d0a3a1e4476d8143037601f405381ff011a12fc33e41bb8026005c2a68131037a14740d783f103a606ec56781ab19c906ee0de80130a3a04c476d8143070e06ea0e9c0130a3a026c0de8131035e005c520850919f606ea0dec1fb0136005c01680130a3a04c40de8edb07b6074c2a9843f09a6155c1048c6f015207d2104cacf090a06ac8a841d3802e004c016851d07de07340fa8c6f0e8216543d641bd8262026c01680170026147429781e9087a3ef42a681f5016231ba072c1cf1875026e00983b9037a00b40728c6f0026147404d855309a61374474852f03d2074c5f0806f078a0f2423f90ec83a709046f5409b837a004c01a8013002e00b40728c6f0a9a026c05081310a3a3b6c0a181ff097e003a04dc09b03e906f6009851d03a6154c2698209025a42640de42098026074c01680e518de155c0fa8dcb002614740e98553005a039463784db0aae07d426e84b30a5e10e42cd82ff007602aa0e9c0e500260fbc0e941ff818a39820fcc4bf0189074e009802d029231ba072c0e5078103fe2ab801281cb03fc0e980e501d2016405541d3826203fc00b80130a3a15340e08ecb06de3a220e0cf190a9a04c428e8e7d03773a2425f87cf10524284410837503fd06be1088e8881ff004c1dc80170026147407f85530966134c0408131087201bc0d78ace81ff04c400b80130a3a153421583ef0f2207d4058c7411d1101f647385f91f7500b603e802d002e07c41b180b104be07ac307852f091e182c1c28612816306ec0168247002e07c41b1807d002607040e981bf21e600b412381bb06b236cc3f9802d002e07c41b181bb002601f41238db30382074c0df85e51dc602c41de807100c20ebc07f846881630d8c123835903a606fc5e481f90162318478b85bb0e063dac38c8ab683f30874127811f093e274c4e88651139d074e2698ec911ea142c2138e71072233ec1ee41c1837600b41238359002e07c46d9836300261794771807d0e0a16542cc81c1036a42441bf41c1979206fc2e681c110fa19c20e0c4d311ea09bc63d85110382151c13a87e1118e22f20e0c7410dfa1eb20ddc02d048e23a2095c6cf1b1901f601680130a3a09340e6812b00fa2072095c02d01ba036c009801700fa09341ac82530a3a07c40e68363179218040958b7307d608242dd8c60825701f406e81f106c6180428e824d039a2f2477180db04a6165476d8433052a09bc8488c7b025601ec2a3826504ea040c497412b949a24b41558a4a80fb093430840318a3a134c14a855307e2319a016c031005a004c28e852f03760d6403e84a303a501f601680310026)) (q (ReplayFast.packedGroup 6 0x594295835902661664291855b04aa3db40e181730dca02240048a451d12137c04840318006004c01880ff04c6038c09981530a3a137c2a9815f0b2a00343d640ff8062000c009813301fe02bc7d68f4d0a3a137c0d740ff806203fc0018013026605fc13081990a5e149c514914d06de12a20bfc0310006004c09980891f5a3d3428e84df0aa616543d687cf0e2d03fe0018013026613647cc81970a1203fc61d851d037500e6099851d09be23d435f85508063000c00981bd02fe00e4018825f03d6157c2474031815e118c455887f008a022c0a386230062021a01cc013000606f40bf81330072097c2978527145210f41b78e8909be20aa01cc013000606f40bf81d3090a00e416790da83a7110403f852f059e188c2558c3a82ff136480490310a1e001400680411dc61664242817f0cda14945d290ae837b000c00982d9037a41e4123819106b200e40578519148a22047f080b10ad22fda01cc07f159e3cb438483db00722e9203fcf2f0266110421f852507f6137c2a88e8914820cc403f41bd826613640ce81970a1230ec28f81bb835e02ce0598440836b02bc4408fe1016220543338185074e176466288f107c628dc48041b185220a4a0d0c8271e8106362d38eb8830f04cc74485a70c6103364138003002604cc2958f41019a188c0224149904e35e2095cf4100d103fe00981a3033a000c7a680e381123eb204dc079075100b614885d117dd000e01685230006038c128862306b2162c04d40e38006038c311818881c714ac016c0e30006004c0a9814901c6209c001801301fe061c4ca863704ba042c0f381eb0a5e149c095851b02ce061424b80dd201a00b414582890522195414e8aab19d2092a0c3c0ff0292038c0018013049a0d8c1ac818710de406c31184cf02762da20c3c35905b60b3c31190310956199c40a88810aba17647ca40ff8292038c4138003002603fc4ca863704ba042c0f381eb0a4e339c0bf851b0306059e0b38d4a82ff04cc26c8e8881ff05240718003002609341ac80ff188221bc80d86a50a36339c0c68183092e1ccc3338167998a083468b40ff82920934522801300060524126862301c60d6407f86670c6a3bcc440855d114a14843f540ff829209341ac80e30006004c0ae9031201a13d427090290a42174c346848501fd05260718003002605240a9c7c30bcd052600180e30292042c04381470a3e004c4ca863702a601dc2ca901082a705240018637132a038c41380130266054c045803720fa30ec28f85a70ba6007c73a4153904e04cc26c8e890a4e147c6918c3a8293038c001801302920e04146414986d6038c0018013029221bc80d8087028e08a403bc029008a403414584cf00ee33840bf8cf282930b3c146412b82661364744850c81c7000c00984df025615fc2be900f01c504ae00984df0a3a000c09585510292054c80e85b515a217a20a9c01304ba07ac26f815f001a147480e87b9026618d474485210c75052626f851d0aa23b8c80e412b8026000c28e812b09be154c8078eec8257155c76d84df02be00147ba4031859e3dd40029026805b23ac2ae8e3c8007000c124835904a6095c009819b033206740c88165026600b4413810b0062291407f84330a3236bc4ca40ff879e125c5e48667110216ec2ae873708a233bc1068dbe8063000c12b8253005a042c12483590026066c0cc819d0322059435284971792199c44085070b761574018839d094e1af4306875f19b2076c66240318026000c35286dd0006092412b8253005a0d64009819b033206740c886091e5e0fec01880bb97c23f82016c00304920d6412b8013033606640ce81910a3a137c2a98415179222042dd802d085639c47f083f51e5e2f94058c265180100b600182492159000e001802d0025000e05d8013000606540c44003800602ec071858711d2070a048c5a3010e0d3c04880b10b760d6c69484c7094e13cc1d284cd18b902460488cb2802f32cc6a28e35002e37a205dc52b000502c670d8caf1ac236e2048ce371ac236fa040ccf303e6370a00bc0191f81000e0018017104e004c0998f4d1bca0204047cc6f011b291404340818026000c00b85e70266209c6f2845f027e1234522808706d6068401489d1023a255a03fc00d0f8d005e2ab8013002e30ea03dcb1d179d000e0098709007201ec06080870a3e0734009802d00261c2401c807b0182021c0f4852f03a2147c4ca8165026601fc26780810966136477f802900de436403b8002810304cc744407f8266147c7448159067101ee009802d06d501de03b8def042a379a03bc20103fa38ba01cc1330a3a137c68d84c4806b05f400940319e5a3cbc7fe402d833e037a00bc19501bd004e00980170afe00c461d851d005a0732018c615002d00be45185fd1d1222b2016c52b002f00bc016803504c600b401780350062005c0a9863b08ca0b9c22e403183d6097200bc035002e00bc016825d03d600e406b803108ca01dc81d85991dca03c203bc02d005e01ec00b80130a3a15341cb403181ae036c017802d04ba14bc009851d09a60a540188553090a01dc0038599224501de1b78ec3002500e601a802f005a09740f580770072001c03d846508ba166457f403980ee00e410880ad00fe16647688f0680ff004c00b851d006a00bc016825d035e153429781eb03ce) (ReplayFast.packedGroup 6 0x49448c40a7a07a26d2052c46d2005027e20a8f4c813b05440e28d688123103429c8576811f04743a7404b856a11ec277804b0db2190c0c7408d838a087c4c38da302d2357a045c1c50c4102260b68c2e809f11bc027408789d64272041c3451fe2069a03fc3191d8901f6157836080ef284416189da80eb3b344bf407380e6240c47e4073819e02f40648bfa809f00c47fb8b82808b0054472403d864a0c8c4e64015802a216a01cca0d064a2e62018cf89006100de4b68325123500d62ea831f1f3d00c67fc89ec80570c241b0401786323b3a00ac325119d004e07d90a480030004001c0130006005400b80d718d5005e01580150b1614ac00b8db3103900ae01580170026000c00a8c0300623a2c131815301b6157c31b40318056005c00180151b66004c0188035132a444c6d0881d0492034201ac0130062056400a81990056005c0018db3180600f409987bb0b2a00dc7a6834d0a4e00d201bc1330a3a00e43e7837a8063004c00a81990056005c0018db3180600f430f816309c2179c4ca85d3006200d61ac88bb04c100c64ca82490a5e3eb48a680ca8057004c00a800300563a642718e8b007a31ac06d83f3015500ae00a80130006094c6354017802600540f581910c45005600a801720fa07ea00bc013002a000c7458153007a4024015801718760114522852b0c6d005e009801500063a2c0a9803d201200ac75280310a92188c2958637021630d400b8da51bce082c6f740318056005404585630c6d00ae0098003002a0dac58d8368802f062c04140158026000c00b8015032a01fc0cf836b132a31ac099802b01b229142ab83b11bc900a62da9142802b07ec30a8029002e004c001803d006a265403e80e71b420052014c0170026000c01e8035132a00a400ac5e722260052014c017006a004c00181330a3a137c6d085530c3e07e420881432215005e00980170052065403f4029802e004c014819300fd00a600b85050c2a070a00bc013006e068c00b80310052000c0ca819f06d63d340e3803d0f7604cc61d851f0b4e174c2428f2a802f004c01b819f034606540b28003026602b401580d900de019428f8a4506d6118c05c81d110222edc2d387010ba612041c48bcf002e0de41bb83a10d7237aa01bc013006e064c0fd403783f6004c0cb803706d6000c009809d01723eb44708f4d1b42118a01bc1fb0026065c01b85a90ba619e400980031e9a147426f8da10aa63b2c0e040378026000c01e81970f760dac060802f005200dc02781590fca01cc1898e8480e72f5c4be8b5506520aac70a404f832e16540b185ad0ba6311446b403786d60cda017c51d18d100ae0ca8c3a8007004c017802b06fa000c295858b0d4a2072001c013005e00ac0cd87b902a6209c01b9009201a3a041be800304c6097c0f3804f10de406c0b3851b0306339c166801f00e5013e16781868057004c0178037000601d4015900f2012137c0a9804f0a5640b47408128809f00a4437809f2036051c03b804e805701d400180130266021c294852b06b202244138f41005604ac069828f04590226043852b005e004c0ca838e810f01d40098133010e209c01589951bca023a015c02f0056004a043c02f002601d400181a3032a067c0e4851d09be1544771807d025a02d411b844080eb004c01780751d0241f40724075802600bc0ca807500ff14ac0c44075802600bc0d1800300623d34413819f026601d403f810b010e147c2d380b50ba61214059407f805e004c0cf81a3000600c47a68075104e06540998c3b016a147c03f85a70e0901d6001836b1f5900c601b81a3033e1eec0ca81330a3a137c0e48e891dfa002403a402f8122004c09980890e76162c001802f0a56096c2bf8589006202bc0bd877d0c461392044c02f012214ac1ac85230062000c0098089011a054c3be81cd010d023620a80818c4631e2017c0910062000c0098133005e162c39d8255015e01a2017c0910062000c00981330112023403481a10112000c0468165012214ac1ac85230ab6004c09984df0af615f420a821118f200bc0c986e501020f142d1907504423c3446c408d8112024429580310006004c09980a5048a02343be40a58122004c09984df0afa08440638ef8812300c400180130122144403e87b31dc6376a048c0310006029c0098091033206440ce82470a2202940188003049e1ecc2f38a4519ce146c3598558814b0d6410e80310006004c0a785330a3a137c2a88ee303e204fc0e687c7060a17945e488810162010428885bb08d2093c7b588d508d6120c347849f038a0bd44778217074a449c22440918062000c00981330112093c3d98091104e021c6f28a448123004c0188003011201f42ab817d187502060408dec80630244018852b06b2004c09985990a4614a400180a50b1215fc12d858b0e76188c05780cd06c61a941678815036a29e2066c2f5104e1484797818d10f221dc1fc8ae510f5029604880310a52000c0098089014a40240af815b09be033421d858e814b14ac0028173031102460098031012214142958359026616642918529000602942bf81910332162c39d8827031a02bc1c18a451fc20e8c7d340a5806214140098133014a08442c784df1af1029601885050a56004c09985990a52000c2be814909c602940c98188814b0ecc05240918a0a))) (q (q (ReplayFast.packedGroup 6 0x2a840e482a308da047441d811d1f9e21140fa895a8393035401a836b06ce053c19d8aa12089035608f80d481fb1b242ba40d581aa00d40a7907b115a243448488d512b61bb4357803520f6242408e884b01da0bd4297846d1aae23e206ac11f006a053c83d80d5023a20ec29780fc81ab076c0e4803520f6053c0ca833d01da0bd40fd852f01a907ee24c859f08ee07ec45090bd083214bc45341fb8932167c23b832d0a6e3d5c7ce86e9083e1a8c0fd81fd0a5e20220fecf6722be1bdc75741fb88ee13ac2de41db829e00d483d890b032a047482280ed05ea12640ed88f11daa1aa427b84470a5e23ea0e4c14f038f0cec0e4419185ea11b46ab414f823e00d483d852f06d606ec1238ee30606053c7a685330b321c0c293821d05ea04746d5869509ee1b243548be9089a42440e384e70ae21c520a7cee31bb643a408f8ee3067a03540c8889f029e22b20c8cee30321035606a89088323064446588d5131a22fa0c8c18d09d6064445841f9a0021b045f641f797d2248a0facbbf0dd9070e30d811d038507a607d84871a16044a0edc84d0e3628ea0e4c03506cd051e2128146838f169c01a80eb09123abc36187e6837b00d45e6404d82ca0acc0268824837700d4247836a836b054420382a91a8209dc6ff41af9b0e30bc0c08d0e835b360c7118179189d066e0cd82c1055227da0cdc9d7056a279a0bec4ff1e95017602e8aac81b30364433416f82de41f42f741638b5612142f0415382d2307a077cd5b1c4e060463640c7865214dc06340d990ca215c0fb8852807733ac6698169199500d601a824d00760b64873403b806a054c1658fc3067600d429381531eda113c2cb852f01de0b5c08282cb049a434403c82a51cf207b40d681ab01be03a4049803b096a35ac2e2859d02c603643e7902281b304743a987610eae1d9424d80d882c71c7c39487391f8a1caa01dc00f1dba00ec1a94153806a093487340fd889a213442288410392212a064c59108d100d62958034810f126c24c8052806b00d404380c9059e14bc07e859902a6411c0be812310ae21540b18d7a82a7054c42c417d9232247c226892512461dd424d85f508da169420540fd819214bc1678087006a166408f82f5118611b424c8fcf023a213422688490eea17d45c740c9810e00d406482cb020a14bc07e819b146a280c49389f702fa35ea0cdc19b1f9e062482085d50246247c24d81da8337216443488350f6635ec42b40fd9ed6047c3d988c31efa3f3c23b811d109a11340f4884481930a94043852f019203f401a8ee703120a9419e8f6b0336068e39a8a22833710942758123123e24a424d859f1a2103f6434884f10ce219442f81630b3e13ac20c8f428193047c04380351f9e1ecc7b580c91dcd035639a88f6819311dc822811d213a13ac4244087806a3b8c0f883630a4e073c04382d90606376c06a80fd02a62cd477381231226249406484ac82a7048c48c40fd90ae2164427886501fa214a06ac0871dc600d416c83030a4e073c0f88363023e376c06a8b43023a20dc424883b01fb08ac25640d5823a2102043c1f106c60c142978ee3006a0b8c1818fcf16ca3dac1338087023e0354091818681ab11dc4468ddd02461b6c06a83d3123d021e23b80870cbe1b4444685f90546054a043cf791f5e20d201ac52b03ea0b3416b82db054a0cf429781af010e2da40d1803513ae047c45840d1823e22fa01acb4508ee03f406889e9006a266a068c31d023e034207ec73516c1034645e88b7118210640f44087867a0b6c16b82cd035e0a9407680d10fca03f40cd8477010e109478a811f13e5021e42b88cd010e21c2068c267036a03440de811f146a28945188a2d0baa169418f8419093637ea0dac1b5037606f608f81888377168458881bb1456269c029842509d63d0a0dac7b316220bd2068c7b3121a034443385a5063e3a0a0d7c1bd019603b40da81c7035e29943ae8b6e83eb03ac16b81f106c6149c0e78f7483d3126c7ea41db88ee24a448f891712d6106c15b41d384ce0a020e4c49b0469071e39a8ba68387048c43241c1a07e21920d1c1a3117d06f6459811f13b106ee4c18dac836b1a6c46a417f883605fa0d7cb11170d063e0b2818e8347047c4f341a19e0a166a0cfc9a30e2626b20cec11d217d066e4fb811f11950666494811f1099065e5708652832b1b04384419394ba29845b384ed16b906461608e26831f13bc5d0418d82ca0ad40a88ddb1b0d06260be8f8d1469061e49285f9124d05fe2128a2282fb17c42fa8a3082f7043407441739eb2059e7388bdc82c721942fa886882bf19ac6d5415390ce17e4432414f89d60ad471341499d3a256a0a3c5371f39031e06386d6827f10e4074412d8bea2d62095c39908d217941fd41299c960bac6e9410ba20244e45db40ff9daa107c276914881fb1f942fa85f91721039e5a585f51691032e06585f50bf22eba072c8c10be222fa071c8bd0bea230206cc41f09d23442069c5f513010346068890c819308bc06440d191aa3bd446540178806176a00ac0170029026e04d886e808703f402140cf933240c2066c2f71c01032e5d685f11755032611d892c818f265c10d40bd8bea284a05cc41311b102d640785f9102501f6118807c8157048405540b3824a0474509403d861a00f2058c11f163102be1648a428157) (ReplayFast.packedGroup 6 0x1e44e089b512b626ba053c167014e056c03c87e482b711b424c844306b216940ad807915b63bd418f86ed1faa061c4e0415b828e11b424c8359031212943538eb51dea2b6c12c815a8313051c1fe807915e62b6c5808391138205fe2d2818882b72b5c4da811d1f8e24fa053c0a7093211b40ad85a506b20c7c7ea816702fe103c2218ef50dda21440c3c62b01ee045c1f086a082ff061c44b817f1125062607b85e282ff051c44783591dea1ba4331831f110a05fc7368693110e0aa40a881d2830f126423685a506b20c7c7ea841b023e26ec29489c082cf059c0ad8167028e2b1c4d98ac308da12641ac8687209e061c25290bd0d4e11642028115022e2e14565418780da1e343c583fd081a038479d8aca82cf059c2eb8359136a047449f8ab516222b7416d908082cf16940a3846d09320d6477a831f0dce1bb47ea84f70c560ff42128419081a061c0b380970f3226f408e87bf128e024c76880e082cf11b424c844502c22bb44dd811d0f7e251404980eb02cd061e1ac8ef50dda18ac4488893111e39c404987bf10a105fe41c8d7b110d05867918eca82b7222408f89b2828f12641ac814718723b520a3c14700f205740ad90531221057608e905082b7051c03c815b023e175c0b0815d11260d6424c859f171222120aec5d702ba0586894889882bb0e7422283591dc2224421480eb1ec1056e0ad807910a1056e2eb815b2252270a0adc49906b211b421084a502b626cc35586a30dea26c20adc499084226d434189c3029f08d44d7414793821e6c1ac8f5d15f60e7424c84451b5613dc08f86a9112e2b147aa8b00827337fc26f8f6d1bae1a4a087c9bf06b204e4585810f159a03dc08e832b0b4a252409086d515b23bd408f86e90dda0bd4331862b0f7e024c55d8d9904ce3f6c349410f8f3a043c5848af90f0904e609086d502723b8c56641398f3a043c58481210daa2b6455d826704f60d6416d8489060637fc08f82a905ea1a4c47481b8821f36b40878359004d043e1ac8ad9023a252455d810f161634d431386e90cc601e47d78b07159a44bc2498af0821f2b6455d83591dc62b34071cfaf1d5a2f9a06cc041036102de636816b1b39014609c8bb10c8a306a026cc051912061465f404b82b24332023c0fb0f4a011a024c2971fc1011e07d90f0805f00bc126804a807716b407d8b63160500d61b78ecb012d00be01a907b0076013400186c7006a043c2cc8ee3032a00bc06c80e31f4a028c025824703d601442ca8e610962058c0e7852f052e110407381bb181a011c61b82ed1891011e0248046805f01340878ee3032a166401d86c7006a012c12381eb0b2a3e94557805104e2028c73084b102c6073c2978441052e3ddc2c681472022138c01783f91a6606ec05b8c0c828f01342d68035053e11840dd80af181a34cc109820d1acd02de05b820d0f4215746e8411989fe3eca087c03b0096091c0f5804d0b2a1b1c01a859900a23c447d2815b155e39840b1852f0882071c01a804d02c61eb4746834703762ec409c81ad02ee30aa06cc7d901ab17d43e840af8b562d7a026c03520f600ec02680af0fb61ecc08c8188815f00ec01a836b048e14bc1b381bb01d6013480d87b3032a062419d809501da07ac138859b096613042d881a703d2342c74c844102c23032026c0d51dc6376c874804d006a06ec091811d01b1013601d804d015e258c2fc8960815f02bc06ac165037502be01d804d030e3b8c18180351bb602bc4b88959126e26344b440af8076047c2fc8848809b3b8c297803b006a03ac1b581bb20ba091c8748ddb01da1c9c2cd84b3098216446f28eaf11ea03e48af8399088211a408784a3035a04e474881931761012e01a836a807702bc06a8be3009600d483d80d5015e00ec77185990a5e3f3c82381c112b61bb4357804d02fe048c0fb404d8322217a01dc0af006a012c1b5824706ce06ec06a833b1bb63d342ca859903f207ac01d8f1101e2001c3d68e611242058c091819d009a2172083c34b02b902be02580d5006a0dac1238e9315f20c0c1b380eb091204040dd907b0676376c7a685a92122237c7468e9f11ea457c1c884690e8e041c0da81ae810f11f4057404b829e035401a907b0096021c4e98a31028e1a9c75a895b1405051e212812317d2249c0768a2c810f00d483d833d0336021c0a381bd060a048c29781a2828f335c21286b702460c8c48c4087884a167c23b80ed0a5e021c0e481bd060a051c0c641c9884a11dc25286ad0d92167c2758d111dd20b044e341a38b3e11dc489891f0936051a025c0d5006a41ec02589d3146a1d8c3b28ee313ee0dac0dd81eb1bca0544123901d1d36343c6ce81831b0d012e0a780d5006a41ec0d1842500963b8c0ca90411dc61d9c01a80ed145e14bc5f48a270d5213dc22381c883470cf40cdc52f0345012e0a780d5006a41ec025819b06760dac0dd81eb048e13ac6ed90e91b3a312c713419b83e24102025c14f01aa00d483d804b06760dac0dd824709d643a40cd8e268097035401a907b03e20d940de81950ece27544fc821d02a2012c0e4ca3b143d06367ea89ca829f053c06a803520f6219c432885308ee21644ad86ed0d5e355c297885e829f053c06a8868829f035401a8ee310ce06ec42b818d10a5035608f814f01aa00d41b3836b0b3241ec17a852f0676)) (q (ReplayFast.packedGroup 6 0x20bc07e85430fea261204bc009097612fc26184b50f9e025c062802f005617c44188ee3039a1d043fc8eeb04de1f4a04bc11b012e0dc400680fd044a056e076815a82e71264328415d82ba009c2bc415d80121f8c3b2414f829e384a08dc0090e4d03f60048832801b01e404b837102b9002625d84bf098612d40b98189032a00243e785f710622904199906b023500262cc800901fa003401a817300a620b440f8475033903f60c8800d012e0dbc1b8842f1e4e035c6334009888a00240cd8533001a064410e803502e612640cb881b10521ebc07e8ed4832f11b4222800902e606747ae8820801306440068035012e00240cb419d833614cc0c8821d0916106407ec0fd0d59066e0c8800d0762036c4134197890a3c9c06b9122832306540068173006a12ec29885990312073c0f68197066e06441a0419783122904199906b1c0906560068173006a12ec2cc8189097e130c25a8811100e1d443f7880d0f9e10645f486a71d6a1d0408e895b10461cba0c8ce9305ba3c420c4c173001a00d425d802f0a6105ce0c4817320c201e40064189831205cc04b800d0e821c44218836f006a064483580ed0eda0ce43ef880720b6104c72383270ea10646006817300f21cba0c4c173001a3d8c40187530eda04743984173801a3d8c3bc800d0e2205cc090876882e700340b980350e1905ce092800d0e820c5c2fb84750b0a14cc24d841302423e7438f85a520d61d220aec6f30d8215f41fd415ba11a0f9a006c00d1c09053e3628ae91955003600484bb097e41ac006802f005609bc0a681cd18f61c0c3a4874504ce1d320a4c3550005003604b906b09760dc425a800d01461bcc19983fb148215f42a8413986ae000a087ce0904e6387a062c4bb097e130c25a80c481c7038c4e58b2506322c8a071c0e3062a4052071ca05062e27ea02dc30b06122752015c02b0272047c445802b021e04e408f889900b6226c09086d502920d6477180e3111104e6087802b0f46052402d835910a227144e181270daa04e44d982ad136a099c52283030c0e37fc16b86931bb6375a09cc02b10a2049c36a805b1dc62712087c02b0f46016c08788510e7e1cf44e28127014e1b52087c02b00b6048408f86d511361be437d80a6805705241ac802b22e6053c0ad8f931e9a14cc09c87231222048436a80791dc6166418185951296155c49f893d0a3a24e408784c50d7e3b6c13384df128e1a5c6db8d7f081a1b340f78574827300ac0a7815b1f263d348b9814906b20474092873f0daa3b8c2cc83030b2a155c4da89b30a3a26bc2628267055604e20adc02b029e05241ac815b03e20c14771815d023a26cc4da8e5d1d5a3de20aec02b029e056c771814906b224f448880e3127d056e01583590daa009c819402b82b61b54090873f00b6271401589c31d7e418a015c15b0daa04840ae802b13690576076810f029230fc27b86d302b61b54090835900da01ac4dc91330d2500ae0ad86d502920bdc076810f187e1a6433b83591e2a0ff415e812101d2087401589ae82b701e402d909302b62c3c3d380ed021e126407583591b5613dc3548be91daa103457b81731609056e7718303148a03b40878dab0d2210140ad835909ee1aa45f483fd01d601e40538ed11f9a166c76e84b30bce154c7ac80e082b70d64099878f0d621cf43c587831afe36dc10287be829f016c8b241499592053c4438149157e11dc43186d50f121e1c02d8ac106b226c4771807901d603b40a68ab3153a2af40cb86931da23db41298e731b31053e08f89b082932b2402d8ac110c61b543c48787014f42447a685950a3a447a02dc15b029204744da81911386062436a80791382016c4dd849b0832053a02dc149023a26d40c889c3014e043c4d882c303121b5403c873d08f20d6402d87a912ea26ba0adc15d0293056c0a4894d0323029c2cc810e8293056c0c486d50292047c41c8191128a24fc053810f0e42016c4a1835900f244bc4a5419182b624fc0ad8149023e20e40c486d500f2252c20c80a7021e126c1ac8325031a16644a6418d88ee422a0c4c125024205220adc0a701da043a0a4c0a7021e03b448840a7814e1b540c4815b029211b41ac89c320b21ba43518147136106260a489b482b705244da80a70daa04940a48911014e1b54093814909121cfc39e89b110a2056c4d982d502c303ac727800e82b7029c36a82f70baa05241ac8eb3054e099c17889ae8293029c3c241478b3e3b62053c14702922ae40a4815b028e029c08f888e814f05240a380a70312250a053c149014e051c0c68af502c239a20c6c14902b6051c1ac816715ad05860a3814900f22bcc053806b0d261d7457c8af48293056c053835902923d9c249869302c23d940c6811f1132167c1608f7a831b029c0a484931282056a0b0c0a70292124c0ad91450292029c57c8f670d26124c0ad89410eba45da0a4c0a702c216b41678eb90312252c1ac893f127205246d5416182b604740b0815b06b224fc0b3cba902ce1b9a0c4c11d02b505867c8815b88da12641ac815b10a205844e0842509f10586053814713723d944e1815b02c21aa40b3c4f7187d0586428873d0e7e0d645f481230836103c48889bb137a0b3407d8487219239c20adc15b0dce1bb427b86af06b22fa4236849900f22704245840d137605844de415b86b2) (ReplayFast.packedGroup 6 0x15120d3c0090a01068e0048de4834300246b9419f8012169a0cec0091df1066e00486e0832f002473f419580121f9a0c7c0091d7d05d60048f1c82e700248854145801228fa09dc0091e7904360048f20820f002485b40fd80123cfa067c0091e0503160048e888177002476e409d8012398204dc0090989003e004800e8017023c005409589ee111a026c04d05ae43ba045c0091d5d01360048007009a1224062404d811601341f5408b813a0024045800701da16e403c804d01d602540368493020e003c53587e5054a17e424c8f1505360ff453790e90d69025601780eb028a022c0768079009a025477180fd14d61f94534821d02e5025604a80ed00f20134017802b01362a4454390cb152a294c20f906c813701342dc809b012a01e405d8a9902ce29d205dc04d0b72026c04a80bb151a059c53840bb809a16e404d841f1e29025604580ed00f201344d389a9133a12642498ee3033d022e0768079009a00bc015808b152226a404a800305f629d204ac98314e9022e2fc8b11005e00ac076804d14e6269c0458a528103304467f81751a29013601780bb009a0b6c0b2862300f21b1c067404d813a043402680bb010201e4017802b00020bec04a8ee301950256017802b00020bec065802f0056000417d816503e243a46ed895f06c60252086c0eb005e2f6a026c001027602ec040802f005604340264153831e2e8c2768baa821b05940178622809b013404781e5021904ee040802f005622a4047809d027604366d98d2081df05dc63a40d9830605b464640d781ae060c59e40d79a0e05dc69b40bb8102037406b806d00f200bc015873301b242b480983f70175036604080dd00da11441ee40cf82ca054c06780ef01b2060c0c28c5281b3291c6a0408186d60b6c03c8165005e03640b2802f032a02041b58165005e04341db870f01bd02060b2802f010200aa0cac0eb0289064e49882a905720afc4b24191807a44f4509416189be23d20a9c1af02c205d40a9416198a605ac6a0415f9f9e0bec7c58e5f122904ce64581e519fd0036017800d0055035668f81e519410036006808f811e0764785408f9a9a0774644400d805e00ac005cca31a4207946e34007801a001c3a78007001a04cc00588130f96023c40580ed01a9023e3f6808f0fba099c0b09063102e17540af82f282c31f7407b87ed011e099c09a8131026e418c40b83350b4a3dbc13c8661050904ce003800d0e9e001c006800b102641fc06ac11d0e59023e18283251482205a005c007001a002c047872c801716e42608c30800f049406a8133001a001c09b800b0242058438e907f0e961d1c1838267066638320c4c52b0055058609084c118621c720aec52b05f200aa0adc1c505f2371a099c5f7026604843b341338bfa003409081250ec61c742d4907f224903560908742814704d409890d118f200aa04ac2a90d01003604a800d005e00ac0998363014604d4098813718f604d409880d4826700bc0158135026231e206ac27304ee34540ee8c7c814700bc0158135026204dc0018d4d1c0e10dc13a90c0812b0034051802f005604d409b80d505f6025206ac133026a000c06a8dc6826704d409b80790e0e00bc015813101aa14a43f88c7b010a09dc63b40d580f21c1c017802b026214a43f890e10836162c64140a383e20034017802b0262028c3ff87f701aa04cc0ee81d90bea3222099c7f70ffe12f409a8131096e04dc2a887b10a6e347c13b8db481ab04d43fb81f10ffe12f425b85510f62035429b8dc481ab1fdc3ff84bd026612dc2a887b10a6e38bc1018d9081470034017802b05f604d409b809580063142006c02f0056025400687c903e21f6408d84bd026a12dc3d58551038a0c8c6b6400d805e00ac09a813118f200343ec8ee30f8a1eac3f0809d0e4a00bc01581350266094c1b1877102a20acc6b1400d812a03542eb87e1012a046c017802b097a04d40988133096e10dc12983630f5615443b8800d0a6e35740b48d9e812b1f243d580790dfe00bc01581350262002c0e282230e86028c04a832119b63354661825506c61f343b8411b82362d5409089e482373dfc04e8582812317f408d809113c90366289806d1fba3782048c11b133608e43a1815b012203ac076810713c605cc4ee40918236266c11c84eb02b616e419e82e100121d0c07689e30222043475780d9014e278404889c682b7046c0a6c1251229046e19e85fd004d029e1cc80a106910276017802b014e03ac16b8145013a01e452280fd06c607c45b480ed022204347e680010342349c298859b032610cc2608eb081fb00bc870802a814f027407580a701da041c1b58253005e291407e41078012458207ec009005e053403c802b0a26064c07e8b691f9a0e2476e859b0a623b2c74340fd9a4e390a053c09d00f21f543e885f900f21f443ea8135096e00bc015836b04a629dc3e487710f5607142758dd4813b0024017802b02020b6c57c86c706ce0dac12981070676291405384070f921f1404e8770818b0b6c0b0407d85f201f204bc0031c6101f633a807c806b079468e400d805e36ec015400980120034004802f0976025c01a8530812f056c08d40098012046c076904a80130cf408d80ed001205741ea40098012025c3fe87d7018a00bc01582fb0005031604b8009096a130c25f84bb0f9e)))) (q (q (q (ReplayFast.packedGroup 6 0x7d45fa861d009102fe06a81dd03b2321a054c0cb05f62da204fc5cf14ed025e2f885f90332091410b405d8116122402e4047808e32ba046c0d7011a07940ee807d02ee33fa046c04701b203ba03cc01f001d00d6440803503ba01e203ecd15192a07946dc407983b23212023cc9503b231f201ac035193d0036006807d0676011c03c80070e76076a023c0471d2a00ba03ec047005e3a5403e808d012d01f6006807c811b01e4023802f01521fa412a804700f200bc05487e903aa15fc006809f03ca0232054c1c903be346204fc079001a011c01781d503c2162c2bf808d03b237342518dc8811b34646a9820d040e331c80b8d0880fb075422d89d9064e2cfa03cc04700cf07bc017400d80ce047c0064067808e01e4166806680f3019c023802f00fa075404689d9038a0cc44f48305001a01e44cd823301da2a844f189e709323ca40c686eb017e108420d840f0c9e27744ef89e10bda0862033c067122902361b3804680fb011c006802f00f2266c119899b005e27640dc81d5038a07bc6d18987011a06040c181b719c632a203ccb5b008d019e091800c80471b2c281842d090a3aac01185990a520e2a023c00d015a427a006c07d00f2276c0238079001a01f40038067126614a40cd8b4f013e2d4a033c07d00f2003400380a916a210c488c8b590b3214a40338b53169e2d341c18b2b082607541968e470672053411240a980f201f40548b4d0a522d3c003859916a611b47608b59023a25740a68b410b4a03dc1a881d4815301f403c800d0a522d3c003859916a612642368ec116b2075429d913b0d16047427b895d1e463242033c503090a16642948f090d96019c1c5404780fa01e45a381d513b60c84006802716ae011c5ac811d12ba12247548a9f16820ccc52d81510ddd011e03c807d01522d4c2368046815301f403c80ed0445011e03c807d168e175c19b89db001a009c5ab8443093204744ae817f008e2d445a08099863a169477a90bd030e1bb203cc079001b215403e88b5005e001c006852903aa22cc45b81c5028a07bc12288b9015215f4200809919b9003603e88b5005e047441e9129043603940f7800c829b0b54082407d80fa171a082c489034213ec25c819c80fb041403e8257029a05740e0812113cd0706082814d00fa070485880ed03c63d444f18499164e06320e0c12113d1057619e82dd066e0d0203ec121024a078c0ae810513d2266c48a90b101da278c03e82110406277c7ae89dc80fb001c03e89d70426279c16a81c084270b14794415d82ba000a0f1c12113b106f611082f9038a06f20adc0071d81041609c8104813f056c04f814d82420532082c007031207bc39d814e813f056c04f800300f207540038189154e07bc5a38b510e76033c87581c5080236a40f18c9c813f0754003809f03122a9c0f78b4716a2033c87581c50802374a04fc02f04b20dac78d810505c606e404f843682b7056c120804d000e3b945538b571dde2d4439d85331f8e3e5c5a6415b8482048409c804d03aa0624109815b13b10906026846d02363b9412085ff09161aa435584f70d46090c4f38091048e3d9c15889d6848f111c4ee42438242090602689db16ae17e401341d583aa2c5409089c683ab271c08f811d113a01344a841ad88fe22540d641c983aa07220b3c5f102cd06362f8818c80fb0c1c03e41478be6051a11ec14b03b508b6187822c84770ffc24e423980da3d3a053c057014d076e63c81da80c7018c02b800e826f04dc2c9809a846b0dd411a416d82da30a211bce9518f108d61ff8e508463155c889422d86360ca45cf422b8322038a05cc41b017108a620d841911c1071e08e81c682ff04744ae848908da110c5ac8325000e10c458a8337008e2d042d2811515d6128c07e90db14b605446ca41158b4a03dc0bf86e8808f122416a8e69214e011a079c5f5081a04540794227881e14ec1f44225823a2572111c95d023a276a0e3c121038e25f210bc1c712fa048449241c7838e25ba058c0b1042e00bc0f7800d043700bc075890e83831224727808a8163000410d82170162088c09081c11401088e5e0873517a902c608d81bb05fa2f540588a0e843f0bf417d8b9a8437046c10b80830fca087c5cd826704360c0c7e5421f843e0484500421f8236085c04187e504ce33a419a83031c19085e10f821717ae0484519421f805e1b1c001811b05f6032a041c5ad05aa03ec73480eb04e2020a10bc2170bee2e6c4ca800304360bec5aa421b8912203c0458595013a03e41cd8ae282ff1a741c6817e842f17c400186c7005e046c17d8baa8057441401541d183a24382004c009005508567db802a805f00bc015421383a23af204fc1d1013d069e0d3802a8347068c01542118a5a00aa105c1d1205108260e88eda840b074485642039df600aa100c1d11f6107fe0e890de83fb074420a41fb8a4e00aa0f5c1eb0055050e0a1802a83cf079c01541f983a2096a0fbc1d104b907d60e8825e83df074452241ed83a209820f4c2510055076e0f6802a83af0924015409d813a00aa0e9c2fb0235071e017802b038e046a0e6c0031b8d07260eb8cb0838f0bec00041c185ee046a01dc48901f60b54853886b007506f60e88a451b4906ee297802a8373074431141b5805e0732004c009220d06be0048a3a8107002404141ad8012) (ReplayFast.packedGroup 6 0x26542d6802c817700747f2409f9c1209dc6a7407d803a000c03e82fd00d501f600e807780d60074001821f05f617d45cf4075800e3d342a5854d0189019e00e8780809b00740038003009a019c0fd80bb0bd200a40178a0f05aa071a014c067003a001c0fd80bb0bd2283c0178029023e238408e821701da022c053815080cf007410f404d803a000c2fc804d05f608247a68b9c809b00742fc8111006b001c0fd80bb0bd2068c2e880cb09ba27240fd8007017617a4017c333003b00bc74a802f003a07bc01a4047809a01d40338035008e001c0dd800305fa0bec294899500fa122404580771c9d01f682180ee80ef0b5404f4075837614a401a81ed03b5019e01a8047037601d409089e92162019a03ac035008e06ec5ac89db168e0c94033c33700cd01ae06b85ff0259013600581ba806b011c0dd852900d6013401a800b03b600041b1807d04e2019c1678c7b1f0e0ba44b9406b8a52011c0dd81db0002002c01a807d028e057a023c04703e214a40ed83630069011e0ed804703760ccc1888066808f14a40dd81f7008e0b4c0358e590a5206ec06a85f90015011e03585290376052c0a0804701aa39642fc8027057601dc03a41418a5206ec0fb814b000e065c29285cd018a05640a081be80d714a40dd81f7000e0b440358489032d01ae29481bb03ee01ac0ab8007011501ae29481bb03ee0b442da814b01f60a7c03584b3188901ae0fb82d100d606fc7b3850a829714a40f681ba82573a540e840c3818608aa088ce5901da2f4400180410312054c0064041888a265424f84a10946204c5ea80031cb639645ab859b096616442f485e708961a54364804102a606ea020c06301d604ec299808b132a0ccc2e08173014204ac5ee90fd0c76052c088821d008215ca0a9c2fb1739054649d9112829f454c503414785b60b740fc4141800e05d209fc1ef00cd04ce169811a825f0cdc14c859321860c0a08dc17d018904568248a0a82073b542458a1481df02ac4fd40e785ee3a82072d0fd027d03662df876b187d035e006811a81ab085c0e38125141d034689b8a08817f122416e817c81733f3454940418a2614840a982f70216241201fc041007e199486d409f866a013c033c0671029026605f809e80d3047c4fd40458f02011403485290131011605c804505e902e60768780813303b417a80b9013101a63c088e511c601a438580ed05ea3c547c78ae7054a06ba05cc8db0172237420080d08173238c3c0847711b6126c42d80fb11ca167c034870b119e42f405c81ad02ce0bd2068c8e308ee23942cf849b00d2216c85e88ce819714740624099808a238c462806911ca233c77a86e90d461bd445a4045919e11b424c8443008a231442d88e50baa01a418f85a50dc60ff477a8099022a2372022c0831a1a023a00ac015203e0112061c343000501a603488e4817f02fc6cb816b18c502fe0c2816c813f027c6a840a98242213a04fcd0902f23062023c0471791026e6ad8d0f02f2307a04bc11f142501260d28048811f20f404d8843011e0bf404b884d013e212c378883b044202a439d81bd108102a610b81ed0bf5027e04d8843012e213404786f1107a0bf4760800303de07b40a7409b812e2134047883b1082071404d884b1e9a07f40e682fb1079026e0478097109a210441d81c5106a3b8c41f86211079025e4208069011e20f417d883b03de39ba047c02f0f010236854814680d317dc2eb808d1f5a01a4385808f029a023446285d700d2023c24488b50e163eb407e8875119e0cd41338303020a228c1358ad2811f1e04046c003005e0074294808f05f60232047c5f5023502362fa88d281030bec00640498352174a01ac02f003a149402481b503b60004023827118f609cc0058007023602ec2f380810136231c26f80350b76023404786c702be094c6f1408f805e166c1f580ed04a6057a040c11b001616545f584a30bf23f844f3842b01a1012600e8525005e01242ca823f001601f6054800080930074292802f000e026c11f800b0002311463d804704e6046c5b480490d8e058c0af84511d9607542aa80bf0a7216dc08e898a808f011c0ee807c80cf035c68c81e5019501262fa89e8803b019c00e8237005d00760178e95005e023c10280bf04e231ec10580490002002c00e804d04a6025c01a809f0a1a19ec03e85991e9a04cc13981d501e2046c29b801f14c605a404040978aba071c0e98a00803b00bc005808f040a02fc0ff84a31fc2110421e8391003a00d42ae81c30f2e06ba00ec02f011e081405f80490002002c0e5827118f62a4c28a84a31fc22e94635813309a21104105833d077e00740f280c31822025c1b381b3013d025e017808f040a07fc024836300fa06bc0fa81030a12025c425401d825e31dc64d8bfd04ee0db400e84cb02d6050431686330c7212bc337815504d20c02061c1e501863042047c02f0b163f84251800a809300bc047876f01aa0d8c017808f04e2081463d80d901ca3d341c085e712be01240008fcf03b2077412980471bb609f463a40e581aa00bc1388c7b01b20d8c047800103ba011c13980e681b30bb400040d5805e035406bc81503ba032a06ac02f011e035410081f1188a082463d80bf0bb20bbc82a40d5805e1dbc04740cb902a32640ec8c80817f02fc333404988ce076c017804d0d66)) (q (ReplayFast.packedGroup 6 0x7477240e3803a038a059c01d016500c600e8030809f00740274037803a00da01ec01d007900e600e803882eb007429a4173803a0b920b8c01d062105be00e8d3e82db007484f4027803a009a0b5c01d0e9d05a600e8b8282c700745e2415f803a29ea0aec01d1779056600e8b4e82af00745044155803a2f0a0a9c01d16f1054600e8bc0829f0074402414d803a233a0a5c01d11b5052600e8bca828f00745e34143803a2d420a0c01d12f104d600e8b96826700745054131803a2372097c01d17a504b600e8b98823700744bd4111803a2df2087c01d17a1042e00e89a08213007453f4105803a2a12081c01d12ed03f600e897e81f300744b240f3803a2602078c01d173903be00e8b9481cb00744b640d3803a1fb2067c01d16a5032600e8816818b007419b40c3803a3962060c01d164502fe00e8b28817b007459640bb803a254a05cc01d166102d600e8a10815f007450740a7803a27b2052c01d1419027e00e89fa813300744e64091803a284a041c01d13b501f600e891a80f7007419a4077803a2d62038c01d170101b600e8bd480d700745cf406380da00b201ac06b006a04844ef800113b20be40dd4035806a01ac2e3800d0022048409283cf00c6278c48a89e101d601da01ac06b001a004406b8403006a0dcc0908125093600ec4f1806381da245201dc46d1e2500d624d806b024a04841e685c7006a003406b891500762764229804913d100d61ef83cf001a001c48a89e713b203b40758063006a278c000813b00e20be424391170192069a035c01d00d6276a038c011005a10e41c1823480d7007484f800d002204744ae80ed01d62d4c0358b4f00e22d4403bcbdd1eba00b2038c01d023a25740768b5308da003400880d700d62d3c24586a70d1244340ea406b803a427c08e895d01d60034008802716ae1224003800f01f2393c035911708d2172c11c406b803a04744ae8007213e018c0068011004e2d5c075800f01f22e3452d80ed01ae00b47a9841f09da3bda028c01d1cb50136038802c80831e54016c01d009a0104028802d13fa062477789cf0afe06f2026c041009a286a028c0510082287a026c02d024a00b409c81270242217448e806b01d603b424c846d18722fa4081840d1ea60132035c0ed14310146016812500822774020891d005a014450e801d13fa175c016808306060cd406689ee80830484016c01d005a2ee4503811f11b2009c001801103122e4c17d8b4c805b007403588011d822eec5038041023e03f4082814d11b200b41528b4d03121dcc5c9406b808203b403586a909ee00740768bb509320294225406b803a2edc0088bb517d22ddc5738f5522b50146090847713fa02344ee404d942e00740908bb2808300740a74035801a0242016c121003a2db400e8041009a009c01a801d005a04843ee402d82420074016859916f900b600e8041066a013c016804d00a21f9408e80f312ca2dec244808b007e029a028ce3100960032026c01d00060044035804b85f60622020c01d0092010400180110312449417c87dd019d012600e906280830074013803582422e02016c01d02422e0a015c2f705723852014c131026a011a008c011037600440f78e95008d004609c801d002200ac01680b5006a17e400180d7005200740d780d4806b0074088802d805600447a685950412001c04e803502c500ae00e8077000e00b400e8011132a00ac06980d4805b0074080811d017a0352015c595013a13f40b183930f2d004600e802d005604e4008804117a1004600e8011005644740168383027202d42fc807b01aa283c08f808b0172035c47080570346013407281d7021644ac710402d809217e40164049803a04e40158110805b007407680d48057007409c8011009200b45a7804d00560342024c01d002204e45a6804d0056053a016c01d0022166409c802d16a601340158c23141900b600e801100ea04e47a6853313ea2d4402681150057001c7a68489015e032a008c01d002201ac003807d132a000c2ca809d096200ac14b8441009600b408d833f08c20a84181810f003a030411690a2805b00744ca859500221ed416985d1009600ac220829700fa001c04e85ab00d6000c0168049009e027a016c01d132a1664015801100fa001c2ca809d05a6012c220829709fe013c016404b803a2654008807d000e165404e801d096216540038335188a04cc169804a805701f40158010805b00741c18e491be6391c2b5814900f500ae00e89950b32001c2ca809d017e12c40e7802b028603c2008c01d000e01f44ca8637005a3a4c00885950b3202742d580bb066e030c04c40118022110421c850f1d3e135c02880db07f50146749807d04290046749801d132a01f40358637005a0314008850f000e173c2e680511f36007456f8f7701de064c6c1816b1a7503be075813a80a300740974011802207ac028800703f6067c2cc80bb841e3c1a008c0bb0c4a41f400840c5803a00b431b807d132a0a5c5f080c501de05bc0bd8e9315dd03be00e800703d60cdc061809900c63f4c64940c58a1e3a7c26b83f2817702ec0b8818b1b3502ee6fa81791ae100b600e806b000e01f44ca80031da609c4016801d0b2a02742d5834b0ba6118405d8193066a013c6fc82771d2634e2016c01d132a00b416f826d09120424841402d803a) (ReplayFast.packedGroup 6 0x3ac04581670276015c0948b8d010239a40a58173023100ce020802100ba019407180ed009a0ff40bc803280cb010408e813080bb039c00a804d8082000c07680531e2a05dc094402180420106092804100a603b409080e0808301040938499009a0484070814f027e04ac04580dd00ae2ffc734812c809b0484020813901c204fc0c7812d01ba0af406c816301d2004c0724041808209ec09c8121002a03b40248053025a2c4406e4041801a04e4090814f0baa3bd4373866901620372019c0db0289008608f8130803702a402040198036002c00c81e7001a09c470840198056002c00d80b7003206ac73c81da80370304051805900550066051801919fa00cc0158065001d00667128e3f197a37dc005801b1ab2443c00c82790279006e65e8df7001601a475280211ca2374c00d81f30c2e196c7538165047900a60368029011e165402e401380e60134009409f813e0352035c0d500d60332027c04f01a9034603580d0802b01ac00a4179881a0352063c0c701a902b605680d4810f021c06a40ff81fe03520bac3e501a9005e00b80d482e70a1c06a40ab815603520b7c40901a905b632880d482c71d7406a415f8c5203520aed10d01a9056e5ba80d482b3114c06a415792b603520aaced501a901e603c80d482a713ac06a414f80d6289a0a6c06b02c5052e035815e828b01ac0ae413f80d627c209ac06b02b1014e0358052826301ac0ab412d80d62892095c06b0ea904a60358154823301ac0a9411780d6053a08ac40301a9040e20c80d481e3107406a40ef8aea0352074c4e901a9039e20f80d481cb01ac4d240e380d6040a070c06b123d037e29c80d481bb01ac4ef40bf845e035204ec5f901a9020603580be80db165404e806c80c30234030806901010016002802a81b701ac0c0807300c603ac06840d3823e048c03e40818102026c014409f8ab6027a066c55b2009013e2ad804e818f156c2e040ad8ab62faa055c55b02e901e62ad855480b3016403c409f89a61702044c39901420fd203fc00302520002004c0090a9a0222037c557046200bc2f5406980d6072a02ec00700d9006e00d832e809f01ac056400580de0012016c181015200b2013c2d3023100360068125004e0036027800d024e01a202ac06f0089013e0728127001a02aa013c11d013d003600180ed009e276404f89ff001a27ac02e800b1cd2280c78a83fd000a015405b80270eba267a02ec00701a5013e09080eb000e03b4001812d01a601ac0778f5d0276022c039809b00fe03441fe8f15007603c41b98bd90051003605580ed001a048400189d913fe2c44501400d824e03ac00380ed04f6000c09089ff001a01242368499004e013c502800f00ba169402b899f1396031c29b80931f3a0ff406640d7843a00aa06ac00d004d034e02b808a81a30e2c01640ad815a10f2002c0e9000903360708004815302a4002406f80de0012031c0630009032e06d800481830374002406580ca001205bc1d70009016602c800481430284002405780ae001202ac0550009017616e805c81630c1c073403b893200ea004c00b001102be00581fa805b0f0c01640a9885e00b2037c06f0059027627e802c80bf017c016409b872a00b2047c39300590236242802c80ff001c0ca406d80160272013c08d004e02c40e3402781aa01fc047808d02ee01b4001802680ff0234056807e811f0484046ca01015e035c17b80008113002c0d14085813602dc0c2808881031424016406b801606ea013c0270009008e2028eb50bbe177429984591cca045a008c48902764374007400d8312002e0018e9503de002a001c011015200440c480110a52003400182fb0102166409c815b000a04b4060806b01de1264042841b07b200b40118135079a0f5c11340818006004404680810022012c046808f0e7604aa054c05502560232047c0d30bfa1fea025c08d00060044025808102e5012e046800305f2012a046c189002101fe08f800480e7121c0164067816a047407e405b823a050202ac05500a207a40628257037204fa028c05102f2038a02ac0070e75014603f805b01c500a61e3802c802b00a400a404b8bfa29f2023c0bb023a0262015ce9300560852022c0df00e60012015c1b903a100a609280d0802b247c0908102800b05b4003802b00520014001804b0021001602280510316023c07682f51b5613dc3548005029611c400a8f15215604540a281308053001c01582f700060114028818b011e03b417a8005002a048478a885f08321004432814510c100160c5808f0052022c0dd800503de243c0234045802a3d3400380cb09ba16a45208067091205bc234402b8322053200ac04503220054022807b0056015200ac015011a0144169800700ba019a046c08d03220112046c08d03050056022819103060054028808d808a05fc17a8471011a061a02ac17b0089005600a807b008a048442c8857005705b418180cc802b01140c5808f05aa01540228015015200ac0c8c12110b100ae062802a8317040403341878b8e01120c1c86902420112030c061005906061c8802c82ff03b4033417b8242215a0a8c8c9005904560bd814b084a054200ec01d022905f600e8d30812f007404b40d5803a0352034c01d00d1034600e80d0802b007400a4045803a01120bdc01d045105e600e819082ef))) (q (q (ReplayFast.packedGroup 5 0x4e00f80090026001200fc0150206000c00e849b1aaa1aa4008802101da007c0974021802a040c001801d09363554354801f004203b400a80090206000c00e849b1aaa1a9c32f81111f5e033a010c015003a0024001810309363554354801f000a16d400380ed023e022c68580a10732010c02283fb0212087429980fe803f025400a401d802a000c033801d01da3d74087401d800a0024033801380e6060408f80ed0152018c07580d0801302d400a8003000a00440b580910206004c03e8f3300120292009c01301da0292009c0150006040c78a4005800a00340b88013003a019c00f803301f1007e00a81030006126c6aa86a70d12197c2d0801f02ba011a00fc07d01ea020a009c015000a00340b881030936000c08080ed01d6001c007801b003e355400986a70cbe1a240108f150149008600a8faf02ba050a00fc015000a02d4038814901ee057a009c015020603e40768f150221001600a801f00260014081849b0006030c0238d551e92057200fc01300b6001609980150026000c08a807d016a126c6aa800b0d4e1aac34486a301a60014035809902b6037c0498455010e042c05b8054800b002c03e8099002a0454001849b1aaa1aac35186a70d120f3406f817508aa00140438017816e05f2009c015002e04cc00f811501da004c0528003016a042c0418be902a60b043db401f802e04cc07680a50476005200bc0150006126c076801702aa1a9c344801f02de3d7405e401f802a051c7708148802f047c07d80eb00e6018c0898013000e03b4007802b013606c406880cb0691004600b801f0022047c03e401f81da00540068003002203c400f8be90d4e3ad40ab811f0131007e08f80a480230054006802101da03ac003813b001e015c01e80230936040c0c6801f021e051c73385c90021008e010800701d6003c0768003002a001c006810317d2006c3538eb502ad008600a8003001a175400b803700fa126c081818d01fa007c0a0859902362fa47ae86a70152008a00fc01509360f340ac401b802a000c05e803b1e2a3d741b980b900e6017c0144017802a175c00b804b02060404010898f1fce1aa427b811d0776029200bc0150042000c00685d50082006c0188325007216b423981031fce00ec7ae86a706e6023400b813302a2043400f81230059006e00a8021001a1754001810308f23f9c08e86a7014a3ad400b8f5d0bbe04cc29981230035010608e816a8067047405340218246175c0038107001a0314028859900420ff400a85d700a2040424d818d00cd00862eb804b011202ac03c8e4c802b00540208033029a000c0108131022e03b40068053026a) (ReplayFast.packedGroup 3 0x170c0b4401380060054006800500263d3403a80ad188a040c00e804f0aae384200ec0150056001400980751e9a031c0818a410032009c0174013802a00440158013003a03cc0768f5d025d0076008811d0121004e00880c9000a01840098107025d004e00a81031cd500260088096800b003400a8013001600740048005003e126c0b6821d0146047c02c80450142003c0128214803f004c00e80150936035c0b640138026004400f8021816603ca00fc015003a027408184771fce1ab4364800900260014057801f222601bc299854d023a03bc09b80bb017e02a4708401f802a040c0048005023e02a473c802f00fd)) (q (ReplayFast.packedGroup 2 0x34c001c0130022000c002800b016e007c08240058006004c0058016800700540018103000e002c0078013000a3d3403a816103d6027c00c8084801f00440104007802a03ac00380ed02060044007801f0036007403b401f82ee001200ec16501d600142448007001a0044007803f00ae39a4024807b0606) (ReplayFast.packedGroup 0 0x1a000401a82f7000a007c0048002800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27659 : (runProg 6 (evenMask 217) (s27659,get4 s27659 0) p27659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h48 h70 h78 h79 h87 h90 h94 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u112 := (R u48 Z2435 48)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s27659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4554,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1158,(R (R Z5264 u79 79) u93 93),Z1158,Z1158⟩,⟨(R u48 Z2051 48),(R (R Z6722 u70 70) u94 94),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z3318,(R Z7697 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z200 1),Z4796,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1381,Z5378,Z1381,Z1381⟩,⟨(R u107 Z2271 107),(R Z6938 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3654⟩,⟨⟨Z565,Z4888,Z565,Z565⟩,⟨(R (R Z1542 u14 14) u62 62),Z5490,(R (R Z1542 u14 14) u62 62),(R (R Z1542 u14 14) u62 62)⟩,⟨Z2664,Z7399,Z2664,Z2664⟩,(R Z4000 u90 90)⟩,⟨⟨Z1003,Z5020,Z1003,Z1003⟩,⟨Z1775,Z5669,Z1775,Z1775⟩,⟨Z2872,(R Z7522 u94 94),Z2872,Z2872⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4608,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R Z5286 u79 79),Z1203,Z1203⟩,⟨(R u48 Z2067 48),Z6794,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z3437,Z7749,Z3437,Z3437⟩⟩,⟨⟨Z333,(R (R Z4815 u87 87) u93 93),Z333,Z333⟩,⟨Z1411,(R (R Z5420 u87 87) u93 93),Z1411,Z1411⟩,⟨(R u48 (R u16 Z2454 16) 48),(R Z6968 u70 70),(R u48 (R u16 Z2454 16) 48),(R u48 (R u16 Z2454 16) 48)⟩,Z3722⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z4930 u79 79),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1586,(R Z5522 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2720 113),(R Z7422 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4062⟩,⟨⟨Z1024,(R Z5198 u79 79),Z1024,Z1024⟩,⟨Z1849,(R Z5721 u93 93),Z1849,Z1849⟩,⟨(R u43 Z3009 43),Z7567,(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4740 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1224,Z5318,Z1224,Z1224⟩,⟨(R Z2101 u112 112),Z6823,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z3506,(R Z7788 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z363,(R Z4837 u90 90),Z363,Z363⟩,⟨Z1428,(R Z5442 u90 90),Z1428,Z1428⟩,⟨(R u113 Z2519 113),Z7068,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3823⟩,⟨⟨Z907,Z4956,Z907,Z907⟩,⟨(R u16 Z1628 16),(R Z5588 u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2813,(R Z7452 u128 128),Z2813,Z2813⟩,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨Z1040,(R Z5218 u79 79),Z1040,Z1040⟩,⟨Z1884,Z5764,Z1884,Z1884⟩,⟨(R Z3075 u58 58),(R Z7599 u94 94),(R Z3075 u58 58),(R Z3075 u58 58)⟩,(R Z4410 u87 87)⟩⟩,⟨⟨⟨Z177,(R Z4777 u79 79),Z177,Z177⟩,⟨(R Z1251 u87 87),(R Z5349 u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2230 107),Z6857,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3574⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4864,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1461 u90 90),Z5465,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u113 Z2616 113),(R Z7109 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3875⟩,⟨⟨Z986,(R Z4987 u90 90),Z986,Z986⟩,⟨Z1647,(R Z5628 u90 90),Z1647,Z1647⟩,⟨Z2847,Z7490,Z2847,Z2847⟩,(R Z4240 u79 79)⟩,⟨⟨Z1107,(R (R Z5240 u79 79) u90 90),Z1107,Z1107⟩,⟨Z2003,Z5798,Z2003,Z2003⟩,⟨(R Z3236 u47 47),Z7644,(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1162,(R Z5269 u79 79),Z1162,Z1162⟩,⟨Z2055,Z6736,Z2055,Z2055⟩,⟨Z3352,Z7706,Z3352,Z3352⟩⟩,⟨⟨(R Z269 u14 14),Z4801,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1388,Z5386,Z1388,Z1388⟩,⟨(R u107 Z2278 107),(R (R Z6945 u70 70) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3680⟩,⟨⟨(R u74 Z594 74),Z4898,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1574,Z5496,Z1574,Z1574⟩,⟨Z2674,Z7403,Z2674,Z2674⟩,(R Z4008 u93 93)⟩,⟨⟨Z1007,Z5038,Z1007,Z1007⟩,⟨(R Z1781 u114 114),Z5683,(R Z1781 u114 114),(R Z1781 u114 114)⟩,⟨(R u118 Z2879 118),(R Z7531 u94 94),(R u118 Z2879 118),(R u118 Z2879 118)⟩,(R Z4320 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4636,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1207,(R Z5294 u79 79),Z1207,Z1207⟩,⟨Z2078,Z6798,Z2078,Z2078⟩,⟨Z3464,(R Z7769 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z4820 u87 87),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1415,(R Z5424 u87 87),Z1415,Z1415⟩,⟨(R u49 Z2491 49),(R Z6977 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4936 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1590,(R Z5543 u87 87),Z1590,Z1590⟩,⟨(R u126 (R u118 Z2774 118) 126),Z7428,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩,Z4076⟩,⟨⟨Z1028,(R Z5204 u79 79),Z1028,Z1028⟩,⟨Z1862,(R Z5739 u93 93),Z1862,Z1862⟩,⟨(R u107 Z3031 107),Z7572,(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z4368⟩⟩,⟨⟨⟨Z159,Z4747,Z159,Z159⟩,⟨Z1239,Z5326,Z1239,Z1239⟩,⟨(R Z2177 u10 10),Z6833,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z3521,Z7803,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z367 16),Z4845,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1433,Z5446,Z1433,Z1433⟩,⟨(R u49 Z2526 49),Z7076,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3829⟩,⟨⟨(R Z932 u114 114),Z4960,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u16 Z1633 16),(R (R Z5604 u90 90) u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2821,(R Z7456 u94 94),Z2821,Z2821⟩,(R Z4208 u79 79)⟩,⟨⟨Z1065,(R (R Z5223 u79 79) u87 87),Z1065,Z1065⟩,⟨Z1888,Z5770,Z1888,Z1888⟩,⟨(R u122 Z3082 122),Z7606,(R u122 Z3082 122),(R u122 Z3082 122)⟩,(R (R Z4426 u90 90) u93 93)⟩⟩,⟨⟨⟨Z183,(R Z4783 u79 79),Z183,Z183⟩,⟨Z1267,Z5354,Z1267,Z1267⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z6871,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3591⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4869,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1467,Z5470,Z1467,Z1467⟩,⟨Z2645,Z7131,Z2645,Z2645⟩,Z3883⟩,⟨⟨Z991,Z4999,Z991,Z991⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R Z5649 u90 90),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨Z2857,(R Z7500 u128 128),Z2857,Z2857⟩,(R Z4252 u79 79)⟩,⟨⟨(R u118 Z1128 118),(R (R Z5246 u79 79) u90 90),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z2020 u47 47),Z5819,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7653 u94 94),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨Z35,Z4576,Z35,Z35⟩,⟨Z1166,(R Z5274 u79 79),Z1166,Z1166⟩,⟨Z2059,Z6780,Z2059,Z2059⟩,⟨Z3372,(R Z7722 u128 128),Z3372,Z3372⟩⟩,⟨⟨(R Z273 u14 14),Z4805,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1394,Z5404,Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R Z6959 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3707⟩,⟨⟨(R u74 Z607 74),(R Z4922 u79 79),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1578,Z5507,Z1578,Z1578⟩,⟨(R Z2678 u114 114),Z7411,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z4026⟩,⟨⟨Z1016,Z5051,Z1016,Z1016⟩,⟨(R u107 Z1815 107),Z5706,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7536 u94 94),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩,(R Z4328 u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4720,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1212,(R Z5307 u79 79),Z1212,Z1212⟩,⟨Z2085,Z6806,Z2085,Z2085⟩,⟨Z3491,(R (R Z7775 u94 94) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u16 Z355 16),(R Z4826 u90 90),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1420,(R Z5430 u87 87),Z1420,Z1420⟩,⟨(R u113 Z2511 113),(R (R Z7001 u70 70) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4940,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,(R Z5548 u87 87),Z1605,Z1605⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7436,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z4088⟩,⟨⟨Z1032,(R (R Z5209 u79 79) u90 90),Z1032,Z1032⟩,⟨Z1873,Z5753,Z1873,Z1873⟩,⟨(R u107 Z3041 107),Z7580,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R (R Z4378 u87 87) u93 93)⟩⟩,⟨⟨⟨Z164,(R Z4769 u79 79),Z164,Z164⟩,⟨Z1243,(R Z5331 u87 87),Z1243,Z1243⟩,⟨(R u122 (R u74 Z2201 74) 122),Z6843,(R u122 (R u74 Z2201 74) 122),(R u122 (R u74 Z2201 74) 122)⟩,⟨Z3542,(R Z7822 u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u16 Z371 16),(R Z4853 u93 93),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1447,Z5451,Z1447,Z1447⟩,⟨(R u49 Z2588 49),(R Z7086 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3858⟩,⟨⟨Z941,(R (R Z4966 u87 87) u90 90),Z941,Z941⟩,⟨Z1638,(R Z5610 u90 90),Z1638,Z1638⟩,⟨(R Z2835 u87 87),Z7463,(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4216 u79 79)⟩,⟨⟨Z1095,(R (R Z5231 u79 79) u87 87),Z1095,Z1095⟩,⟨Z1956,Z5776,Z1956,Z1956⟩,⟨(R u122 Z3094 122),Z7618,(R u122 Z3094 122),(R u122 Z3094 122)⟩,(R Z4454 u90 90)⟩⟩,⟨⟨⟨Z187,Z4787,Z187,Z187⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R Z5364 u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨(R u43 Z2245 43),(R Z6889 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3608⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),Z4875,(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨(R Z1487 u13 13),Z5475,(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2649,(R Z7139 u94 94),Z2649,Z2649⟩,Z3974⟩,⟨⟨Z995,(R Z5009 u93 93),Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5659 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2862 u54 54),Z7506,(R Z2862 u54 54),(R Z2862 u54 54)⟩,(R Z4262 u90 90)⟩,⟨⟨Z1150,(R Z5250 u79 79),Z1150,Z1150⟩,⟨Z2041,Z5832,Z2041,Z2041⟩,⟨(R u48 Z3270 48),(R (R Z7659 u94 94) u128 128),(R u48 Z3270 48),(R u48 Z3270 48)⟩,(R Z4522 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4588,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1172,(R Z5279 u79 79),Z1172,Z1172⟩,⟨(R u48 Z2063 48),Z6785,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z3380,(R Z7736 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z320,Z4810,Z320,Z320⟩,⟨Z1407,Z5414,Z1407,Z1407⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z6963 u70 70),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,Z3715⟩,⟨⟨(R u16 Z782 16),(R (R Z4926 u79 79) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1582,(R (R Z5514 u87 87) u90 90),Z1582,Z1582⟩,⟨(R u49 Z2699 49),Z7415,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z4038⟩,⟨⟨Z1020,(R (R Z5194 u79 79) u87 87),Z1020,Z1020⟩,⟨(R u107 Z1828 107),(R Z5711 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u126 (R u122 Z2984 122) 126),(R Z7545 u128 128),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4736,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1219,(R Z5314 u90 90),Z1219,Z1219⟩,⟨(R Z2096 u112 112),Z6815,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z3498,(R (R Z7781 u94 94) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z359,(R Z4831 u90 90),Z359,Z359⟩,⟨Z1424,(R Z5434 u90 90),Z1424,Z1424⟩,⟨(R u113 Z2515 113),(R (R Z7006 u70 70) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3794⟩,⟨⟨Z883,(R Z4952 u87 87),Z883,Z883⟩,⟨(R (R Z1623 u79 79) u87 87),(R Z5581 u87 87),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨Z2797,Z7445,Z2797,Z2797⟩,Z4112⟩,⟨⟨Z1036,(R Z5213 u79 79),Z1036,Z1036⟩,⟨Z1879,Z5758,Z1879,Z1879⟩,⟨Z3052,(R Z7588 u94 94),Z3052,Z3052⟩,(R Z4392 u87 87)⟩⟩,⟨⟨⟨Z173,(R (R Z4773 u79 79) u93 93),Z173,Z173⟩,⟨Z1247,(R Z5339 u87 87),Z1247,Z1247⟩,⟨(R u43 Z2224 43),(R Z6850 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3547⟩,⟨⟨Z386,Z4859,Z386,Z386⟩,⟨Z1457,(R Z5458 u93 93),Z1457,Z1457⟩,⟨(R u113 Z2605 113),(R Z7098 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3862⟩,⟨⟨Z971,(R Z4976 u87 87),Z971,Z971⟩,⟨(R u16 Z1642 16),(R Z5616 u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2839 u87 87),(R Z7478 u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4228 u79 79)⟩,⟨⟨Z1100,(R (R (R Z5236 u79 79) u90 90) u93 93),Z1100,Z1100⟩,⟨(R Z1969 u54 54),Z5787,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z3220,Z7635,Z3220,Z3220⟩,(R Z4466 u90 90)⟩⟩,⟨⟨⟨Z191,Z4791,Z191,Z191⟩,⟨Z1318,Z5373,Z1318,Z1318⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z6934 u70 70),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,Z3620⟩,⟨⟨(R u107 Z547 107),Z4880,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1521,Z5482,Z1521,Z1521⟩,⟨Z2654,Z7147,Z2654,Z2654⟩,Z3990⟩,⟨⟨Z999,Z5014,Z999,Z999⟩,⟨Z1746,Z5664,Z1746,Z1746⟩,⟨(R Z2866 u54 54),Z7514,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4276⟩,⟨⟨Z1154,(R Z5257 u79 79),Z1154,Z1154⟩,⟨(R Z2047 u111 111),(R (R Z6597 u94 94) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u48 Z3281 48),Z7689,(R u48 Z3281 48),(R u48 Z3281 48)⟩,(R Z4540 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4556,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1159,(R (R Z5265 u79 79) u93 93),Z1159,Z1159⟩,⟨Z2052,(R Z6725 u70 70),Z2052,Z2052⟩,⟨Z3320,(R Z7700 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z206 1),Z4798,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1382,Z5379,Z1382,Z1382⟩,⟨(R u107 Z2272 107),(R Z6940 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3671⟩,⟨⟨(R u16 Z582 16),Z4890,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5491,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨Z2671,Z7400,Z2671,Z2671⟩,Z4002⟩,⟨⟨Z1004,Z5025,Z1004,Z1004⟩,⟨(R Z1778 u114 114),Z5671,(R Z1778 u114 114),(R Z1778 u114 114)⟩,⟨Z2873,Z7525,Z2873,Z2873⟩,(R Z4314 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4624,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1204,(R Z5288 u79 79),Z1204,Z1204⟩,⟨Z2068,Z6795,Z2068,Z2068⟩,⟨Z3460,Z7754,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R Z4816 u87 87),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1412,(R Z5421 u87 87),Z1412,Z1412⟩,⟨(R u48 (R u16 Z2455 16) 48),(R (R Z6970 u70 70) u128 128),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,Z3733⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z4931 u79 79),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1587,(R (R Z5532 u87 87) u93 93),Z1587,Z1587⟩,⟨(R u126 (R u118 Z2762 118) 126),Z7424,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,Z4064⟩,⟨⟨Z1025,(R Z5199 u79 79),Z1025,Z1025⟩,⟨Z1850,(R Z5722 u93 93),Z1850,Z1850⟩,⟨(R u43 Z3011 43),Z7568,(R u43 Z3011 43),(R u43 Z3011 43)⟩,Z4358⟩⟩,⟨⟨⟨Z139,Z4741,Z139,Z139⟩,⟨Z1226,Z5321,Z1226,Z1226⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6824,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3512,(R (R Z7790 u94 94) u128 128),Z3512,Z3512⟩⟩,⟨⟨(R u16 Z364 16),(R Z4838 u93 93),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1429,(R Z5443 u93 93),Z1429,Z1429⟩,⟨(R u113 Z2520 113),Z7069,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3825⟩,⟨⟨Z921,Z4957,Z921,Z921⟩,⟨Z1629,(R Z5594 u90 90),Z1629,Z1629⟩,⟨Z2815,(R Z7453 u94 94),Z2815,Z2815⟩,(R (R Z4202 u79 79) u90 90)⟩,⟨⟨Z1041,(R Z5219 u79 79),Z1041,Z1041⟩,⟨Z1885,Z5765,Z1885,Z1885⟩,⟨(R Z3076 u58 58),(R Z7600 u94 94),(R Z3076 u58 58),(R Z3076 u58 58)⟩,(R Z4418 u87 87)⟩⟩,⟨⟨⟨Z178,(R Z4778 u79 79),Z178,Z178⟩,⟨(R Z1252 u87 87),(R Z5351 u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2238 107),Z6858,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3575⟩,⟨⟨(R Z402 u70 70),Z4865,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1462 u90 90),Z5466,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u113 Z2617 113),Z7118,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3880⟩,⟨⟨(R Z988 u87 87),(R Z4988 u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1656,(R Z5634 u90 90),Z1656,Z1656⟩,⟨Z2848,Z7491,Z2848,Z2848⟩,(R Z4242 u79 79)⟩,⟨⟨Z1109,(R (R Z5241 u79 79) u90 90),Z1109,Z1109⟩,⟨Z2006,Z5803,Z2006,Z2006⟩,⟨(R Z3237 u47 47),Z7646,(R Z3237 u47 47),(R Z3237 u47 47)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1163,(R Z5270 u79 79),Z1163,Z1163⟩,⟨Z2056,(R Z6739 u94 94),Z2056,Z2056⟩,⟨Z3353,Z7707,Z3353,Z3353⟩⟩,⟨⟨Z270,(R Z4802 u93 93),Z270,Z270⟩,⟨Z1391,Z5387,Z1391,Z1391⟩,⟨(R u45 Z2298 45),(R Z6946 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3682⟩,⟨⟨Z599,Z4900,Z599,Z599⟩,⟨Z1575,Z5498,Z1575,Z1575⟩,⟨(R Z2675 u114 114),Z7405,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z4010⟩,⟨⟨Z1008,Z5041,Z1008,Z1008⟩,⟨(R Z1782 u114 114),Z5694,(R Z1782 u114 114),(R Z1782 u114 114)⟩,⟨(R u118 Z2882 118),(R Z7532 u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z4322⟩⟩,⟨⟨⟨Z88,Z4678,Z88,Z88⟩,⟨Z1208,(R Z5299 u79 79),Z1208,Z1208⟩,⟨Z2079,Z6800,Z2079,Z2079⟩,⟨Z3465,(R Z7770 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R Z4822 u87 87),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1416,(R Z5425 u87 87),Z1416,Z1416⟩,⟨(R u49 Z2495 49),(R (R Z6981 u70 70) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4937,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,(R Z5544 u87 87),Z1591,Z1591⟩,⟨(R u126 (R u118 Z2775 118) 126),Z7429,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩,(R Z4080 u93 93)⟩,⟨⟨Z1029,(R Z5205 u79 79),Z1029,Z1029⟩,⟨Z1866,(R Z5747 u93 93),Z1866,Z1866⟩,⟨(R u107 Z3033 107),(R Z7577 u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4370 u87 87) u90 90)⟩⟩,⟨⟨⟨Z160,Z4748,Z160,Z160⟩,⟨Z1240,(R (R Z5327 u87 87) u90 90),Z1240,Z1240⟩,⟨(R (R Z2178 u10 10) u58 58),Z6834,(R (R Z2178 u10 10) u58 58),(R (R Z2178 u10 10) u58 58)⟩,⟨Z3524,(R Z7807 u128 128),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z368 16),Z4846,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1444,Z5447,Z1444,Z1444⟩,⟨(R u49 Z2532 49),(R Z7081 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3830⟩,⟨⟨(R (R Z933 u90 90) u114 114),Z4962,(R (R Z933 u90 90) u114 114),(R (R Z933 u90 90) u114 114)⟩,⟨Z1634,(R (R Z5607 u90 90) u93 93),Z1634,Z1634⟩,⟨Z2827,(R Z7458 u94 94),Z2827,Z2827⟩,(R (R Z4210 u79 79) u93 93)⟩,⟨⟨Z1067,(R (R (R Z5224 u79 79) u87 87) u93 93),Z1067,Z1067⟩,⟨Z1889,Z5771,Z1889,Z1889⟩,⟨Z3087,Z7609,Z3087,Z3087⟩,(R Z4430 u90 90)⟩⟩,⟨⟨⟨Z184,Z4784,Z184,Z184⟩,⟨Z1276,Z5357,Z1276,Z1276⟩,⟨Z2242,(R Z6873 u128 128),Z2242,Z2242⟩,Z3596⟩,⟨⟨(R u78 (R u74 Z496 74) 78),Z4870,(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1468,Z5472,Z1468,Z1468⟩,⟨Z2646,(R Z7136 u128 128),Z2646,Z2646⟩,Z3884⟩,⟨⟨Z992,Z5001,Z992,Z992⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(R Z5651 u90 90),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨Z2858,Z7501,Z2858,Z2858⟩,Z4254⟩,⟨⟨(R u118 Z1134 118),(R (R Z5247 u79 79) u93 93),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2021 u47 47),Z5824,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7654 u94 94),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z5276 u79 79),Z1167,Z1167⟩,⟨(R u48 Z2060 48),Z6781,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z3373,(R Z7731 u128 128),Z3373,Z3373⟩⟩,⟨⟨Z300,Z4806,Z300,Z300⟩,⟨Z1395,Z5405,Z1395,Z1395⟩,⟨(R u45 Z2307 45),(R Z6960 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3708⟩,⟨⟨(R Z616 u80 80),(R (R Z4923 u79 79) u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1579,(R (R Z5509 u87 87) u90 90),Z1579,Z1579⟩,⟨(R Z2680 u114 114),Z7412,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4028⟩,⟨⟨Z1017,Z5053,Z1017,Z1017⟩,⟨(R u107 Z1818 107),(R Z5708 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R (R Z7538 u94 94) u128 128),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4728,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1213,(R Z5309 u79 79),Z1213,Z1213⟩,⟨Z2088,(R Z6809 u94 94),Z2088,Z2088⟩,⟨Z3493,(R Z7776 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z356,(R (R Z4827 u90 90) u93 93),Z356,Z356⟩,⟨Z1421,(R Z5431 u90 90),Z1421,Z1421⟩,⟨(R u113 Z2512 113),(R (R Z7002 u70 70) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4942,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z5550 u87 87),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨Z2787,Z7441,Z2787,Z2787⟩,Z4092⟩,⟨⟨Z1033,(R Z5210 u79 79),Z1033,Z1033⟩,⟨Z1875,Z5754,Z1875,Z1875⟩,⟨(R u107 Z3042 107),Z7583,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4382 u87 87)⟩⟩,⟨⟨⟨Z166,(R (R Z4770 u79 79) u87 87),Z166,Z166⟩,⟨Z1244,(R Z5334 u87 87),Z1244,Z1244⟩,⟨(R u43 Z2212 43),(R Z6847 u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3543,Z7834,Z3543,Z3543⟩⟩,⟨⟨Z372,(R Z4855 u93 93),Z372,Z372⟩,⟨Z1448,Z5453,Z1448,Z1448⟩,⟨(R u113 Z2602 113),(R Z7094 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3859⟩,⟨⟨Z959,(R Z4969 u87 87),Z959,Z959⟩,⟨(R u16 Z1639 16),(R Z5611 u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2836 u87 87),Z7465,(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4220 u79 79)⟩,⟨⟨Z1096,(R (R Z5232 u79 79) u87 87),Z1096,Z1096⟩,⟨(R Z1964 u54 54),Z5778,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R Z3103 u128 128),(R Z7622 u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R Z4456 u90 90)⟩⟩,⟨⟨⟨Z188,(R Z4788 u93 93),Z188,Z188⟩,⟨Z1308,(R Z5367 u93 93),Z1308,Z1308⟩,⟨(R u43 Z2246 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3613⟩,⟨⟨Z512,Z4876,Z512,Z512⟩,⟨(R Z1489 u13 13),Z5477,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2650,(R Z7140 u94 94),Z2650,Z2650⟩,Z3976⟩,⟨⟨Z996,(R Z5011 u93 93),Z996,Z996⟩,⟨Z1731,(R Z5660 u93 93),Z1731,Z1731⟩,⟨(R Z2863 u54 54),Z7507,(R Z2863 u54 54),(R Z2863 u54 54)⟩,Z4266⟩,⟨⟨Z1151,(R Z5252 u79 79),Z1151,Z1151⟩,⟨(R (R Z2043 u101 101) u111 111),Z5834,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z3271,Z7661,Z3271,Z3271⟩,(R Z4530 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4592,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1173,(R Z5281 u79 79),Z1173,Z1173⟩,⟨(R u48 Z2064 48),Z6787,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z3382,(R Z7738 u94 94),Z3382,Z3382⟩⟩,⟨⟨Z321,Z4812,Z321,Z321⟩,⟨Z1408,Z5416,Z1408,Z1408⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z6964 u70 70),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,Z3716⟩,⟨⟨(R u16 Z783 16),(R Z4927 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1583,(R (R Z5515 u87 87) u90 90),Z1583,Z1583⟩,⟨(R u49 Z2700 49),Z7417,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4046⟩,⟨⟨Z1021,(R (R Z5195 u79 79) u90 90),Z1021,Z1021⟩,⟨(R u107 Z1830 107),(R Z5713 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u122 (R (R Z2996 u90 90) u114 114) 122),Z7552,(R u122 (R (R Z2996 u90 90) u114 114) 122),(R u122 (R (R Z2996 u90 90) u114 114) 122)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4737 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1220,Z5315,Z1220,Z1220⟩,⟨(R Z2097 u112 112),Z6819,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z3500,(R Z7782 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z360,(R Z4832 u90 90),Z360,Z360⟩,⟨Z1425,(R Z5437 u90 90),Z1425,Z1425⟩,⟨(R u113 Z2516 113),(R (R (R Z7008 u70 70) u94 94) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3795⟩,⟨⟨Z894,(R Z4953 u90 90),Z894,Z894⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(R Z5583 u87 87),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨Z2807,Z7447,Z2807,Z2807⟩,(R Z4192 u79 79)⟩,⟨⟨Z1037,(R Z5214 u79 79),Z1037,Z1037⟩,⟨Z1880,Z5760,Z1880,Z1880⟩,⟨Z3070,(R Z7596 u128 128),Z3070,Z3070⟩,(R Z4400 u87 87)⟩⟩,⟨⟨⟨Z174,(R Z4774 u79 79),Z174,Z174⟩,⟨(R Z1248 u87 87),(R Z5342 u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6851 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3550⟩,⟨⟨Z389,Z4860,Z389,Z389⟩,⟨Z1458,(R Z5460 u93 93),Z1458,Z1458⟩,⟨(R u113 Z2612 113),Z7099,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3863⟩,⟨⟨(R Z983 u87 87),(R Z4979 u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1643,(R Z5621 u90 90),Z1643,Z1643⟩,⟨Z2840,(R Z7482 u128 128),Z2840,Z2840⟩,(R Z4230 u79 79)⟩,⟨⟨Z1101,(R (R Z5237 u79 79) u90 90),Z1101,Z1101⟩,⟨(R u118 Z1981 118),Z5789,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z3232 u47 47),Z7638,(R Z3232 u47 47),(R Z3232 u47 47)⟩,(R Z4470 u93 93)⟩⟩,⟨⟨⟨Z192,Z4792,Z192,Z192⟩,⟨Z1360,Z5374,Z1360,Z1360⟩,⟨(R u43 Z2250 43),(R Z6935 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3633⟩,⟨⟨(R u107 Z548 107),Z4882,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1524,Z5484,Z1524,Z1524⟩,⟨Z2659,Z7158,Z2659,Z2659⟩,Z3992⟩,⟨⟨Z1000,Z5015,Z1000,Z1000⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨(R u118 Z2867 118),Z7516,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z4298⟩,⟨⟨Z1155,(R (R Z5258 u79 79) u93 93),Z1155,Z1155⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z6713 u70 70),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z3282,Z7691,Z3282,Z3282⟩,(R Z4542 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4558,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1160,(R (R Z5267 u79 79) u93 93),Z1160,Z1160⟩,⟨Z2053,(R (R Z6730 u70 70) u128 128),Z2053,Z2053⟩,⟨Z3322,(R Z7702 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z263,(R Z4799 u87 87),Z263,Z263⟩,⟨Z1383,Z5381,Z1383,Z1383⟩,⟨(R u107 Z2276 107),(R Z6941 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3672⟩,⟨⟨(R Z589 u10 10),Z4891,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1572,Z5493,Z1572,Z1572⟩,⟨Z2672,Z7401,Z2672,Z2672⟩,Z4004⟩,⟨⟨Z1005,Z5030,Z1005,Z1005⟩,⟨Z1779,Z5676,Z1779,Z1779⟩,⟨Z2876,Z7526,Z2876,Z2876⟩,(R Z4316 u87 87)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4626,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1205,(R Z5289 u79 79),Z1205,Z1205⟩,⟨(R u48 Z2069 48),Z6796,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z3462,(R Z7758 u128 128),Z3462,Z3462⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z4817 u87 87),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1413,(R Z5422 u87 87),Z1413,Z1413⟩,⟨(R u48 (R Z2456 u47 47) 48),(R (R Z6973 u70 70) u94 94),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,Z3756⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z4933 u79 79),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1588,(R (R Z5541 u87 87) u93 93),Z1588,Z1588⟩,⟨(R u126 (R u118 Z2768 118) 126),(R Z7425 u94 94),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩,(R Z4070 u90 90)⟩,⟨⟨Z1026,(R Z5200 u79 79),Z1026,Z1026⟩,⟨Z1853,(R Z5726 u93 93),Z1853,Z1853⟩,⟨(R u43 Z3018 43),(R Z7569 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4360⟩⟩,⟨⟨⟨Z141,Z4743,Z141,Z141⟩,⟨Z1227,Z5323,Z1227,Z1227⟩,⟨Z2155,Z6826,Z2155,Z2155⟩,⟨Z3517,(R (R Z7795 u94 94) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z365,Z4839,Z365,Z365⟩,⟨Z1431,Z5444,Z1431,Z1431⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z7073 u94 94),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3826⟩,⟨⟨(R Z930 u90 90),Z4958,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u16 Z1631 16),(R Z5597 u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2816,(R Z7454 u94 94),Z2816,Z2816⟩,(R (R Z4204 u79 79) u90 90)⟩,⟨⟨Z1044,(R Z5221 u79 79),Z1044,Z1044⟩,⟨Z1886,Z5767,Z1886,Z1886⟩,⟨Z3077,(R Z7602 u94 94),Z3077,Z3077⟩,(R Z4422 u90 90)⟩⟩,⟨⟨⟨Z179,(R Z4780 u79 79),Z179,Z179⟩,⟨Z1253,(R Z5352 u93 93),Z1253,Z1253⟩,⟨(R u107 Z2239 107),Z6860,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3578⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4867,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1463 u90 90),Z5467,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2626,(R Z7127 u128 128),Z2626,Z2626⟩,Z3881⟩,⟨⟨Z989,Z4992,Z989,Z989⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5639 u90 90),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2849,(R Z7492 u94 94),Z2849,Z2849⟩,(R Z4244 u79 79)⟩,⟨⟨Z1112,(R (R Z5243 u79 79) u90 90),Z1112,Z1112⟩,⟨(R Z2017 u47 47),Z5811,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z3255,Z7647,Z3255,Z3255⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1164,(R Z5271 u79 79),Z1164,Z1164⟩,⟨(R u48 Z2057 48),Z6742,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z3357,(R Z7711 u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z271 u14 14),Z4803,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1392,Z5389,Z1392,Z1392⟩,⟨(R u45 Z2299 45),(R Z6949 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3684⟩,⟨⟨(R u74 Z605 74),Z4902,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1576,Z5503,Z1576,Z1576⟩,⟨(R Z2676 u114 114),Z7406,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z4012⟩,⟨⟨Z1009,Z5043,Z1009,Z1009⟩,⟨Z1784,Z5702,Z1784,Z1784⟩,⟨Z2885,(R Z7533 u94 94),Z2885,Z2885⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4680,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1209,(R Z5300 u79 79),Z1209,Z1209⟩,⟨Z2081,Z6801,Z2081,Z2081⟩,⟨Z3488,(R Z7771 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z353,(R Z4823 u87 87),Z353,Z353⟩,⟨Z1417,(R Z5427 u87 87),Z1417,Z1417⟩,⟨(R u49 Z2499 49),(R (R Z6983 u70 70) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4938 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1592,(R Z5545 u87 87),Z1592,Z1592⟩,⟨(R u118 Z2776 118),(R Z7433 u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4082⟩,⟨⟨Z1030,(R Z5207 u79 79),Z1030,Z1030⟩,⟨Z1869,(R Z5749 u93 93),Z1869,Z1869⟩,⟨(R u107 Z3035 107),Z7578,(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4372 u87 87) u90 90)⟩⟩,⟨⟨⟨Z161,Z4750,Z161,Z161⟩,⟨Z1241,(R Z5328 u87 87),Z1241,Z1241⟩,⟨(R u74 Z2196 74),(R Z6839 u94 94),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨Z3525,(R Z7816 u128 128),Z3525,Z3525⟩⟩,⟨⟨Z369,Z4848,Z369,Z369⟩,⟨Z1445,Z5448,Z1445,Z1445⟩,⟨(R u49 Z2576 49),Z7082,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3831⟩,⟨⟨(R (R Z934 u90 90) u114 114),Z4963,(R (R Z934 u90 90) u114 114),(R (R Z934 u90 90) u114 114)⟩,⟨Z1636,(R Z5608 u90 90),Z1636,Z1636⟩,⟨Z2830,(R (R Z7460 u94 94) u128 128),Z2830,Z2830⟩,(R (R Z4212 u79 79) u93 93)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R (R Z5225 u79 79) u87 87),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨(R u45 Z1892 45),Z5773,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u122 Z3092 122),(R Z7611 u128 128),(R u122 Z3092 122),(R u122 Z3092 122)⟩,(R Z4432 u90 90)⟩⟩,⟨⟨⟨Z185,(R Z4785 u87 87),Z185,Z185⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),Z5360,(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6877 u128 128),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z3598⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z4872,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1471,Z5473,Z1471,Z1471⟩,⟨Z2647,(R Z7137 u94 94),Z2647,Z2647⟩,Z3885⟩,⟨⟨Z993,(R Z5002 u93 93),Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5653 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2859,Z7502,Z2859,Z2859⟩,Z4256⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z5248 u79 79),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2028,Z5825,Z2028,Z2028⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7655 u94 94),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,(R Z4514 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4580,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1168,(R Z5277 u79 79),Z1168,Z1168⟩,⟨Z2061,Z6783,Z2061,Z2061⟩,⟨Z3375,(R Z7733 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z308,Z4807,Z308,Z308⟩,⟨Z1397,Z5407,Z1397,Z1397⟩,⟨(R u45 Z2309 45),(R Z6961 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3712⟩,⟨⟨(R u16 Z732 16),(R (R Z4924 u79 79) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1580,(R (R Z5511 u87 87) u90 90),Z1580,Z1580⟩,⟨Z2681,Z7413,Z2681,Z2681⟩,Z4034⟩,⟨⟨Z1018,Z5055,Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R Z5709 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u126 (R u122 Z2973 122) 126),Z7540,(R u126 (R u122 Z2973 122) 126),(R u126 (R u122 Z2973 122) 126)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4734 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1216,(R Z5311 u79 79),Z1216,Z1216⟩,⟨Z2091,Z6810,Z2091,Z2091⟩,⟨Z3495,(R Z7777 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z357,(R Z4828 u90 90),Z357,Z357⟩,⟨Z1422,(R (R Z5432 u90 90) u93 93),Z1422,Z1422⟩,⟨(R u113 Z2513 113),(R (R Z7003 u70 70) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4948,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5555 u87 87),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨Z2795,(R Z7443 u128 128),Z2795,Z2795⟩,Z4106⟩,⟨⟨Z1034,(R (R Z5211 u79 79) u93 93),Z1034,Z1034⟩,⟨Z1876,Z5755,Z1876,Z1876⟩,⟨(R u107 Z3044 107),Z7585,(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4384 u87 87)⟩⟩,⟨⟨⟨Z167,(R (R Z4771 u79 79) u90 90),Z167,Z167⟩,⟨Z1245,(R Z5336 u87 87),Z1245,Z1245⟩,⟨(R u43 Z2213 43),(R Z6848 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3545⟩,⟨⟨(R u16 Z373 16),(R Z4856 u93 93),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1449,(R Z5454 u93 93),Z1449,Z1449⟩,⟨(R u113 Z2603 113),Z7095,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3860⟩,⟨⟨Z960,(R Z4970 u87 87),Z960,Z960⟩,⟨Z1640,(R Z5613 u90 90),Z1640,Z1640⟩,⟨(R Z2837 u87 87),Z7469,(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4222 u79 79)⟩,⟨⟨Z1097,(R (R Z5234 u79 79) u87 87),Z1097,Z1097⟩,⟨Z1965,Z5783,Z1965,Z1965⟩,⟨(R u45 Z3121 45),(R Z7626 u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R Z4458 u90 90)⟩⟩,⟨⟨⟨Z189,Z4789,Z189,Z189⟩,⟨Z1309,(R Z5369 u93 93),Z1309,Z1309⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z6932 u70 70),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,Z3614⟩,⟨⟨(R u43 Z522 43),Z4877,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1490 u13 13),Z5478,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2651,(R Z7142 u94 94),Z2651,Z2651⟩,(R Z3984 u79 79)⟩,⟨⟨Z997,Z5012,Z997,Z997⟩,⟨Z1742,(R Z5662 u93 93),Z1742,Z1742⟩,⟨(R Z2864 u54 54),Z7509,(R Z2864 u54 54),(R Z2864 u54 54)⟩,(R Z4270 u93 93)⟩,⟨⟨Z1152,(R Z5254 u79 79),Z1152,Z1152⟩,⟨(R (R Z2044 u101 101) u111 111),Z5859,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R u48 Z3272 48),Z7673,(R u48 Z3272 48),(R u48 Z3272 48)⟩,(R Z4532 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R Z5282 u79 79),Z1201,Z1201⟩,⟨Z2065,Z6788,Z2065,Z2065⟩,⟨Z3384,(R (R Z7740 u94 94) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z323,(R (R Z4813 u87 87) u90 90),Z323,Z323⟩,⟨Z1409,(R (R Z5418 u87 87) u90 90),Z1409,Z1409⟩,⟨(R u45 Z2334 45),(R Z6965 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3719⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4928 u79 79),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1584,(R (R Z5517 u87 87) u90 90),Z1584,Z1584⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7418,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,(R Z4054 u79 79)⟩,⟨⟨Z1022,(R Z5196 u79 79),Z1022,Z1022⟩,⟨Z1837,(R Z5714 u93 93),Z1837,Z1837⟩,⟨Z2999,(R Z7560 u128 128),Z2999,Z2999⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4738 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1222,(R Z5316 u93 93),Z1222,Z1222⟩,⟨(R Z2099 u112 112),(R Z6820 u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z3501,(R Z7784 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z361 16),(R Z4834 u90 90),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1426,(R Z5439 u90 90),Z1426,Z1426⟩,⟨(R u113 Z2517 113),(R (R Z7026 u70 70) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3799⟩,⟨⟨Z904,Z4954,Z904,Z904⟩,⟨Z1625,(R Z5585 u87 87),Z1625,Z1625⟩,⟨Z2809,Z7448,Z2809,Z2809⟩,(R Z4194 u79 79)⟩,⟨⟨Z1038,(R Z5215 u79 79),Z1038,Z1038⟩,⟨Z1881,Z5761,Z1881,Z1881⟩,⟨(R Z3073 u58 58),(R Z7597 u94 94),(R Z3073 u58 58),(R Z3073 u58 58)⟩,(R Z4406 u87 87)⟩⟩,⟨⟨⟨Z175,(R Z4775 u79 79),Z175,Z175⟩,⟨(R Z1249 u87 87),(R Z5343 u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2228 107),(R Z6853 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3553⟩,⟨⟨Z398,Z4861,Z398,Z398⟩,⟨Z1459,(R Z5461 u93 93),Z1459,Z1459⟩,⟨(R u113 Z2613 113),Z7101,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3866⟩,⟨⟨(R Z984 u87 87),(R Z4981 u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u16 Z1644 16),(R Z5622 u90 90),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2845,(R Z7487 u128 128),Z2845,Z2845⟩,(R Z4232 u79 79)⟩,⟨⟨Z1103,(R (R Z5238 u79 79) u90 90),Z1103,Z1103⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),Z5790,(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨(R Z3234 u47 47),(R Z7642 u128 128),(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4474⟩⟩,⟨⟨⟨Z193,Z4793,Z193,Z193⟩,⟨Z1362,Z5375,Z1362,Z1362⟩,⟨(R u43 Z2252 43),(R Z6936 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3635⟩,⟨⟨(R u107 Z558 107),Z4883,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1530,Z5485,Z1530,Z1530⟩,⟨Z2662,(R Z7162 u128 128),Z2662,Z2662⟩,(R Z3994 u87 87)⟩,⟨⟨Z1001,Z5017,Z1001,Z1001⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R u118 Z2869 118),Z7517,(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z4300⟩,⟨⟨Z1156,(R (R Z5259 u79 79) u93 93),Z1156,Z1156⟩,⟨Z2049,(R Z6718 u70 70),Z2049,Z2049⟩,⟨(R u48 Z3283 48),Z7694,(R u48 Z3283 48),(R u48 Z3283 48)⟩,(R Z4544 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4560,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,(R Z5268 u79 79),Z1161,Z1161⟩,⟨(R u48 Z2054 48),Z6735,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z3337,(R (R Z7704 u94 94) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z268 u14 14),(R Z4800 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1385,Z5384,Z1385,Z1385⟩,⟨(R u107 Z2277 107),(R Z6943 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3675⟩,⟨⟨(R u74 Z593 74),Z4893,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1573,Z5495,Z1573,Z1573⟩,⟨Z2673,(R Z7402 u94 94),Z2673,Z2673⟩,(R Z4006 u93 93)⟩,⟨⟨Z1006,Z5032,Z1006,Z1006⟩,⟨(R Z1780 u114 114),Z5681,(R Z1780 u114 114),(R Z1780 u114 114)⟩,⟨(R u118 Z2878 118),(R Z7530 u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩,(R Z4318 u90 90)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4628,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1206,(R Z5291 u79 79),Z1206,Z1206⟩,⟨Z2076,(R Z6797 u94 94),Z2076,Z2076⟩,⟨Z3463,(R Z7762 u128 128),Z3463,Z3463⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),(R Z4818 u87 87),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨Z1414,(R Z5423 u87 87),Z1414,Z1414⟩,⟨(R u49 Z2490 49),(R Z6974 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3758⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z4934 u79 79),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1589,(R Z5542 u87 87),Z1589,Z1589⟩,⟨(R u126 (R u118 Z2769 118) 126),Z7426,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩,(R Z4072 u90 90)⟩,⟨⟨Z1027,(R Z5202 u79 79),Z1027,Z1027⟩,⟨Z1856,(R Z5728 u93 93),Z1856,Z1856⟩,⟨(R u107 Z3028 107),Z7570,(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z4366⟩⟩,⟨⟨⟨Z158,Z4745,Z158,Z158⟩,⟨Z1238,Z5324,Z1238,Z1238⟩,⟨(R Z2176 u58 58),(R Z6830 u94 94),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3519,Z7797,Z3519,Z3519⟩⟩,⟨⟨Z366,Z4843,Z366,Z366⟩,⟨Z1432,Z5445,Z1432,Z1432⟩,⟨(R u49 Z2525 49),Z7074,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3827⟩,⟨⟨(R (R Z931 u90 90) u114 114),Z4959,(R (R Z931 u90 90) u114 114),(R (R Z931 u90 90) u114 114)⟩,⟨Z1632,(R (R Z5598 u90 90) u93 93),Z1632,Z1632⟩,⟨Z2818,(R Z7455 u94 94),Z2818,Z2818⟩,(R Z4206 u79 79)⟩,⟨⟨Z1063,(R (R (R Z5222 u79 79) u87 87) u90 90),Z1063,Z1063⟩,⟨Z1887,Z5768,Z1887,Z1887⟩,⟨(R Z3078 u58 58),(R (R Z7604 u94 94) u128 128),(R Z3078 u58 58),(R Z3078 u58 58)⟩,(R Z4424 u90 90)⟩⟩,⟨⟨⟨Z180,(R Z4781 u79 79),Z180,Z180⟩,⟨Z1255,Z5353,Z1255,Z1255⟩,⟨(R u107 Z2240 107),Z6869,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3579⟩,⟨⟨(R Z404 u80 80),Z4868,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1465 u90 90),Z5469,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2628,(R Z7128 u94 94),Z2628,Z2628⟩,Z3882⟩,⟨⟨Z990,Z4998,Z990,Z990⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R Z5647 u90 90),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨Z2850,Z7495,Z2850,Z2850⟩,(R Z4250 u79 79)⟩,⟨⟨(R u118 Z1125 118),(R (R Z5244 u79 79) u90 90),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z2018 u47 47),Z5813,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7652 u94 94),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z4574,(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1165,(R Z5273 u79 79),Z1165,Z1165⟩,⟨(R u48 Z2058 48),Z6779,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z3359,Z7718,Z3359,Z3359⟩⟩,⟨⟨(R Z272 u14 14),Z4804,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1393,Z5393,Z1393,Z1393⟩,⟨(R u45 Z2300 45),(R (R Z6950 u70 70) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3686⟩,⟨⟨(R u74 Z606 74),(R Z4921 u79 79),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1577,Z5505,Z1577,Z1577⟩,⟨(R Z2677 u114 114),(R Z7410 u128 128),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z4020⟩,⟨⟨Z1014,Z5044,Z1014,Z1014⟩,⟨(R u43 Z1789 43),Z5704,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2891 u128 128),(R Z7534 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R Z4326 u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1211,(R Z5302 u79 79),Z1211,Z1211⟩,⟨Z2082,(R Z6805 u128 128),Z2082,Z2082⟩,⟨Z3489,(R Z7773 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z354,(R Z4825 u87 87),Z354,Z354⟩,⟨Z1418,(R Z5428 u87 87),Z1418,Z1418⟩,⟨(R u49 Z2505 49),(R (R Z6992 u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4939 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1594,(R Z5547 u87 87),Z1594,Z1594⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z7435 u94 94),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩,Z4084⟩,⟨⟨Z1031,(R (R Z5208 u79 79) u87 87),Z1031,Z1031⟩,⟨Z1870,(R Z5751 u93 93),Z1870,Z1870⟩,⟨(R u107 Z3037 107),(R Z7579 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4374 u87 87)⟩⟩,⟨⟨⟨Z162,(R Z4768 u79 79),Z162,Z162⟩,⟨Z1242,(R Z5330 u87 87),Z1242,Z1242⟩,⟨(R u122 (R u74 Z2197 74) 122),Z6842,(R u122 (R u74 Z2197 74) 122),(R u122 (R u74 Z2197 74) 122)⟩,⟨Z3540,Z7818,Z3540,Z3540⟩⟩,⟨⟨(R u16 Z370 16),(R Z4849 u93 93),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1446,Z5450,Z1446,Z1446⟩,⟨(R u49 Z2579 49),Z7083,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3854⟩,⟨⟨Z936,Z4965,Z936,Z936⟩,⟨(R u16 Z1637 16),(R Z5609 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2834,Z7462,Z2834,Z2834⟩,(R Z4214 u79 79)⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R Z5226 u79 79) u87 87),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨Z1943,Z5775,Z1943,Z1943⟩,⟨(R u122 Z3093 122),Z7613,(R u122 Z3093 122),(R u122 Z3093 122)⟩,(R Z4448 u90 90)⟩⟩,⟨⟨⟨Z186,(R Z4786 u90 90),Z186,Z186⟩,⟨(R (R Z1304 u73 73) u90 90),Z5362,(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u43 Z2244 43),(R Z6888 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3602⟩,⟨⟨(R u78 (R u74 Z503 74) 78),Z4873,(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1477,Z5474,Z1477,Z1477⟩,⟨Z2648,(R Z7138 u94 94),Z2648,Z2648⟩,Z3886⟩,⟨⟨Z994,(R Z5008 u93 93),Z994,Z994⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5657 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2860,(R Z7503 u94 94),Z2860,Z2860⟩,(R Z4258 u87 87)⟩,⟨⟨Z1149,(R Z5249 u79 79),Z1149,Z1149⟩,⟨Z2032,Z5827,Z2032,Z2032⟩,⟨Z3269,(R Z7657 u94 94),Z3269,Z3269⟩,(R Z4516 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4586,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1170,(R Z5278 u79 79),Z1170,Z1170⟩,⟨Z2062,(R Z6784 u94 94),Z2062,Z2062⟩,⟨Z3378,(R Z7735 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z310,Z4809,Z310,Z310⟩,⟨Z1403,Z5412,Z1403,Z1403⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6962 u70 70) u94 94),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3713⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z4925 u79 79),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1581,(R (R Z5512 u87 87) u90 90),Z1581,Z1581⟩,⟨(R u49 Z2694 49),(R Z7414 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4036⟩,⟨⟨Z1019,(R Z5193 u79 79),Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R Z5710 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u126 (R u122 Z2978 122) 126),Z7541,(R u126 (R u122 Z2978 122) 126),(R u126 (R u122 Z2978 122) 126)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1218,(R Z5313 u87 87),Z1218,Z1218⟩,⟨Z2094,Z6812,Z2094,Z2094⟩,⟨Z3496,(R Z7779 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u16 Z358 16),(R Z4830 u90 90),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1423,(R Z5433 u90 90),Z1423,Z1423⟩,⟨(R u113 Z2514 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3769⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4949,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R Z5562 u87 87),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨Z2796,(R Z7444 u94 94),Z2796,Z2796⟩,Z4108⟩,⟨⟨Z1035,(R Z5212 u79 79),Z1035,Z1035⟩,⟨Z1877,Z5757,Z1877,Z1877⟩,⟨(R u107 Z3045 107),(R Z7587 u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4388 u87 87)⟩⟩,⟨⟨⟨Z172,(R Z4772 u79 79),Z172,Z172⟩,⟨Z1246,(R Z5337 u87 87),Z1246,Z1246⟩,⟨(R u43 Z2222 43),(R Z6849 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3546⟩,⟨⟨Z385,(R Z4858 u93 93),Z385,Z385⟩,⟨Z1456,(R Z5455 u93 93),Z1456,Z1456⟩,⟨(R u113 Z2604 113),Z7097,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩,⟨⟨Z970,(R Z4975 u87 87),Z970,Z970⟩,⟨(R u16 Z1641 16),(R Z5614 u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2838 u87 87),Z7474,(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4224 u79 79)⟩,⟨⟨Z1098,(R (R Z5235 u79 79) u90 90),Z1098,Z1098⟩,⟨(R Z1967 u54 54),Z5785,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z3211,Z7633,Z3211,Z3211⟩,(R Z4460 u90 90)⟩⟩,⟨⟨⟨Z190,Z4790,Z190,Z190⟩,⟨Z1312,(R Z5370 u93 93),Z1312,Z1312⟩,⟨(R u48 (R u43 Z2248 43) 48),(R Z6933 u70 70),(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,Z3619⟩,⟨⟨(R u43 Z531 43),Z4879,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1520,Z5480,Z1520,Z1520⟩,⟨Z2653,(R (R Z7144 u94 94) u128 128),Z2653,Z2653⟩,Z3986⟩,⟨⟨Z998,Z5013,Z998,Z998⟩,⟨Z1745,Z5663,Z1745,Z1745⟩,⟨Z2865,Z7512,Z2865,Z2865⟩,Z4274⟩,⟨⟨Z1153,(R Z5255 u79 79),Z1153,Z1153⟩,⟨(R (R Z2046 u101 101) u111 111),Z5870,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u48 Z3274 48),(R Z7677 u128 128),(R u48 Z3274 48),(R u48 Z3274 48)⟩,(R Z4538 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4600,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1202,(R Z5284 u79 79),Z1202,Z1202⟩,⟨(R u48 Z2066 48),(R Z6792 u128 128),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z3434,Z7742,Z3434,Z3434⟩⟩,⟨⟨Z324,(R Z4814 u87 87),Z324,Z324⟩,⟨Z1410,(R Z5419 u87 87),Z1410,Z1410⟩,⟨(R u48 (R u16 Z2451 16) 48),(R Z6966 u70 70),(R u48 (R u16 Z2451 16) 48),(R u48 (R u16 Z2451 16) 48)⟩,Z3721⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4929 u79 79),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1585,(R (R Z5521 u87 87) u93 93),Z1585,Z1585⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7420,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,(R Z4056 u79 79)⟩,⟨⟨Z1023,(R (R Z5197 u79 79) u93 93),Z1023,Z1023⟩,⟨Z1847,(R Z5716 u93 93),Z1847,Z1847⟩,⟨(R u43 Z3005 43),(R Z7565 u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1223,Z5317,Z1223,Z1223⟩,⟨(R Z2100 u112 112),Z6821,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z3505,(R (R Z7786 u94 94) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z362 16),(R Z4835 u90 90),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1427,(R Z5440 u90 90),Z1427,Z1427⟩,⟨(R u113 Z2518 113),(R (R Z7030 u70 70) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3800⟩,⟨⟨Z906,(R Z4955 u93 93),Z906,Z906⟩,⟨Z1626,(R (R Z5587 u90 90) u93 93),Z1626,Z1626⟩,⟨Z2810,Z7450,Z2810,Z2810⟩,(R Z4196 u79 79)⟩,⟨⟨Z1039,(R Z5216 u79 79),Z1039,Z1039⟩,⟨Z1882,Z5762,Z1882,Z1882⟩,⟨(R Z3074 u58 58),(R Z7598 u94 94),(R Z3074 u58 58),(R Z3074 u58 58)⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨Z176,(R Z4776 u79 79),Z176,Z176⟩,⟨(R Z1250 u87 87),(R Z5348 u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2229 107),(R (R Z6855 u94 94) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3572⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4862,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1460 u90 90),Z5464,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2614 113),Z7102,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3868⟩,⟨⟨(R Z985 u87 87),(R Z4983 u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u16 Z1645 16),(R Z5626 u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2846,Z7489,Z2846,Z2846⟩,(R Z4238 u79 79)⟩,⟨⟨Z1106,(R (R Z5239 u79 79) u90 90),Z1106,Z1106⟩,⟨Z1996,Z5792,Z1996,Z1996⟩,⟨(R Z3235 u47 47),(R Z7643 u94 94),(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4795,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1371,Z5376,Z1371,Z1371⟩,⟨(R u107 Z2270 107),(R (R Z6937 u70 70) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3641⟩,⟨⟨(R (R Z559 u73 73) u79 79),Z4885,(R (R Z559 u73 73) u79 79),(R (R Z559 u73 73) u79 79)⟩,⟨(R Z1540 u14 14),Z5488,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2663,Z7398,Z2663,Z2663⟩,(R Z3998 u90 90)⟩,⟨⟨Z1002,Z5018,Z1002,Z1002⟩,⟨Z1768,Z5668,Z1768,Z1768⟩,⟨(R u118 Z2870 118),(R Z7521 u128 128),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4302⟩,⟨⟨Z1157,(R (R Z5262 u79 79) u93 93),Z1157,Z1157⟩,⟨Z2050,(R Z6719 u70 70),Z2050,Z2050⟩,⟨(R u48 Z3284 48),(R Z7696 u128 128),(R u48 Z3284 48),(R u48 Z3284 48)⟩,(R Z4550 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27659 ok27659)
