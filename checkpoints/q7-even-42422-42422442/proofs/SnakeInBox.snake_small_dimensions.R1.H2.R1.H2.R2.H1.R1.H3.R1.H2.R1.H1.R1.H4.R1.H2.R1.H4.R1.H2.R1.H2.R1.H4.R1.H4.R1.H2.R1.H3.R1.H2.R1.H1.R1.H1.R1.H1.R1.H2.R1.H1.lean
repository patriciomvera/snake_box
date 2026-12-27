import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641238745) (lf 57349) (lf 57349)) (node (lf 972865490711134356) (lf 837769597188259894) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1098977826827436180) (lf 837761897989619752) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777815) (lf 7674611221371986198536) (lf 1777815) (lf 1777815))) (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 810727106085814288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823350956087) (lf 9371900851529957670964) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369885) (lf 936836693356052500) (lf 8389369885) (lf 8389369885))) (node (node (lf 43432789811215) (lf 3350935) (lf 43432789811215) (lf 43432789811215)) (node (lf 90068884532267569981440010) (lf 837753101896597528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614601) (lf 954876376337989696) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1062952877159186468) (lf 16443547845) (lf 16443547845))) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (node (lf 792729753094504590) (lf 113258019799068) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125297862) (lf 950373879711924232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503516619794991923246) (lf 1071984267280367720) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1597579) (lf 16846315707) (lf 1597579) (lf 1597579)) (node (lf 15944730714125) (lf 116561319460928) (lf 15944730714125) (lf 15944730714125)) (node (lf 135252212596886) (lf 9150539916047970631720) (lf 135252212596886) (lf 135252212596886)) (node (lf 8120901705) (lf 7674728314962298044424) (lf 8120901705) (lf 8120901705))) (node (node (lf 92919001391241) (lf 3391773) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322024707362447522) (lf 116557896908816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047669808) (lf 12214337590) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709890896033) (lf 103364025630740) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 113810124955783) (lf 3539273) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685025445) (lf 954846692208443416) (lf 12685025445) (lf 12685025445)) (node (lf 5302231115) (lf 112163608428616) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1098981674312433702) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237060) (lf 3441021) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702673) (lf 810734798640676894) (lf 11879702673) (lf 11879702673)) (node (lf 114912858317001) (lf 103365099544612) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056519836713138))) (node (node (node (lf 10000343173) (lf 140204243271902) (lf 10000343173) (lf 10000343173)) (node (lf 999887088878043278) (lf 116561319788628) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 31339638497305) (lf 7527109347266800336942) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 103363488759820) (lf 761931) (lf 761931))) (node (node (lf 5033517067) (lf 3326245) (lf 5033517067) (lf 5033517067)) (node (lf 26940786647049) (lf 711652308303462424) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571875973) (lf 900822184887844922) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 103365905481776) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 3539285) (lf 44531361882121) (lf 44531361882121)) (node (lf 1433647) (lf 819747494782369820) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 13691224140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 936852088397889584) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1677910023) (lf 13087473688) (lf 1677910023) (lf 1677910023)) (node (lf 102816619585683) (lf 927828389891932190) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 1062965521945559082) (lf 696403) (lf 696403)) (lf 134705544077493))) (node (node (node (lf 13355786375) (lf 3227907) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 103916399648923) (lf 9150593962542034059310) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 792711603501269006) (lf 1728715) (lf 1728715))) (node (node (lf 9887580933094851559428) (lf 3227955) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128104984289445) (lf 9150368770466037219352) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 9150593969139103825978) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 8560036937906308562980) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559503) (lf 3473761) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049810447) (lf 954865381221548060) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898083468) (lf 15033401440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 134153036005432) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301653) (lf 837759151492251678) (lf 31337759301653) (lf 31337759301653)) (node (lf 64325255864341) (lf 10604216350) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 7674476113383164837896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1121531563521933528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269787) (lf 1008913531129298998) (lf 1269787) (lf 1269787)) (node (lf 31339772796967) (lf 11274813480) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 8560081958509419560968) (lf 2023623) (lf 2023623))) (node (node (lf 79791760605869320014209028) (lf 3408145) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811120685952419553314) (lf 819734305340571664) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148527) (lf 12080611380) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160135106764) (lf 846766899831537684) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 81604190059559036492267526) (lf 3506497) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550758539) (lf 1008889885857677336) (lf 12550758539) (lf 12550758539)) (node (lf 128107668906181) (lf 113258019799104) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 792724797640802342) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 1071952929991475342) (lf 15033171996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 950352989393338382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203773452495))) (node (node (node (lf 1089541) (lf 68727732084845) (lf 1089541) (lf 1089541)) (node (lf 1279072873654468620) (lf 1335360) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35737953558581) (lf 11275305000) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368585) (lf 8781587002582412951560) (lf 14564368585) (lf 14564368585))) (node (node (lf 6198790635083801870468) (lf 3522845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 9664692240) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 792723705108496420) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7600842263877932630150) (lf 3457357) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 15906349233) (lf 136349643374616) (lf 15906349233) (lf 15906349233)) (node (lf 13758980235) (lf 1008916276016054344) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757368004648) (lf 882808892466692138) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 99516071190661) (lf 3473791) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 819741997895434270) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 1004399485067329574) (lf 114912858284177) (lf 114912858284177)) (lf 68727597867061))) (node (node (node (lf 11074117765) (lf 8523849793) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954585) (lf 16644333688) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524816023577) (lf 837765196524503086) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007699) (lf 1062952875548573708) (lf 1007699) (lf 1007699))) (node (node (lf 13624254603) (lf 3326247) (lf 13624254603) (lf 13624254603)) (node (lf 57727112224777) (lf 711652312329994264) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 12482773050) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 12617777208) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750796) (lf 3490135) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 61026184060971) (lf 918829986595848220) (lf 61026184060971) (lf 61026184060971)) (node (lf 112713566560397) (lf 116562057658446) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 1098981674983522352) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691241495) (lf 98966985670684) (lf 3691241495) (lf 3691241495)) (node (lf 8929043885775664726162) (lf 86869740617758) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 116011094638640) (lf 1728659) (lf 1728659)) (lf 9150688575524852891828))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 10773132748219717271556) (lf 837748699420655632) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1126003273486450842) (lf 139649654702126) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1663131) (lf 103363622928398) (lf 1663131) (lf 1663131))) (node (node (lf 9731940491) (lf 3522869) (lf 9731940491) (lf 9731940491)) (node (lf 1044931881915957412) (lf 7379508360984463310872) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874309) (lf 139650460008506) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 8560081973902582349860) (lf 7315693637) (lf 7315693637))) (node (node (lf 97317584773261) (lf 3309923) (lf 97317584773261) (lf 97317584773261)) (node (lf 91276186993368266130636814) (lf 113254932676636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197556239) (lf 16644014200) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792429645) (lf 129754989428798) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10330428896601853558792) (lf 10603749406) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103915996995749) (lf 95668786282536) (lf 103915996995749) (lf 103915996995749)) (node (lf 974937) (lf 738678308946083848) (lf 974937) (lf 974937)) (lf 16577781943)))) (node (node (node (node (lf 1335429) (lf 8523849851) (lf 1335429) (lf 1335429)) (node (lf 3959660571) (lf 13087719478) (lf 3959660571) (lf 3959660571)) (node (lf 34638307680295) (lf 9150485872852442087464) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1044909887320424456) (lf 1777753) (lf 1777753))) (node (node (lf 110511187370119) (lf 3178773) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 900799095143661584) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705567) (lf 7527109351664846848054) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 792714902036152340) (lf 778271) (lf 778271))) (node (node (lf 96216999387271) (lf 3227973) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879669925) (lf 1143997876692058136) (lf 11879669925) (lf 11879669925)) (node (lf 128107668906121) (lf 116556554731584) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 103365233541158) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496389) (lf 3424633) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737416622097) (lf 1015836) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523155985) (lf 10738098232) (lf 44535523155985) (lf 44535523155985)) (lf 1144045712696983726))) (node (node (node (lf 4630585349) (lf 8523800687) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 13423108168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558553) (lf 8264952088618760306734) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711950553) (lf 846758103201513484) (lf 16711950553) (lf 16711950553))) (node (node (lf 7379454317793767399558) (lf 3473695) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112241189) (lf 837753097467166744) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042054213) (lf 116560447045686) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 792724804620124198) (lf 876645) (lf 876645))) (node (node (lf 1187857) (lf 3440975) (lf 1187857) (lf 1187857)) (node (lf 15906152589) (lf 1143997876692549656) (lf 15906152589) (lf 15906152589)) (node (lf 59928551710789) (lf 1117002667073142856) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 1071960076816597034) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 810731505810817156) (lf 89620398440472) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 92487031319406406334308386) (lf 837756396404949022) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085556881) (lf 950356289807319082) (lf 123709085556881) (lf 123709085556881)) (lf 112434528969722038816768052))) (node (node (node (lf 13221798021) (lf 8389599329) (lf 13221798021) (lf 13221798021)) (node (lf 123156108132504) (lf 1015875) (lf 123156108132504) (lf 123156108132504)) (node (lf 94300641436780481642561560) (lf 927837185984954414) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1007643) (lf 103364831592462) (lf 1007643) (lf 1007643))) (node (node (lf 13624500363) (lf 3309867) (lf 13624500363) (lf 13624500363)) (node (lf 57728185999369) (lf 7822176175558769311768) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 109963645616186) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 114361827065936) (lf 1990891) (lf 1990891))) (node (node (lf 88520417992845) (lf 3440987) (lf 88520417992845) (lf 88520417992845)) (node (lf 34637904994319) (lf 12080021532) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 139651802185806) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 103366038896690) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282175639) (lf 13086752796) (lf 12282175639) (lf 12282175639)) (node (lf 31339638579237) (lf 112160789856286) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 12617146424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147447))) (node (node (node (lf 40133315338247) (lf 3424519) (lf 40133315338247) (lf 40133315338247)) (node (lf 10773348927598900822020) (lf 79173158928400) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685107381) (lf 100067638165556) (lf 12685107381) (lf 12685107381)) (node (lf 6510321749) (lf 1044938477173276686) (lf 6510321749) (lf 6510321749))) (node (node (lf 112709673787525) (lf 3506487) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044931881915941000) (lf 7822239225953552613400) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874249) (lf 1008916274136809536) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 103365099323428) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559497) (lf 3342697) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221931) (lf 136347495432220) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 1004392885984198664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399468108) (lf 1044942878306795588) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 10330573028832560988168) (lf 92369916493864) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 134702322573477) (lf 819747495453573160) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 846766899026231304) (lf 679959) (lf 679959)) (lf 8121131113)))) (node (node (node (node (lf 1335431) (lf 8255332411) (lf 1335431) (lf 1335431)) (node (lf 12550660251) (lf 13087752250) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407757334) (lf 918826691282436136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 1044938476770623496) (lf 5973385241) (lf 5973385241))) (node (node (lf 110510650499205) (lf 3424537) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875314855) (lf 79173159223312) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356228145) (lf 9150422830154240180278) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 9002812830075578630164) (lf 1826975) (lf 1826975))) (node (node (lf 113811198713999) (lf 3375433) (lf 113811198713999) (lf 113811198713999)) (node (lf 12684976293) (lf 113259898847256) (lf 12684976293) (lf 12684976293)) (node (lf 8560262138234951729288) (lf 16643981376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 936852087726800934) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190509573) (lf 3219847) (lf 46731190509573) (lf 46731190509573)) (node (lf 1369121227842846736) (lf 756691607138664478) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53331750395977) (lf 1004393987374891044) (lf 53331750395977) (lf 53331750395977)) (lf 7852679219))) (node (node (node (lf 2483200005) (lf 140204578889967) (lf 2483200005) (lf 2483200005)) (node (lf 88521357615247) (lf 13825761358) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279136281) (lf 100067235512366) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 846767998806310924) (lf 16711884953) (lf 16711884953))) (node (node (lf 1812045835) (lf 3195173) (lf 1812045835) (lf 1812045835)) (node (lf 31338833174537) (lf 1116976278524887064) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 12214829110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 93469226237994) (lf 942183) (lf 942183))) (node (node (lf 26939175854089) (lf 3391829) (lf 26939175854089) (lf 26939175854089)) (node (lf 1062946280492531852) (lf 10603446300) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 59928820162573) (lf 9371900864724097204300) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 96761184452656) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954862087250813060) (lf 878304192119652376) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 100617462112403) (lf 9150422816960100646942) (lf 100617462112403) (lf 100617462112403)) (node (lf 1008921229322190992) (lf 116009885745194) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 134706483601589))) (node (node (node (lf 79187223900077411688054791) (lf 3162371) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 319523) (lf 17046683715) (lf 319523) (lf 319523)) (node (lf 11585104751532957909034) (lf 95665833639982) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810635) (lf 6494001589552452780046) (lf 1810635) (lf 1810635))) (node (node (lf 42333143932939) (lf 3211569) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318121824393) (lf 6715398552731947221016) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512007) (lf 8265096210403906191418) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 134153036365940) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015049) (lf 3318163) (lf 97316511015049) (lf 97316511015049)) (node (lf 25841409253391) (lf 12214255644) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 136353669906516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 114361826410552) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282224791) (lf 136350381572124) (lf 12282224791) (lf 12282224791)) (node (lf 64324987412517) (lf 954849990743326750) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 129756533588076) (lf 134704470204565) (lf 134704470204565)) (lf 16712130803))) (node (node (node (lf 22541666230281) (lf 3227913) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229469349) (lf 92368640737296) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244511) (lf 1116991671687970868) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 1071934784022233102) (lf 8389369941) (lf 8389369941))) (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 10994520702000933650442) (lf 7822257240352062128152) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99135754527527676485861384) (lf 13690830912) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 103365099372580) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96218744414351) (lf 109959484866588) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 103363220496392) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1062963873886077008) (lf 1957999) (lf 1957999))) (node (node (lf 88520954912905) (lf 98966985769012) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460757) (lf 819747499480105000) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 846767998537875464) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121032761))))) (node (node (node (node (node (lf 90119) (lf 1121531563521933528) (lf 90119) (lf 90119)) (node (lf 972861642219094152) (lf 878304194132918326) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098981675319459988) (lf 900812289283194920) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728711) (lf 792708304966385672) (lf 1728711) (lf 1728711))) (node (node (lf 79791760605864921497911300) (lf 3293453) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 819734301314039824) (lf 1368103) (lf 1368103)) (node (lf 35738356146207) (lf 123157382692916) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101305045) (lf 1044923084413141012) (lf 15101305045) (lf 15101305045))) (node (node (lf 43433863553039) (lf 3375425) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550791339) (lf 900803493190172696) (lf 12550791339) (lf 12550791339)) (node (lf 128106595147913) (lf 1008919572671742016) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1071960076413943844) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082866342) (lf 14227767324) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8191291231262545068174) (lf 1004417075240370184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 1071986466303623276) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1335443) (lf 16846250171) (lf 1335443) (lf 1335443)) (node (lf 1279038238836817932) (lf 123156241842240) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1107986125593821334) (lf 123156577386536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973286937) (lf 8781532959386884407304) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187435657) (lf 3440925) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486285992611741450374) (lf 123154966773776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 1116992771199598646) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 882808890990297108) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 113811198828687) (lf 3375437) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879620749) (lf 123155503644696) (lf 11879620749) (lf 11879620749)) (node (lf 5302214667) (lf 113263120072776) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266164902) (lf 846773498377797674) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524493969) (lf 7822230222052832739358) (lf 97318524493969) (lf 97318524493969)) (node (lf 123709085573325) (lf 116011094540324) (lf 123709085573325) (lf 123709085573325)) (lf 2007157))) (node (node (node (lf 11074084997) (lf 1148555360443678942) (lf 11074084997) (lf 11074084997)) (node (lf 999887088878010510) (lf 15033720928) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 66524279119897) (lf 7822257252446690033710) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007709) (lf 882808890453426188) (lf 1007709) (lf 1007709))) (node (node (lf 9597722763) (lf 3162407) (lf 9597722763) (lf 9597722763)) (node (lf 57727649128485) (lf 7822131139562495524888) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 918836583665762362) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1044931881311469616) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398541) (lf 3359063) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189349415) (lf 11274616860) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 139651667968076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129196200) (lf 1044938479454978096) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3691192343) (lf 89620399226904) (lf 3691192343) (lf 3691192343)) (node (lf 133603213631667) (lf 1008893184392560670) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 1071972721200316458) (lf 1745107) (lf 1745107)) (lf 1117027414004498644))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 684626316519211024) (lf 1400995) (lf 1400995)) (node (lf 138001394393267) (lf 1008901982364893230) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 846773496498749454) (lf 2056403) (lf 2056403))) (node (node (lf 9887797105876965343236) (lf 3375413) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 128104447385737) (lf 783709906368053272) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 1008908579434659898) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 846770199440212004) (lf 7047258181) (lf 7047258181))) (node (node (lf 88520417976457) (lf 3514795) (lf 88520417976457) (lf 88520417976457)) (node (lf 34637770711055) (lf 12482723868) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 139653010145376) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 107764756545598) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301641) (lf 878304192522305566) (lf 31337759301641) (lf 31337759301641)) (node (lf 64324987297813) (lf 139648580960286) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 846754804398145544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880247)))) (node (node (node (node (lf 1106053) (lf 136905708339416) (lf 1106053) (lf 1106053)) (node (lf 2080612379) (lf 12214255651) (lf 2080612379) (lf 2080612379)) (node (lf 65424767508531) (lf 1116985074618204200) (lf 65424767508531) (lf 65424767508531)) (node (lf 1630359) (lf 7674647250169005228040) (lf 1630359) (lf 1630359))) (node (node (lf 84122371432583) (lf 3440913) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 837748699823554576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 139650057355316) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 9002749779680795328532) (lf 794719) (lf 794719))) (node (node (lf 87420906365067) (lf 3547567) (lf 87420906365067) (lf 87420906365067)) (node (lf 15772115115) (lf 10201071640) (lf 15772115115) (lf 15772115115)) (node (lf 128106595131529) (lf 1008922871206674496) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 846773498109362214) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1117015860944044060) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 116011094360078) (lf 1712209) (lf 1712209)) (lf 140203773452463))) (node (node (node (lf 872488965) (lf 8389566573) (lf 872488965) (lf 872488965)) (node (lf 1279072873654419468) (lf 548928) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 31339772813337) (lf 139649252048936) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885013) (lf 9002947931467330224136) (lf 16711885013) (lf 16711885013))) (node (node (lf 7379382255801213173892) (lf 3359007) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 139647641436176) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 918834387863830582) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 90170691354660) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7600842271574581174410) (lf 3490125) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 15906250893) (lf 10201563160) (lf 15906250893) (lf 15906250893)) (node (lf 13893197963) (lf 136352864600136) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 936852087995236394) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108257235077) (lf 107212047613968) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439284441139) (lf 100066161770526) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085573265) (lf 122606687027238) (lf 123709085573265) (lf 123709085573265)) (lf 66528305913909))) (node (node (node (lf 13221601413) (lf 8523817057) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954577) (lf 16644595832) (lf 123705863954577) (lf 123705863954577)) (node (lf 66524279021593) (lf 9371783754641110941742) (lf 66524279021593) (lf 66524279021593)) (node (lf 679963) (lf 1071960074803331084) (lf 679963) (lf 679963))) (node (node (lf 10403045515) (lf 3162411) (lf 10403045515) (lf 10403045515)) (node (lf 31339370061833) (lf 6715371531134182948888) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 1116994970222854202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 10737926200) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605750792) (lf 3539287) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34637904994343) (lf 927837185984806940) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 123159127523406) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960523) (lf 8781532981377116962864) (lf 7449960523) (lf 7449960523))) (node (node (lf 10268893331) (lf 100066497314844) (lf 10268893331) (lf 10268893331)) (node (lf 8929061900174174208146) (lf 1144001175226941470) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 122608164405296) (lf 1744981) (lf 1744981)) (lf 1103514964915290292))) (node (node (node (lf 7305658333200028598407) (lf 3326211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773348927599102173218) (lf 79169132396560) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1126003273486385306) (lf 1116988373421981742) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 2056347) (lf 103363622977550) (lf 2056347) (lf 2056347))) (node (node (lf 112709673787531) (lf 3359031) (lf 112709673787531) (lf 112709673787531)) (node (lf 8560081976655523119240) (lf 98966247473176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 1116994970491748410) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 801730897383931940) (lf 7315693605) (lf 7315693605))) (node (node (lf 114909770817677) (lf 3178857) (lf 114909770817677) (lf 114909770817677)) (node (lf 91277957943850287122137102) (lf 116553870213148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 139654620758136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639378441399517284) (lf 130854501072958) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10330573011789929414664) (lf 13087522846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996995733) (lf 7822230227550390878248) (lf 103915996995733) (lf 103915996995733)) (node (lf 729111) (lf 103364831543304) (lf 729111) (lf 729111)) (lf 2039929)))) (node (node (node (node (lf 1597573) (lf 8389615675) (lf 1597573) (lf 1597573)) (node (lf 3959676955) (lf 100066497888310) (lf 3959676955) (lf 3959676955)) (node (lf 93694038668630720082395158) (lf 900812292772921384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 103363220324360) (lf 6510288981) (lf 6510288981))) (node (node (lf 110512261111943) (lf 3277077) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218610196615) (lf 1008885487811166224) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638307647519) (lf 7822257256844736544822) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843423) (lf 846773496901402644) (lf 1843423) (lf 1843423))) (node (node (lf 113809185431687) (lf 3260741) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685025451) (lf 109961363914776) (lf 12685025451) (lf 12685025451)) (node (lf 8560262142083443769540) (lf 15033172032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 1044926379994841126) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416572945) (lf 17046683676) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 12617777235) (lf 53331750412361) (lf 53331750412361)) (lf 1076488969238724782))) (node (node (node (lf 1409392645) (lf 8523800639) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 13691543628) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524816023607) (lf 6863008546213539004462) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272217) (lf 792721504743063564) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454317793767399556) (lf 3490079) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339370061863) (lf 83567178907672) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734143692805) (lf 123157516910646) (lf 46734143692805) (lf 46734143692805)) (node (lf 942181) (lf 91270202982438) (lf 942181) (lf 942181))) (node (node (lf 9346855575561) (lf 3457359) (lf 9346855575561) (lf 9346855575561)) (node (lf 15906349197) (lf 837756396002066460) (lf 15906349197) (lf 15906349197)) (node (lf 42336231399437) (lf 1144024264971616328) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 801737494453698608) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 954846693886673028) (lf 734173610880778264) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 92487031301390908245950482) (lf 7822257243650597011486) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085524113) (lf 950357389318963242) (lf 123709085524113) (lf 123709085524113)) (lf 112434676543674628493180980))) (node (node (node (lf 1006706695) (lf 8389599297) (lf 1006706695) (lf 1006706695)) (node (lf 123156108132496) (lf 1597564) (lf 123156108132496) (lf 123156108132496)) (node (lf 1531963) (lf 1008901980485582894) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 6493992582353198022670) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7453250302387237781643) (lf 3326251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318121824421) (lf 92369177608216) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 7822338323837052616762) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 127555966599272) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015053) (lf 3473755) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123601455) (lf 1116991671687872540) (lf 61027123601455) (lf 61027123601455)) (node (lf 121509793800333) (lf 1117005965608026190) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 1098981675117740082) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 123156241842204) (lf 10671546515) (lf 10671546515)) (node (lf 31339638579221) (lf 113260301500446) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 14161510456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986896951))) (node (node (node (lf 40133852209159) (lf 3457287) (lf 40133852209159) (lf 40133852209159)) (node (lf 12148088997) (lf 711647910256951312) (lf 12148088997) (lf 12148088997)) (node (lf 12685099188) (lf 9150404814656219037748) (lf 12685099188) (lf 12685099188)) (node (lf 6510321741) (lf 1062952875682791438) (lf 6510321741) (lf 6510321741))) (node (node (lf 13758505101) (lf 3178809) (lf 13758505101) (lf 13758505101)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 13422362688) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 90164114685988) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844690577) (lf 3178861) (lf 114910844690577) (lf 114910844690577)) (node (lf 97318524477583) (lf 8322023452) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 950352988990685192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726093) (lf 1062957276816310340) (lf 15906726093) (lf 15906726093))) (node (node (lf 10330573028832560971784) (lf 107213659013160) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 134702322573461) (lf 8264961092519480180776) (lf 134702322573461) (lf 134702322573461)) (node (lf 778263) (lf 7674584199774221926408) (lf 778263) (lf 778263)) (lf 8121131065)))) (node (node (node (node (lf 1597575) (lf 17114816755) (lf 1597575) (lf 1597575)) (node (lf 12550627475) (lf 102265521143866) (lf 12550627475) (lf 12550627475)) (node (lf 100617327796375) (lf 113260972589096) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 1062952875280138248) (lf 6510288969) (lf 6510288969))) (node (node (lf 92919001325701) (lf 3473689) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617059360903) (lf 109960827043856) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592313) (lf 837769594571014198) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 103364025581588) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3408201) (lf 96217938911371) (lf 96217938911371)) (node (lf 11476967565) (lf 8265096191712208519192) (lf 11476967565) (lf 11476967565)) (node (lf 8560262142083443769480) (lf 1015872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1044938478783889446) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3375485) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381430800) (lf 6715398556030482104350) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 44535388905489) (lf 950352990869733412) (lf 44535388905489) (lf 44535388905489)) (lf 16577896691))) (node (node (node (lf 4630683653) (lf 1148555360443678942) (lf 4630683653) (lf 4630683653)) (node (lf 88521357582479) (lf 13826023502) (lf 88521357582479) (lf 88521357582479)) (node (lf 35737953542185) (lf 9150404811357684154414) (lf 35737953542185) (lf 35737953542185)) (node (lf 9150593986187708924056) (lf 846770197829599244) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 2885787659) (lf 3227941) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999399) (lf 83571205439512) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 139650191573046) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 103365502828586) (lf 942147) (lf 942147))) (node (node (lf 44531361898505) (lf 3424597) (lf 44531361898505) (lf 44531361898505)) (node (lf 1062952877965000844) (lf 1116979577059786780) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 51132458639373) (lf 123158993305676) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835670185) (lf 1044931877552980016) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 89620398735384) (lf 1237015) (lf 1237015)) (node (lf 133602945179827) (lf 837756400431480862) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229322158224) (lf 950367284923760682) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 136905641205973))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 352291) (lf 17047249022) (lf 352291) (lf 352291)) (node (lf 11585104751532957909018) (lf 9150512897748741242926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056413) (lf 846767998940528654) (lf 2056413) (lf 2056413))) (node (node (lf 15944059559941) (lf 3244337) (lf 15944059559941) (lf 15944059559941)) (node (lf 128104984289447) (lf 6862972505321892069400) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 116560715481146) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 6494001601647080685604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059465) (lf 3375457) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026049810471) (lf 1116992771199516700) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 14228095060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 127555966140472) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159239) (lf 10939760668) (lf 12282159239) (lf 12282159239)) (node (lf 64324987412501) (lf 123155906297886) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 129757338894444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114800375))) (node (node (node (lf 40133852274697) (lf 3293449) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148056197) (lf 756683910557270032) (lf 12148056197) (lf 12148056197)) (node (lf 69823350956091) (lf 98964368523316) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 792721505279934484) (lf 6241820701) (lf 6241820701))) (node (node (lf 17043571204103) (lf 3391803) (lf 17043571204103) (lf 17043571204103)) (node (lf 10994736881380318601250) (lf 8264979098121896673304) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 128106595147973) (lf 1117004865827602496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 882808892064038948) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 3342701) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 13690830876) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 116011094310920) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438324303) (lf 1071971073140834384) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119307817394313) (lf 12080930868) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702322458773) (lf 8264979106917989695528) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 7674593206973476683784) (lf 1777875) (lf 1777875)) (lf 8120901689))))) (node (node (node (node (node (lf 155655) (lf 136905708437736) (lf 155655) (lf 155655)) (node (lf 972865490711134344) (lf 100066497396790) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1499191) (lf 954855485616947240) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 846773496096096264) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605869319544422404) (lf 3211535) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 100065222246416) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956079) (lf 1008905280899776564) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305037) (lf 6567779561946705330196) (lf 15101305037) (lf 15101305037))) (node (node (lf 43432789794823) (lf 3408193) (lf 43432789794823) (lf 43432789794823)) (node (lf 11745452171) (lf 918817891968090136) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 13825065024) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1098981674178215972) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 1117009263874179100) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 950352989259120652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773485231))) (node (node (node (lf 1597587) (lf 1144052310303654074) (lf 1597587) (lf 1597587)) (node (lf 10478164980977407000588) (lf 123158389325888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135252212498582) (lf 1008898683830009896) (lf 135252212498582) (lf 135252212498582)) (node (lf 8120901657) (lf 8560226073697495678984) (lf 8120901657) (lf 8120901657))) (node (node (lf 110512261177481) (lf 3473693) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486322021408760414342) (lf 1008885489690476560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 100063880151094) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 1062952876085444628) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6420178585566483398790) (lf 3391821) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15906250917) (lf 9150593950447406153752) (lf 15906250917) (lf 15906250917)) (node (lf 13893214411) (lf 116561655005256) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 103365501976618) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879653521) (lf 98966650126366) (lf 11879653521) (lf 11879653521)) (node (lf 114912858316945) (lf 1044957720103157796) (lf 114912858316945) (lf 114912858316945)) (lf 68727597867123))) (node (node (node (lf 13221568645) (lf 8523849849) (lf 13221568645) (lf 13221568645)) (node (lf 999886538786652302) (lf 15033983072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953443865) (lf 102266258800686) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 936852085981970444) (lf 761883) (lf 761883))) (node (node (lf 10403029131) (lf 3211559) (lf 10403029131) (lf 10403029131)) (node (lf 31338833158153) (lf 86871619387416) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 954865381221597242) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 97867272749106) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398537) (lf 3424599) (lf 44533509398537) (lf 44533509398537)) (node (lf 34637904994347) (lf 1116985074618007580) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724082885) (lf 9372062994310682837068) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020815994978472) (lf 1062952877964492848) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2080563219) (lf 107212585271320) (lf 2080563219) (lf 2080563219)) (node (lf 6863008549520194945170) (lf 10603724830) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 1098994318964588586) (lf 1728707) (lf 1728707)) (lf 1117027414004498612))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 711647907975233552) (lf 1466531) (lf 1466531)) (node (lf 846779546229620890) (lf 136351119769646) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1728667) (lf 792711603903922190) (lf 1728667) (lf 1728667))) (node (node (lf 9887797112474035109892) (lf 3424565) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 128104984289417) (lf 6715425574329711493144) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 136351925076026) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 792723698129174564) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316510998665) (lf 3539297) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123585063) (lf 1116994970222805020) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523139599) (lf 1117015861212676192) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 114361826410558) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 10603487262) (lf 31337759285257) (lf 31337759285257)) (node (lf 11363716797751741530132) (lf 1116979577328959518) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778329) (lf 7674485120582419595272) (lf 778329) (lf 778329)) (lf 17114783975)))) (node (node (node (node (lf 1138821) (lf 136905574121688) (lf 1138821) (lf 1138821)) (node (lf 1946378259) (lf 12215148598) (lf 1946378259) (lf 1946378259)) (node (lf 34638441930791) (lf 92367298756648) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 103363220275208) (lf 2023575) (lf 2023575))) (node (node (lf 92918464454791) (lf 3457297) (lf 92918464454791) (lf 92918464454791)) (node (lf 88859811120682653817520134) (lf 102264245534736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 1144013269855338548) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 846767999343181844) (lf 778319) (lf 778319))) (node (node (lf 96216999387275) (lf 3178821) (lf 96216999387275) (lf 96216999387275)) (node (lf 129205167055019) (lf 1116976278525181976) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107668971721) (lf 14227767360) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 8560081975002093977638) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 123153624596508) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 950352989795991572) (lf 44535523156041) (lf 44535523156041)) (lf 140203773255855))) (node (node (node (lf 1409359877) (lf 14020088513050675347548) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 1597504) (lf 1302559) (lf 1302559)) (node (lf 66524279136309) (lf 1116985074887098408) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564368537) (lf 9003083039456151584776) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454313395251101828) (lf 3408159) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 1143993478646038544) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 113261912113206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 103365100175396) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7600842271574581174406) (lf 3359055) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12684927117) (lf 139648178307096) (lf 12684927117) (lf 12684927117)) (node (lf 8634004080183119200394) (lf 13422788680) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757367775272) (lf 1044938479052324906) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117110136316053) (lf 10939924496) (lf 117110136316053) (lf 117110136316053)) (node (lf 30240126951443) (lf 9150404802561591132190) (lf 30240126951443) (lf 30240126951443)) (node (lf 123709085556937) (lf 116011094556710) (lf 123709085556937) (lf 123709085556937)) (lf 68727329169461))) (node (node (node (lf 11074183301) (lf 8523817025) (lf 11074183301) (lf 11074183301)) (node (lf 123705863905425) (lf 1015843) (lf 123705863905425) (lf 123705863905425)) (node (lf 94300641436780481776877608) (lf 900815587818078254) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007691) (lf 666610814337318926) (lf 1007691) (lf 1007691))) (node (node (lf 11476787339) (lf 3195179) (lf 11476787339) (lf 11476787339)) (node (lf 57728186064937) (lf 756688304577249304) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 102262903406650) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 12617777214) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090457605734408) (lf 3359067) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941189316623) (lf 954858784151683100) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 136353267253326) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960491) (lf 103366038847538) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 102265520603164) (lf 10671562903) (lf 10671562903)) (node (lf 8929061901273685835922) (lf 109961766567966) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 1044957720908464176) (lf 64327672045637) (lf 64327672045637)) (lf 1117027413064843444))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 10773348921001831055364) (lf 927820693310242832) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9224218816401005428890) (lf 1144009971320455214) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 882808890587643918) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13758472331) (lf 3408183) (lf 13758472331) (lf 13758472331)) (node (lf 1044928033423917192) (lf 9150395792063801491480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166948361) (lf 1144016568390221882) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 846774597486788644) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773257) (lf 3211625) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524510375) (lf 123151745286172) (lf 97318524510375) (lf 97318524510375)) (node (lf 100948774286038799349235726) (lf 17046683772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639370194860933196) (lf 134153036005438) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10330573028832560988180) (lf 89620801880094) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134702859460787) (lf 98967321215016) (lf 134702859460787) (lf 134702859460787)) (node (lf 680007) (lf 6125057697579801018376) (lf 680007) (lf 680007)) (lf 66528440393785)))) (node (node (node (node (lf 1138823) (lf 8523833451) (lf 1138823) (lf 1138823)) (node (lf 10671579283) (lf 107214598537270) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855654) (lf 7822338313941447966760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 882808890184990728) (lf 5973385289) (lf 5973385289))) (node (node (lf 84122371432581) (lf 3375385) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338443943) (lf 9664200720) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672799) (lf 8264979114614571089974) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 801722101290909716) (lf 1827023) (lf 1827023))) (node (node (lf 96217938927759) (lf 3293509) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879669901) (lf 112160387203096) (lf 11879669901) (lf 11879669901)) (node (lf 7969930299079227113608) (lf 1117015860944044096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 103365233590310) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190542357) (lf 3539321) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681310224) (lf 136347764326428) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535523123217) (lf 14161510560) (lf 44535523123217) (lf 44535523123217)) (lf 1144045712696787118))) (node (node (node (lf 2483134469) (lf 8523735103) (lf 2483134469) (lf 2483134469)) (node (lf 10551960982613777367054) (lf 13691805772) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339772715033) (lf 819750793988456494) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 103364831576076) (lf 16711885001) (lf 16711885001))) (node (node (lf 1138699) (lf 3522847) (lf 1138699) (lf 1138699)) (node (lf 26940786663433) (lf 1008889885857382424) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 1008906380411404342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 103365234393126) (lf 827459) (lf 827459))) (node (node (lf 26939175854093) (lf 3539279) (lf 26939175854093) (lf 26939175854093)) (node (lf 846773498378748044) (lf 86865713807388) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 59928820162629) (lf 113263388508236) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 846774598292095024) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954862087250813074) (lf 878288798956634136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 92487031319405306755432466) (lf 8264979101420431556638) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008921229322191048) (lf 116009885696042) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 136905641320661))) (node (node (node (lf 2617319431) (lf 8389402689) (lf 2617319431) (lf 2617319431)) (node (lf 123156108083344) (lf 17046683683) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576115755) (lf 11677466670) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 846766899428884494) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 3457327) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 9150341748868272947224) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 112162668904506) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 129754989854828) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059469) (lf 3490139) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026184060943) (lf 98964368424988) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 123159530176596) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 12616974392) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159251) (lf 1335324) (lf 12282159251) (lf 12282159251)) (node (lf 64325255864371) (lf 116558836432926) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 127558314950712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800631))) (node (node (node (lf 13745036271621) (lf 3178761) (lf 13745036271621) (lf 13745036271621)) (node (lf 15369314469) (lf 756683906530738192) (lf 15369314469) (lf 15369314469)) (node (lf 35738356244535) (lf 954862082686713908) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321693) (lf 1071960074937548814) (lf 6510321693) (lf 6510321693))) (node (node (lf 13758472325) (lf 3211577) (lf 13758472325) (lf 13758472325)) (node (lf 32438747488267) (lf 9150404799263056248856) (lf 32438747488267) (lf 32438747488267)) (node (lf 99135164195684672269221896) (lf 1117002666804314176) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 1044925280483213348) (lf 16443580645) (lf 16443580645))) (node (node (lf 6493974569610265067656) (lf 3195245) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 131403519221927) (lf 139646432968732) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967751) (lf 1004399483054063624) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 1071964476071067716) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520954929301) (lf 11678277678) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 100066832859176) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 8560027915313891016712) (lf 581655) (lf 581655)) (lf 66528306077753)))) (node (node (node (node (lf 1204363) (lf 17114816747) (lf 1204363) (lf 1204363)) (node (lf 12550627467) (lf 107214866972730) (lf 12550627467) (lf 12550627467)) (node (lf 100617260679318) (lf 927833890537193512) (lf 100617260679318) (lf 100617260679318)) (node (lf 8120967257) (lf 1071960074534895624) (lf 8120967257) (lf 8120967257))) (node (node (lf 110511187370117) (lf 3522841) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875364007) (lf 112159850332176) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592305) (lf 9371783759039157452854) (lf 4362592305) (lf 4362592305)) (node (lf 6510288977) (lf 81368021663764) (lf 6510288977) (lf 6510288977))) (node (node (lf 113810124955787) (lf 3424585) (lf 113810124955787) (lf 113810124955787)) (node (lf 15906201765) (lf 116558433779736) (lf 15906201765) (lf 15906201765)) (node (lf 8560262142083443753096) (lf 17046683712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1062952877293404198) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840614172431630340) (lf 3391869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369129474381381648) (lf 6862972508620426952734) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750395921) (lf 1004399484933111844) (lf 53331750395921) (lf 53331750395921)) (lf 16443662515))) (node (node (node (lf 4630814725) (lf 140204511772894) (lf 4630814725) (lf 4630814725)) (node (lf 8191075032088930599054) (lf 14228414548) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35737953542169) (lf 819750798014988334) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 846773496364531724) (lf 778333) (lf 778333))) (node (node (lf 5033271307) (lf 3260709) (lf 5033271307) (lf 5033271307)) (node (lf 57727112241161) (lf 6420178589958019465240) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 1116992771468492854) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 801737501433020464) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398543) (lf 3473749) (lf 44533509398543) (lf 44533509398543)) (node (lf 1062952877562298508) (lf 86869740339228) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 59928551661581) (lf 1008918475039309900) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425608) (lf 103365904678960) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1677910035) (lf 107212584779800) (lf 1677910035) (lf 1677910035)) (node (lf 102816485367955) (lf 9371783745845017919518) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229187940496) (lf 950373881993625642) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 136905641205941))) (node (node (node (lf 10134560903) (lf 3195139) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 684626312492679184) (lf 417827) (lf 417827)) (node (lf 11585104751532957843482) (lf 116559910174766) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810587) (lf 846770197963816974) (lf 1810587) (lf 1810587))) (node (node (lf 42333143965709) (lf 3326257) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447402121) (lf 783709902341521432) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 9150539925943575281722) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 747687701855387684) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773263) (lf 3408225) (lf 97317584773263) (lf 97317584773263)) (node (lf 34637770743823) (lf 100063880069148) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132620) (lf 139652204838996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 129754989428792) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 13087244316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638464533) (lf 9150593953745941037086) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 134153036005459) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712130791))) (node (node (node (lf 40134926016521) (lf 3326217) (lf 40134926016521) (lf 40134926016521)) (node (lf 15369412773) (lf 95667175669776) (lf 15369412773) (lf 15369412773)) (node (lf 35738356211759) (lf 116560312827956) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 103364831641620) (lf 8389369933) (lf 8389369933))) (node (node (lf 43431850270727) (lf 3506491) (lf 43431850270727) (lf 43431850270727)) (node (lf 10994736874783047434250) (lf 102264782405656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 112158508154944) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 936852087592583204) (lf 15906676933) (lf 15906676933))) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (node (lf 131403384971407) (lf 112158508154908) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 103363220594696) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 1098992670905106512) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 720660063086346376) (lf 13087703092) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846776247694688404) (lf 102265856147496) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777863) (lf 8560036922513145774088) (lf 1777863) (lf 1777863)) (lf 113643491687329514818043960))))) (node (node (node (node (node (lf 155659) (lf 136905708437720) (lf 155659) (lf 155659)) (node (lf 972865490711117960) (lf 1008906383028650038) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638441930803) (lf 1008898681950699560) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 7674638242969750470664) (lf 1728663) (lf 1728663))) (node (node (lf 79791760605869320014209030) (lf 3375377) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 9150404794865009737744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956063) (lf 136351522422836) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 738671706507608084) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863667727) (lf 3440961) (lf 43433863667727) (lf 43433863667727)) (node (lf 15772016811) (lf 954846689523925016) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 1117005965339246656) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 846770199574429734) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 1071953480082866318) (lf 116556554731548) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125265038) (lf 116011094343692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 131407411798191))) (node (node (node (lf 7158066364012550996100) (lf 8389615725) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279072873654468628) (lf 524323) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1107986125593821334) (lf 136350717116456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 8707800026287440527368) (lf 15101272277) (lf 15101272277))) (node (node (lf 110512261243017) (lf 3490077) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 136349106503696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 1098981673104474132) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7600770206283894702214) (lf 3440973) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685025421) (lf 1008889887736987672) (lf 12685025421) (lf 12685025421)) (node (lf 15772262603) (lf 123158724870216) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 103365502025770) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457376912) (lf 6863008537417445982238) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085573321) (lf 950352991003951142) (lf 123709085573321) (lf 123709085573321)) (lf 68727597867093))) (node (node (node (lf 10000375941) (lf 8523849825) (lf 10000375941) (lf 10000375941)) (node (lf 88521357598865) (lf 123158389555296) (lf 88521357598865) (lf 88521357598865)) (node (lf 66524816023593) (lf 9150422825756193669166) (lf 66524816023593) (lf 66524816023593)) (node (lf 680011) (lf 1044938477039058956) (lf 680011) (lf 680011))) (node (node (lf 11476770955) (lf 3227943) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999397) (lf 9150296712871999160344) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 1008908577555349562) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 103366039699506) (lf 1876131) (lf 1876131))) (node (node (lf 10035389073414974177288) (lf 3473751) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941189349391) (lf 900815587817930780) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 1144026463994871884) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1071960077219250224) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563207) (lf 89620801110044) (lf 2080563207) (lf 2080563207)) (node (lf 8929061901273753084066) (lf 1116979577060065310) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990867) (lf 122607358115888) (lf 1990867) (lf 1990867)) (lf 1117027414004367540))) (node (node (node (lf 11208417415) (lf 3293443) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 783705503086903312) (lf 1351717) (lf 1351717)) (node (lf 1126003273486450858) (lf 11677958190) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 2056395) (lf 801718803158679566) (lf 2056395) (lf 2056395))) (node (node (lf 9887797112474236461060) (lf 3506485) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 792726454291169416) (lf 810731500105793560) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259986953) (lf 12483264570) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 846773497975144484) (lf 7852630117) (lf 7852630117))) (node (node (lf 114908697043081) (lf 3162467) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026049777679) (lf 109955995140124) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 1144037459111149664) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478797) (lf 127555966140478) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 48932092846101) (lf 10940039198) (lf 48932092846101) (lf 48932092846101)) (node (lf 11363716797751741415444) (lf 1144001175227432990) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 729159) (lf 7674512142180183867400) (lf 729159) (lf 729159)) (lf 17114783927)))) (node (node (node (node (lf 1204357) (lf 2056315) (lf 1204357) (lf 1204357)) (node (lf 1946378251) (lf 12214362166) (lf 1946378251) (lf 1946378251)) (node (lf 65424767508519) (lf 109962437656616) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002143725928598) (lf 936823494652919816) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 92919001325703) (lf 3522833) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811120685952352403462) (lf 837748703850086416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 837769590544482358) (lf 34638576082975) (lf 34638576082975)) (node (lf 1040479) (lf 846770198366470164) (lf 1040479) (lf 1040479))) (node (node (lf 87420906365063) (lf 3195205) (lf 87420906365063) (lf 87420906365063)) (node (lf 8633913991695749628042) (lf 83571205734424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035209) (lf 1117009263874179136) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 846774597621006374) (lf 6912794663) (lf 6912794663))) (node (node (lf 46730922074131) (lf 3408249) (lf 46730922074131) (lf 46730922074131)) (node (lf 26941189333009) (lf 16643981340) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412365) (lf 116009886548010) (lf 53331750412365) (lf 53331750412365)) (lf 1144045712696983758))) (node (node (node (lf 2483101701) (lf 2089087) (lf 2483101701) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 139648916504640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558569) (lf 1144006672785571880) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272265) (lf 846754804666581004) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379454317793297612932) (lf 3440927) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 711652306021744664) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336097181701) (lf 927841587118587958) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 90170691403812) (lf 843877) (lf 843877))) (node (node (lf 7600842271574514024582) (lf 3408207) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 15906349221) (lf 1116976278794076184) (lf 15906349221) (lf 15906349221)) (node (lf 1679437) (lf 139651399532616) (lf 1679437) (lf 1679437)) (node (lf 13282196222757233557544) (lf 1062952877561839658) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 117110136283269) (lf 13087408144) (lf 117110136283269) (lf 117110136283269)) (node (lf 92484965266054652776169490) (lf 9371765731446508404766) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724066449) (lf 122608164323366) (lf 114912724066449) (lf 114912724066449)) (lf 112434676557187077582389300))) (node (node (node (lf 13221666949) (lf 8523620417) (lf 13221666949) (lf 13221666949)) (node (lf 88521290481808) (lf 1335420) (lf 88521290481808) (lf 88521290481808)) (node (lf 94300641405253634983526424) (lf 918829986595995694) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 614427) (lf 792721504877281294) (lf 614427) (lf 614427))) (node (node (lf 13624270987) (lf 3244331) (lf 13624270987) (lf 13624270987)) (node (lf 57727649128457) (lf 7527028270378879615000) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 8265042167208377647162) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 107764757299268) (lf 1892515) (lf 1892515))) (node (node (lf 79724190736521) (lf 3391835) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026184060967) (lf 11677319196) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 13825441870) (lf 130306155323533) (lf 130306155323533)) (node (lf 7181262891) (lf 1098976173398360114) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268893319) (lf 10939269148) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 7822338308443889827870) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 103366039068722) (lf 64327135043605) (lf 64327135043605)) (lf 2023543))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 13745036271623) (lf 13745036271623)) (node (lf 88255274414891845003001860) (lf 9663905808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1126002723126591642) (lf 819754092523339828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810525) (lf 936852086116188174) (lf 1810525) (lf 1810525))) (node (node (lf 9731940485) (lf 3424567) (lf 9731940485) (lf 9731940485)) (node (lf 1044931881915957384) (lf 819738699360550936) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729259970569) (lf 954873077803057216) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 9002812838871671652388) (lf 7852564517) (lf 7852564517))) (node (node (lf 114909770817673) (lf 3228009) (lf 114909770817673) (lf 114909770817673)) (node (lf 97318524510351) (lf 524316) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 116009886015530) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590604) (lf 936856487249707076) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 84628054252196339615170568) (lf 107212987924510) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 99517816152213) (lf 810740300225347624) (lf 99517816152213) (lf 99517816152213)) (node (lf 974931) (lf 6493992579054663139336) (lf 974931) (lf 974931)) (lf 66528440295481)))) (node (node (node (node (lf 1204359) (lf 8523833403) (lf 1204359) (lf 1204359)) (node (lf 10671579275) (lf 12483584058) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 112161460944936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 936852085713534984) (lf 8120901717) (lf 8120901717))) (node (node (lf 92918464454789) (lf 3408153) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707719) (lf 1116971880478670864) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216607263) (lf 102266795671606) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089183) (lf 846774596413046804) (lf 2089183) (lf 2089183))) (node (node (lf 113810124972175) (lf 3342661) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906250923) (lf 918817895189413912) (lf 15906250923) (lf 15906250923)) (node (lf 8560226109437932765320) (lf 123153624596544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 882808892198256678) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381430824) (lf 139646433460252) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750412305) (lf 12617777247) (lf 53331750412305) (lf 53331750412305)) (lf 1144045712428351662))) (node (node (node (lf 4630618117) (lf 115457101795695841518534718) (lf 4630618117) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 112163273277516) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279136297) (lf 8264961095818015064110) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564270233) (lf 846766899294666764) (lf 14564270233) (lf 14564270233))) (node (node (lf 1006739467) (lf 3178789) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128487) (lf 10200776728) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 136351656640566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 1071947981517602854) (lf 876647) (lf 876647))) (node (node (lf 44531361898509) (lf 3375445) (lf 44531361898509) (lf 44531361898509)) (node (lf 1062952877965000868) (lf 954849988058529820) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 44535388872717) (lf 116561923440716) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 103365904629808) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954862087049461892) (lf 837759151089598488) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816619602099) (lf 102265185058846) (lf 102816619602099) (lf 102816619602099)) (node (lf 941365585509941392) (lf 116011094589482) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905641320629))) (node (node (node (lf 2617368583) (lf 8120967233) (lf 2617368583) (lf 2617368583)) (node (lf 303139) (lf 17046986878) (lf 303139) (lf 303139)) (node (lf 11584834533905444192282) (lf 1116988373153087534) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810643) (lf 738668408375377934) (lf 1810643) (lf 1810643))) (node (node (lf 15944059559947) (lf 3178801) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104447402149) (lf 756688308603781144) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 113262180548666) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 130854501482606) (lf 1990851) (lf 1990851))) (node (node (lf 88520417992841) (lf 3539291) (lf 88520417992841) (lf 88520417992841)) (node (lf 34637770743847) (lf 100059853537308) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 9150593983432754987092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 107764756545592) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546503) (lf 1597468) (lf 10671546503) (lf 10671546503)) (node (lf 29140480991253) (lf 9150539910550412492830) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 116011631607876) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986798647))) (node (node (node (lf 40133315338245) (lf 3211529) (lf 40133315338245) (lf 40133315338245)) (node (lf 99517145063557) (lf 7527028265980833103888) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356244527) (lf 12080119860) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 1062927584633274382) (lf 6241820749) (lf 6241820749))) (node (node (lf 918813498284261508) (lf 3277113) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 58827831894059) (lf 9371765728147973521432) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527527676485877768) (lf 109959484866624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 1098968476816965668) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638247921714299016) (lf 3244397) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403519221903) (lf 13422362652) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 122604673761288) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307833233612) (lf 1044949475376562256) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 88520954929289) (lf 13087653934) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702859460773) (lf 9150404808059149271080) (lf 134702859460773) (lf 134702859460773)) (node (lf 974871) (lf 6494001586253917896712) (lf 974871) (lf 974871)) (lf 66528305946681)))) (node (node (node (node (lf 1335435) (lf 17114816699) (lf 1335435) (lf 1335435)) (node (lf 837756402512576650) (lf 116559171977280) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 135252212596902) (lf 116559507521576) (lf 135252212596902) (lf 135252212596902)) (node (lf 6510288921) (lf 936823494652968968) (lf 6510288921) (lf 6510288921))) (node (node (lf 110512261111941) (lf 3375389) (lf 110512261111941) (lf 110512261111941)) (node (lf 6715398561535624495238) (lf 113259361976336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362543153) (lf 1008906378532094006) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 1098959680723943444) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911367) (lf 3457353) (lf 96217938911367) (lf 96217938911367)) (node (lf 15906201741) (lf 9150539907251877609496) (lf 15906201741) (lf 15906201741)) (node (lf 1663051) (lf 136347764326464) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1071960076548161574) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702697) (lf 783713204902936606) (lf 11879702697) (lf 11879702697)) (node (lf 53331750363153) (lf 122606552809508) (lf 53331750363153) (lf 53331750363153)) (lf 16846315699))) (node (node (node (lf 9463472261) (lf 140204511707358) (lf 9463472261) (lf 9463472261)) (node (lf 999887088878043286) (lf 14228676692) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 66524816023605) (lf 9371765740242601426990) (lf 66524816023605) (lf 66524816023605)) (node (lf 761939) (lf 103363488710668) (lf 761939) (lf 761939))) (node (node (lf 2885804043) (lf 3309861) (lf 2885804043) (lf 2885804043)) (node (lf 31339370061861) (lf 6862900447727854010392) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 1144014369366966326) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 96767761121328) (lf 1892581) (lf 1892581))) (node (node (lf 26939175837705) (lf 3490133) (lf 26939175837705) (lf 26939175837705)) (node (lf 1062952877964951692) (lf 810740295393411100) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100344827939109294114947140) (lf 136353133035596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425576) (lf 882808892869345328) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2080579607) (lf 10939990040) (lf 2080579607) (lf 2080579607)) (node (lf 133603213615283) (lf 918821190502973470) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 1044951123436044330) (lf 1728595) (lf 1728595)) (lf 136905641074869))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 1351843) (lf 7526956208386795044880) (lf 1351843) (lf 1351843)) (node (lf 103916399648939) (lf 123156980039726) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056415) (lf 765690006139650062) (lf 2056415) (lf 2056415))) (node (node (lf 42333143932933) (lf 3162419) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318121808009) (lf 95667712540696) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 123157785346106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 846768000416923684) (lf 7315726437) (lf 7315726437))) (node (node (lf 114909770817679) (lf 3440993) (lf 114909770817679) (lf 114909770817679)) (node (lf 61027123585067) (lf 102258876825628) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854107422429315212) (lf 136354475212896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 130854501072952) (lf 16846250155) (lf 16846250155))) (node (node (lf 1253401) (lf 139648916504604) (lf 1253401) (lf 1253401)) (node (lf 64325255864357) (lf 136350046027806) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 846753704886501384) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130743))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 40134926082057) (lf 40134926082057)) (node (lf 15369281669) (lf 783705508321542160) (lf 15369281669) (lf 15369281669)) (node (lf 35738356211743) (lf 9150539922645040398388) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 882793497827508244) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603766799) (lf 3522875) (lf 25840603766799) (lf 25840603766799)) (node (lf 10994736881380117200906) (lf 9150422813661565763608) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035271) (lf 1144026463994478656) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1044938478649671716) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 3244399) (lf 3422724115) (lf 3422724115)) (node (lf 131403384938639) (lf 13825064988) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 122608164077576) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584176538450182190) (lf 1062977068025610344) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7969714099905612644488) (lf 107214464319540) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098981675319574692) (lf 9150422822457658785832) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023641) (lf 846770197561163784) (lf 2023641) (lf 2023641)) (lf 136905775554793))))))
set_option maxRecDepth 524288 in
private def p31565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x387c13f8df304ae1b747c386af0512103470746dd84fe37cc359c2ad1c1d13ee314860e8837243445b827f1be600d470f8ff11c4a1c5c3598e0b08360f3c27d8f870dba38843b78e2720163884154879d202d406670382bf1c1d405e37984a30e82138425b85cb0f951dbe251827f1be622dc01a8f87055225cc48687490a7a1dbc25a8e2b09c2404e37a87408dbb0f3c13f8df30dba38ac70783dd1bce061c808c04f0bb206da36ec27f0dba37ca805ce2b0dbb0f7c70744fb879e09fc6f986dd0dde1bc47158e210f3a1f2c2ec8e0f07ba379a20dc71704c209fc6f982571b02360c13882690dba1bbc37882a91c56388439f87410ffe13ec20d806705491ace45b827f1be600d412b8455200e09c435983b12013101c707500784fe37cc800c3d11c1d3fc645b827f1be600d43728f87058e383a4bdc069054920360278fc484ff385c406827f1c1e4004700825b05523fc4703832f065a389c6f08749017625ea406d0011c023fc48044805900a17fc406496f931625ba10ec21d0436009a4c4c8cf201e3f82489c74d1c51237e368879090b32164004489186a60e5a42ec21b08d1154642e80088a8f15442a3866c9107265c46f486f90de227213fc27f1c2d133e25284ce90d301a430748658e221d0242dc7110e7d1b9e4c0898884ff0cb413f8de0863305fc3cc825d121a244c42d886511be224c4c49011076509fe80383f51bce00cc1f48e0b02fe220c715879904ba383c13f8319065e09ec13e8e0110d2389c3a480bb0dce0bf446588cf10b6218c4488973130e23841d9900b0a5e14f471084a5099e172c808c7b108720672805c76d1c4d401e4418e2b12f2388437690070dfe389c1968de106323804434887f8e92096c05d853d10fd401e4418e2b12f2388437684a304be0a0418c832d065e00a40268e0110d237847138de704b602ec3a4853d0b9e0bf425c88cb132e2432441d0011105400e03182a29ffb266446c4fe59c52379406687969faf0a7c15080150d920c3a488c7171c49220e70b8e012026389c3a4886904b60fdc19689791bc2388405d853d0dd221fe7f282fc90d338047f88e071fae0d1c43480631bc921a67008ff11c0e097c1a08fd706920a8c38e8e2884ff3ff413f8e2b202621a213fc3cf1ffa097c13f8281009a379c0248de1005225e471084a320063fc43768e1706320cbc8058e011c4e220c05d853d05fa3fd443f427fa0223ff437f90011c023fc471387031c56220c13f86dd0d7e0f3c4bc8e210946400c12f8037017614f43b6897312ee216c43188cb12220bf425c83411fae172c2e782a31bce005c0db4ffd9ffa404c7134ffda00238048018ff10e92385c1968de10176402c17e88cb10b6235c803497b85fa232c42d88d71ff921b6436897aa02b265c461500384b6400a809c32f1c2d40466f0832d1c2d25e612f80510e0a0a023b7c6e7094600dc29e84b90f5a1dba441c8831c4d21a671383cf04be1c0c1408029009201440268de11c42379c43488838e92400a434ce270dd214f4251876d12ee25e443188691222220c25c819b01ca02ec801500f90c6231a2bfc4a700ca15fc38d84de88bf117c70042fb8e920bea806c8cb10b6235c1cb47558eee1d4c3aa866ca0173804804ce07068a387a803ce0f05523fc47038ffd9ffa387a802c1db0849400e70090018632385a7ffc0bb05f13ff624c83969ff726644664ff9894a014438284ca9fef1294028870509993fd64cb88ca9fe73f842b0c8c310b625ac394455b8ac219642ad4ff18642385a7f7c959110522064408fed931624427f5c79d07953fa64bb88bb931622ea7f3c6eb007209c222fc45f1c2d21fe43f890d01ca066c25c4fe58eda232c4cb89729fc71a0c31386a69fc3096c02b8359051534d64438d23934e22aa54fc6f70e792a761c5814a825b17e44578993128904ae095801502592a6e54d8d35153a163454f4a9b953634842c88d229597111c219844915953f7e21b844b15dd3d667ac849b1ec93f7642288531a3934d62cd85951a693f6e3ce86f50f853f660668757061d247e4c2891e9faf37ec70383431c011d16349862f0b661a9a3a1c7450d7e1d0a7eac39115bd3f4e34985c30c4e183a6fac2b7055637d27e8c6930c621aa27e7c6930b4614942c145878d2a161a284c37b1f9913ee28484fb0c1d3f363ae87929f973f0c3c74fc99046208436d4fc79f42091428ec217004d145e28e85fd0a2d3f1625285d90e02133a7e1c75b0eb219b27e0c63704053efe31b82048e5f267c49c472d8e5e1abc3964fbd8cf6174c1128fbb92763ee64c988a29f6f22844cf895c9f6b10fc2504fb38a4215027d8c62f0d26169c7d586590d493ebe0d682029f5b1a5426a85250b42160a2c3c4d50b0d3eae26a8fa98d26169c2c14fa7903e20fa7d2c6930b5a1a14352479f903e1e7c1e547978eba0c3a3cac7970d921e527d1c8ab134e2252233c6390409081e108845a83fb081c30081fc88cb119c33584649f43074c10a82449f3f1e0c3c281289f3b0dfc1534f9b8dea1cf27ccc691041618f27cbc219047d3e5621484751f270eac20b4f9187560f9231ec47f1f1917962e085e50c7a17527c7cf911f1e328c2158c789f232c3457a842915d93e3e21e843118e53e360e482309f170314064866c9f13061c1e44f8784ae09b27c2c04701ed) (ReplayFast.packedGroup 6 0x19548104fbf81463efa842c72f131d025604a808b004d420e10984172103116c476c8ed11f7267c47d507f8b8212b42e848eb934e23aa83ec6330d5141ee3c290789287269c4a185f8a0f31f843f286da935326a4499c985126541de0ca87a71c3d41d603d81f0a0e706540f64f938fa210b47c950718756081a2efc1ad0bbd41be3ef8806a0db064c113506b80f607aa7cbc6991f2d41a630d859f0d3d40762e1901c916b242c45a50679d923b641ef8eaca0cb1a142d886a6a0c722bc20b88ef932623ba830c9931131417e3ee87d90db540a62fc8895134e250a41ec697047e19ac41e48aba05222aa82ec81d10361b6a82dc5c710361e8282cc3611e8d210e34b881f1085415e08b8582a0ab170c34385dea0a7170c2ef45db8976176a828c5c30bb5413e1088226a09b089c825c8a1112d412610581bf122608c2823cfa303d902ce0df8e26816302c400580b2a08b1c443798740a0871c9440550418f0a1e2c36d503f80f613d281ec7b70f7a1b6a81dc1951be717046f95039876e119281bc3ab1ea140d631c8200a06710ac20b5029934e256a813c6992043076411f50098c723782803c963114e089a800c217021608f270fc6190b82387a7ffc963121126964d389a49ffb04cc1124fe58fbe07647f1c3b708413f160ec8f969c57084c409869103920eac245845b11f6267c45682309c53135428d499d933e2672713c69108f2084c1184e2189f224e649c899f123524ee4c9893a9c3f17540f68e0f9272267c44b4e0b903e381e3ed8e018d2e20f26fdc939133e22b26f9c5d51bcf24ec4c988a3044d3796388883a9bc307441004d838b861eec7e186da9b03258c45948a1933e22824bfc1d112fb1f9c210497b84163e64489c22711e722ac4d3889e91c307347cb48cd8d263f8a465c7db118f1efc3f8c62b100d1dbe26984f48e43085c11f426d807a09b236ec68709761772359c4490c4a07c22aac7210e3e183a2a3c75d0f210ec640f83458fce20f217fc6e10fe21ca2147c2610e4225ea13fc2ff051e381c70f834104fe37cc70782bf09321dbc1a242ff85fe401c70543518e0217643e643018de61cfa17cc6f50e7d0a3e1808e1f06820bfc705827f1be6095c35b83511bf610441d88e2906e20ddc7008de508aa015c05f828f118a266446682f887631d343a38e01062e389a1a8c36d06ea244c70043019c3e0bfc70583512012387c1a082ff1c1609fc6f98257076238a41b8837506ee38046fd8de508aa015c05f8301119e262c46386b3050d0ec635c8e1f06820bfc705827f1be6095c3868dfb06da0dcc7008de508aa02fc18088cf1316238480083b086a31554713854706a238a22a3ce1f06820bfc705827f1be6095c1b8837506ee38046fd8de50dba104402b88cf201e0a3a1a8c5551c4e387c1a082ff1c1609fc6f982570a8e266446686dd1c020dbc1b68de51bf6015c2088351051d1b7612b845505f5151e70f83410a8d15561948e168a8f25f422fc8350efd0d464638835131625fc3bf434584fe37cc12b826904d600a401e8039006a1bac3778e211bce37847138e2b0aaa3f1217fce1f068a0d0470782ff1c0e126422f902104fe1b746f943459c1e0bfc703849908be408413f8df3057e0d4470083450a8d0d4670782ff1c0e12641a8845f2042383c13f8df305fe381c36ec2bf0a8f1dbc81344619ffa22e21a8c45f05fe381c132835306a23f9222fc46108bd118e38b88f288c3385c70f82ff1c0e0d1413f8df308a6095c23184610a8e232c813454785fe381c13f8df31c1e0afc12b83cf07ba0f7c6f38e2b0dba151c13688cb916e265c4658fff05f637841998e268a8f09fc6f98d811b06151a813ce171c1e09fc6f982ff1c0e0afc8139028a0631fe4394502f87da2012816c6350c1d40ae31c82028a8f1bc43758e211c4e013c2a38fc4a05309fc6f9825704d609a437786dd1c55409e13f8df304ae0fb41f58e2b1bce1bbc01c826e91e7018c15348c38de61c5c16d873e8513095c47988f7132e260446188bd05120a1c357800104dd4086707827f1be60f741ef8de71c56405e132902892231c043e2441b8e9a0d8405f82fc85ff385c20d902b1bf640b4031837312220bfc70b4e2586e61c5c16d90029223383c132827f1be60aa4163891105450bfe80b8e01064e378405d827f1be600d41948e270e921bac8158dfb205a0dcc707826504ae09b445b88b9132e266446588f505fe114c70f848906be11dc714871d20060b6c7129027205e3fac71583df204140be70783cf07da11343fa8e2aa04f383c13f8df3030e379c1ee9026a05b405c7008de5205a0d7470f502d9c2e106e80b841b1c0140ae80b8e011c3e0d5c70b841b84fe37cc12b8329064e389c20d8de0a053061c1f98feaa04f095c37287f904d6113445c899911e9409605f835905f9408e386877ea0431fd4226501f9126260445e501d8d06177a80dc7df203318d439d8808a02f0c4c70b500b894614f425c491592b224527f8d015116d106e3a480bb08363fd417e486389b2009a42fc2650d921b44153801707991dbe45c8ffd072d1b7613f8df3005200f401c8e211bce17640c381b68d6302dc09a80e0883702ec13f8df3006a095c45b841b05fa1ac43a48f871c4e385c19490188837233c43188e1083637ec466885f118a22dc13f8df3006a)) (q (ReplayFast.packedGroup 6 0x1f363b2882c8f8f1f3436187c6a27318c435651379f0e11841ce51358c9e15b2899c1d3031544c64a18936a07719fc0ca9073095a40ea4a8c86712a144be3f38e00a25b18bc352512b8dee132a894ce0f03d5449e1488424a00b0a5c80251258d06189c35251238a4215aa88dc675223544861db841ca227414482981af0995431e39d8804a0db18244055069809e132a824c5250b0540ee70790daa04b0a4420e500b8c6a1cec28c860910113f9e34286a49fbf1f7c4044fd789aa144a7e3c6830d513ef602080450bb93ebe0ed8f9d80c2183a6fac4c320a1360e0ea8026966b1ed46c149a78d1a444a4cfc67b218d26663489048932f19ec81d431987aa0c624c9c6991f8d26462e08fbc93171a04836445f8e12117a4c2c4291f21260e345906884db1bc4136498184c63f5a12cc259204925d6374900a92e3111c7ef4969856a37d217dc25b05f5259e12b8fe692c718b47d7495984922cd2119c69104650a1e12c8286921709847ce43b384ba0eca1dac25d07690ebe12e83ae8517096414542fd84b60bf225ac4a3096912de25184b68973128c25c45d78b82175a135c25704d509c612b82708adb1a342b645d58b8217522e8c5c10ba108de3488236845f1a4411742358d2208d241bc68f106d15ce34685728ae31a342b8456b8d1a15aa2b7c68d0add09be12b826e84d3095c13448ff921623fa474c90b11d1252e4b1894a90e3258c43848a792c6229a430c98b10c121e64c588788aa326642a8490f9332243a45cc9991171255e4cc897480b3261402c4929930a24a2446c985111921ce4c9887290d7264c435495593262642472c99311c9251e4cf8946924b267c4924949934e252247cc9a711f12406480898292a724044b849179202245a43dc95910f523de4c088f69127260444946bd932e1af242cc99710b11af64b386bc92a325a435e465392ae194a4a7c9530ca525364a88652929725543294949929a194a4a3c94f0ca517e64a385f8928b252c2fc4873928a17e2438c9490bf10166439805890d721c402c400990d60022430c8610011447e385828d84b20a3288ec1c904631a44118511b8c3e1a7e345869e8bb718a434385da8c7b1a4431e4de58d2e3792832c69320c9437e31c90de8e431a64390446384c2118a20dc25b0835400e13090029fb3098c7ec4feb84ca3faa284c71d0a113e9e34b8fa68f3f09943cf479784c61e5a140c25f0501131e25284c6899b129426647a18b8e1e820c5c5c903150a9613082a4854f098415346ab8d261aaa354c6930d511a9e34986a68d4b1a4c35242a384c20a8a150c26105410a7e130829e8bc7170c2f145dd8b8617722f0c5c30bc114b6254852c899312942645119818a3e12265c4a50995160e34a85828d5b1a4c35644df894e137a187c263061d161634a85848b031a542c045898d2a162241dc697107520fe34b883e879709941e543cd84ca0f321e4c26507910f1613283c4878f09941e34f8984ca3e2288bc1d108cd090e34c8242847b1a6411e423f8d3208fa120c6990481210634b8840a1fb18bc87e505b8fc2416a712c2611c493e963178fa49f431a647d042458d32091288ac4d70c1d444e117864f0ad916a626a85a90a354446292855ca21f00fc054510d82de02c2885c6cb0e7d44260e184189bcb1f946f251078d2a1354307510587c20f8c778510391f622b2800c69920014406281860ea1ff076421050fd8d261a142d686a6a1f71f6c40550f98d02413a878c7ad21e124ae4b1892aa1ef1be43a050f583a2080a879c7a3100d421631287a7211242143fe50898c4a1a0484450f18d02431a877c1cd1f2d43b682681e8a1d71a142d1855691c31a4c12488e0a11b06b484650e98b62093a873c691037e08c27ffc67b032a413a48ec9931239174e2e08195209e3eec2e948b391663ffc25050e5a1a6128244ec89d09ea242c49048a9921622a2871c67b032a07a4825904ea14f10bc85350e1914641840f450df8fbe202a86ec817091a41c282bc69909aa16a482b43458d320d12078c0f1004d436e2e085d2a1b3037411450d78cf643560ca8e1ea1a7228448250d189a613da867c1f3110d423e33f908ea19b09343a24df38cf637ca865c639100d432640587150c1d431e0cd8df2a18b1f6c40350c38336089a860c8af11de1062433c00912b2219a85fc1bf03d942f6294866ca17701e40f850b9831a089a7c6c691092a3e321d8c697076142de2e0818d0ba942d634884931f1942ce4508888927f258c49f488f9216223a496c1e91117418444541f3934e24b20f4c1f30bd607a283ec693049241f2321c6510c86089a858d061120d42be2f585e9083142b62e0861703361eac33d85d48bb7170c2ed50ab81ba16440a446dd8b861b72854c7270c4201f4269859509ed429e1c690a588fa1282851c6010c1a201a850c3b712fd427e08a8254a0e71864839509d9e3a14e471c509b839a1a64123823d040a080408581a3012923564c288d488db0bcc2365099832a089a2efc5c30bbd425e340819320da3ee682581ec913319fc06e88991f720892844c5c1032a422284ac1af034e009a849c69903b208641225091842241b2847c0dd0449107e292866c883b1074306841ea11b0744845c62d040142263d385d49f8b1a647e250878d0218943d3903aa0431a4c83e46558cba) (ReplayFast.packedGroup 6 0x6400d9078a34f184c8d3522986f60a828d2c0dd029942b62d186a49dd71eac7755007a45222b27dcc8971142088a7a7cfb704513bbe45091a49dd742b40cd894111d20f9a74cc08f004d3a5615e8eda9d0b070c30f8fb891cf0f9480388e69217242c74a8eef07c23a1274ac3df07ba3a62485cf4f1d2a0f8c77546458046009483c422b8e3a242a111c2230c8a08aa945c83f10821f9482e41d38c16074c0eb928b0b05191e3238872a51b0484945c11d004d4a260259287818603da942c0c701ed4a0e130825f05d54a0602680510bb949fe36686d30f2549f636380110db206c43e29052a4f71b043c95279854e1f9438e883aa4ef22c449988af0d220404269887324eb191c2b652738f1a3e9a938c4d310e549be31281ec9f13189c34192690f3a3e249355267a0a2499c829526da09643e2935c7c50e021772934d05320a2061c933c04f0361499632d865d08d5498e06e859b028d14ae7d0852b048a264c33484dd0b0514ae30581d70b0614ac01352618cd2091236ec6290db9497e023804b0bb926a63be84d30a4226a441b45f9926617e292ec6f305d5147692482430482075c28e525ba0f22102086c10d0222009a92cc097011a009a92bc0c30251495682e907b9c0241ec41f52538e5649464a988c0a49f1c0436d524d84320902925c95f2235044e26e81130b05492610a81d3047d491e8f084b4a267085489950818426204c84052458dca44da7dcc1930cea3ee48484b1b8a4215ba478cb1b11e2467a921c30308c94906333883ea47f086c1e4514383ae450a91ec07b03d1464e342919298e732f43d68c72932b065430c820b132942061d5848b21022c6a8c7c115048520f68c786a90bfe180441e518f8cba196c8c78e00a43718bc2d986aca2c71a342699162a43316ac3c950d58cf6070c86a520b8416439a8c9c5b10d5544c6312807b22a12c6e0e48b1aa08f134c8984d81832e4862478cd8111e13e4e90d82369637122c7c949958392411c88e498f89a6464a49fc5d5127e0f924c6c65b1c01187630086a88baf187458d44e78b82175c49b89410e5e250c437898f03de139c3fe45e5837e411c87345d78b8217942eb898d03de22544378943132a482a4c6c4e509de250c4c687fca32701ec8c9523b8392070c5634b1b8c2e189458d52398cee175227fc50d09fe183a389c7150e26183a91bcb1f0c3e355a91ac1c303d948ce25690daa43319e490c5231860611aa49fc93f11cd23b60e183ab091a1f5486e88ed082d3fee7fd88d8a45f08443408228a41f483c289522d8856425a915cff505f9484e0c99212a45322841145227a09a07aa912c8a711f906e603c81e8836b06e400781b4a433070c3d69218a4471c5c1535221801a02aa7fec1bf041618640ca867b2252175449b89411a4622a47fe822ea43f252444f51458c2a45128fed1fd113d48760498026a43745c42b852198856387a90bc6590d4948561df86daa42710ac0f650bb889642ea908c05f221d483e02284cea41b12a4336520b89c61ff2904c9530011481e03e814aa40b06ec210520389561562900c6710d3d47fe3c68840a3fb348c8cf51fb8fbe47e6862880b1c0221043de871120b947de3068244a3eb380442090c51016207440d87110dea1b6a8f9c21323e3123c11951ef85260b9a8f6c7e70f12478a8f5c81f08d147a61bf8792a33b04048ce856ea3cf1cec40551e5820208ba8f1d05d1c01478648b88c0a3bf1e243c186daa3bb18347004217842e047411e4f8d84163e328edc1f30ad947661058230a3af137c30751d5902625228e9c89f1a4607cc8d1d1a3045d45be036916f21bd474636587c4a39f1c0426351cd89aa16028e5c20b044d47261be8fcca38f023c0e7902aa38b012c26451c38e0213328e0c101046546fe2699122a37b09148ddc11b023e009a485c063121522ae455869ea37302840fe51b78fb620ea8dac0a1040946ce2fe860b040546c639b86daa35f1c1426751ad814e3f027edc3fd1fb6100a8d5c1cd0409469e8d385d4a353436c8d3c72f234b257434f51a38bea15b28d0c4ab0a31467e245821322394676327822e9f8f189c7e3519b80be0ba28ccc6090b11465e06e916aa2ff13448bf4e21895a19dc71090daa32b012c2655193837e04040f59191a0c2269a8c7c60d047d46362698101231a269a894d1290ba9463648e84f6a31718bc35451898cf2065c3d685d4a30f07644be44f9895606342ee41f18c461e8c2f184ab09f207c427a51858cce157a8c1c6290f7612fc82851818fce20ea8bfc06d0a3145f649488a4a2f71cec39b84caa2f3016c0555177815645d600b81b0a2e7207c7005171926622c285bc7a3216d45be39284f6a2db155c02584cca2d719fc4508925044a45a63278540a2cf383c0f451658a4e1b6a3d0c7e307761e828b1c5f9123e13da8b0d02903d5457e10c8244a2bb0104055515b803a06c28acc78d0b09455e27c89399272174289fc1d5227d269e4578931134d07c62fa87f503e145562fa84f48afb3f0c2be852ca2a713442b85151838610e40f8514f89a615b28a6c0450991452e37d88089b07149c33641db83b6360a8a4c1bf041608ba8a3c8f3045d16a605286350e7616a24d4c9a90ad5451625690db0a7e24a449e514383a6009a8a0c725101144fe1dc818aa27b1c04265513b8f46))) (q (q (ReplayFast.packedGroup 6 0x1c742c448258aaa0a92369c6d70da612a441253858d8a1b3439e538385ce118c1784ded8d9a129c36984a91bd94e0636386cf0e7d4dfe39e82e8a35f030c02d812480a301448d7537d8a42134c9bdc8731299222e445814aa6f301341405377818604929bac18707950a867fc9300853f0a7c15080670aa947be313901d227a4b82265c5071f7a132a0edc1db0c1d0346068830e811b02348f7537384e60cd29b8c2f105ce1c5c7cd536fa68e1aa2895c505225511a60c38468a6db207c235536b8dfe0a029b4c7570eed13662ff86010841024e26c80930a314d9e080856ca6cb016c05453638d821b443e15361883a10940ea83caa6bf1c0402584cea6bb204c4088ce8a6b71f9c42053598f3a4d128eac69123a90c26184846aa6af1c0c1405355823216129a9c69509aa13ea9a8c3030705466e8cd82f0a69f123c873534d8f8e3a7a8cdd19b01554d2e5068a11004d4d2611780f90b114d1e2ff9172a68b1c0c3e253438b0a162426a85bca6831e9c3d48c7ca67f0a7482e533d84be0ff299dc0ff04654afe04f827705cd2ef623f847919392ebe95f8baf17794ce6005800d02494cde31785a71c514cd62908101045e4cce8b8856ca43b1fa426d8fd28a2718bc2d384d50a26146c022921c8d6711e40df90e71f461aca63dcc7b0f521e9c63a4c7b98f61eac688533184e60b9a997c4a70b8a183a941c6c70d9e1cf4941532d96ee1c9c5a140e981d203bc013532b86ea20ea0c5c3bd0396062a035c1cf00d54ca6132826108454c9e79f8f410a6a3d127b1cf691ec614d47b24baf88f22eba992c51b0a2a1bdc267532380b600fc05653218b8219dc4a349398c4219f425687a7011324e42794087810e000404451d5842647528dac1d123694c7e3f3931d83a2449a30ec2410486197430e531b8fce1f841e446a78c5e169c353531983b2090a98bc5ab0d4e17f430085830cd208f2919c67724652ebe23a847b175d494e16192528ffb10dc3fe50d98cfe4362909c1c3242542ee31290ba9c431854710448d890212328d3c671234d17de1f085f6a46f175c91b51518c4a45428e5c67523954c1634b9304a4230b6490853158e220c02914c71d245142b634290aca62718c486251898c324622136c25704d925d601b8974a353184c33891a8a5c3189c970505b877e416a988cfd3224a15dc987c71b0f2541de340907689f7170c27d530d9a461a444098e27042617c44a4457d8cda033c2be530b8fce3f8a984c40307fa1e743e15001848e0734102900101294c1e29092a0a60b171425386390fb6183a981cf5d1c7e14f47ab50eb894a12a487553018c4e1a0c8284e0989521b4c25386cd0b5638242c152ff8fb63692745c4a50dae1b1431685dd20a206b43e24825904a19b2704c1190f2216026fec90b1d3e0f447454ded8f2216224b4cded1c1225a477082c11bf94a5694a8336a5fb1a5c2e284a725e71f9c97951c189224702704cded1c123ba41578f0ca5f719c47a79200a5f308444cb52f78c56177297ac6390b8a129c3ef92f383a2183a978c1cd20693ede88d8fb721214bbe0ec8424a5db066c33d897aa5d743947ff52e98c724312973c47104e60ffa972d29d0eee1d4c41d52e391422674321882ca5c31a0c2ee445988e20c0c13e833488af11643288456a3631ccc8d849978c32265a96fc7110eb21b6a8fac6310fb647d2961c13925850e1e18f8386a5bb31a462f884b18c94b6e6af8d69108e35aa96cc7630db548460b29210a5af017c05452d5a4a21ca295ac7170541439e10990e69b530b746d44d75a56a1a5c3498d7525a735b44278d60a5a31c7415252cb8a1e02b26e3c717054936ae1089086991f1244647487f8dd221fa6d4c71700be0a926cfc74905f936763be8d4e9b331c741504d7780c60a7a6bac6970d2635d495a88551ac535d642492b49ae31d1c3b64415882a35c46bb8dc7055a0b146ba4d71882a0aa46ce8d9f05660b2c6cc92cb1ae135de15482ab057e0b046d592cb1aed35d615484151b524b2c6ba52cf80be0a8a966c05f053d0e6e7fd839aa597017c964c71705454b1e09a839ca58b04cc961c05301014b064288c2ea57f121c240847b174d123624a848d176104be1bc812ea57b015495852bb8e3a0a8a146c0550519359e426885710a6359a6eac6950d32030c0a78dd4a4a71b94384925304d54ae6384872aa56f015c1b392b0a56b1a5c34992b39a3a346c4238d12a5631c3414552af8d2a1a5c3ca52ad8ee61b6a955c0cd0f2d3a563df8e94a403184c9004dd580b6049a6e6c71d200504be34a8699019a018c0974415882a37546e382c31b3d369631c880a8bef0f747824415882a37341638d9c882b0afc1668da4882710542fb8412815f18d431c80aea55300bc7c352a780d2018c2c152a59fd21db28f4c7510e3a15e48f452a3806a3e1a357c6af0d6e1db243ec91710f923b621588eca0cb18cc1269064a543134c2c9856ca53f048c8495287807e053c943529d8ea21dda94dc50b0dee01142664e958c7206b482a8e950bc14a662ea8fbb211d452e379914a819706140658026a52f018c93c47fd8fa21c9c3fe5295861e031c19f4e958fbe07446fbc809040637be02286f70a16132a6f6cdef05860adc1678dec9bdf37bc16482b11bed37be74a8deea527002c00b81b2a5230ac415b8ee6a51f) (ReplayFast.packedGroup 6 0x344aa49d49318451bf637e8518830b061410f5493984e2144614548ba91632daa48c25f04c20b9aa47c0cd061d523665c948b90a232ca960cc271846212c960474584961d12a44c2f105d2017c15346b9a02a220c14686b9076521f637184ef010e21f425a536b90a221146b14ec5a6d60cea75ccecb1d7211547624201840a080402d80410195521e02194858df20a0275bc77d1d6d520e2e485c3036d3bbe33e80dd1dde48ba9bcc3fb26f15206029802b0266020aa3fc6df0e1613c4395547d827e37aaa3dd095203951e64a092799152088a8fbc05b01560034094457d8afa47da0ebd279252e075c12254778c4617d40f184f68bbf18b42ef54759ea63c141e88f60a8e71f7c89354718cf25172935c62d0d0e49ac82a546f8f964bdc3e24ef585864a8a772cee51dea0adc76e4e879d0e0f6c77b51d78aaa475a572cae51f1d433e3ea84189faf064c4cc45a18b423f5a2b7c5210b22040c2b790aba19e42aaa36c185036151ae2e1946aa6a7441c9a9946b8b8e1f2aa34c73b014e4cdaa0ac59f2829519e1d887e7061e1d7c41d5317822e4c5c12586590cba160c305823c8c931944324812d046d51960e682490485518e01586df0a7a518627784b4a13704c4a118d12a00308444cf4215a1360854800545f80be0b64151545d832a2662a2dc21308f208ca9a4c1bb0c164d22502ca0528b307443ef9328a8af4a6c2af54558fce47faa0cc42909414c8e39a873120b9481e0f98d23283146761c992069beb040469181f310821de48ce4bbd8f7618ac6fa4baf977a2eba98bc24b262d1ff631087fca46718549194761829e4c8a068c76101a1139e31184e6a53319ec94c527d804649f2971c68125c549de2ca9276935316344d4522d838648b28abc61522ad40ee30c903aa8a71f9c8f151298c3244a28ccd199108101de03b84f4a8a30fc4a27c79d0f9541b62fe906ca89b1eb466e4c5b820203fc62d544b88fe120c61d54498b16469aa23c07d21a1511694d8045099a1c044045443832e469aa20c64b128550fe8d882eca87b1c743c9543b86764dac19a5439a3620bc2a1bc30307420ceaa1ac3c108412086410882323623f243ee8808a83f1e34a0f46bd8d7a1ebaa19cd1d108e346a2c9c59319e550c62d28176a85f328421a8c08811b0e8c046542d8c564152a15c1f31a46040489ac235046617d489a4c6f87222a12216cc6f15ce10b457753ab81fe4eaaa14c391188948362e2920ca847508c679542783a21082a12c08f21e9508e2cf8a94a67b099499e542181223f02a0fc1190b4a507629285848b2f165c656541b80da080a20fc695083d131626285dca83304048ced19d0bea15c28f8c21323e1505e29285a12399505603d814aa82701b487a51a38a4204048d151f181fe47c20bac3a3021a05d2995d32b084950460ca85d4a81f004401181b0a81b14cc99045e3a0a6178c3148ff8a817418485f45938b26341237ec6fd099d30ce23f8c32a8132404464513d8bba44f4829540780fe1aca0c5c1a303154f861d093e0a80b42e4829540386ee46025dec487177950061db93d2a7ff19fc4cc53fd8416064c2f253fb84f60cd295ec2b525794fe624c8ec0a7ef348c71353f584ca098c23253f38f1a47329f8c7e71086109c284846ea7df247c86853ed80c60a929f5c6fd0df64142860c1c9092642d414290c0a7d3011c0d953e7a09642fa9f2c273060611c419b50498b4a4122393c7271811440e881845ca7c7016c01350d3a1a608a29f0c30306694f7e06e84ad13212e1e017826e96fb2e1c5bc84ad16f9062e10d818aa7bb111c2198bf8a7b7319c1c88aa8a7b302841d2820505e20b9c0e79222a7af026c0d481fca38b15348e246bd8d7a261a99ad33504654f561c8814aa78711c49e14c33890630ca4a5c94b11f942f65068a11217a4d2a8e0c21323814f4e2389242a7a30e345a151bf8b1a46fa9e7c2910fce10927eacfd514c145f6290917d0a814f3622485e4a17b087485e53cb89864c023b1c527061a1d8a9e4c48308fe30f2488c5dd1222414a8e9c1010a42474c11451a189a246829e3c303067125a64b48b42a78b15fc30753c18c2e1eac9e053c3860649929e0c20b133d2b96219843f08922b925f7c447087e2fba9dfc47f192d323e24a8c8ea77b12b488a53bb911e25029dccca1086e30229dbcca1085a31da9dac5212749445630b86770ba11fa63f49114a7670e4c61153b18fce210a27dc69703a21f9c27d84fd1f814ebe29084d30b1a041c2b651ad83a246b29cdc62f27354eb62c88fb2a7570e440a453a98202148433e8691042611e440982330bda22b42f88946a74f3dbc29e8e44a2ff12ac8bf53a58b2215b29d1c60510754e2679b83151e494076313901ca6834e249a08c88a74318bc26a85a70a29218e253886298df110c21c8c6ea73f0a44890503f8b3640fa9cec62724be47ba907c5a709aa18bc9079336a66b34d40a45331873e4cc22f6c6910a4204042c89335045e17b44a388aca737169c35248cd8b5623329ccc6f30e794e5e2909320a6630a44998539598be0e34611530988061bec9844c37890611fc61b539385220e8c1c0539185e60cd24a7c933129d448e29081f3129217b4891538f80924d5a8e8c6bf23a14e367788f4d07ae3a6a9c5c6c50dae1f129c4d3410f56356a9c3c2a709b6)) (q (ReplayFast.packedGroup 6 0x3284a618bab277e186c65986330416016403b8c391fce32a433f80dd0452474c44f8cad1a461e3411980f9242e161207dc0f90f1a52f203bcb59041634d406e950680b304c45ac8ca12986325c5d593bf0c3632cc1058059068203fc8f883911a6a22b445880db01ba228447d8933111a32a49ea85ad0b46329c656812b09a601c47358e6526ce0ca419083130c9a190473b8e571cbe116c17a904e80b32d6465094c3192e2eac9df861b1966082c4178a0f141601dc06d80dd01ae32a42d685a3194e32b426981012856516c44f88ad116223ec499857126ce1d2c326864108ba116c82782fd02fe233c4698861120201c40e3902300b101de65094c3192e2eac9df861b196632e45ac820b141e282c3408813245e227c4518d2311f250ac986891d0466389c22e8cad01821d3c07d85eb0bea071417e85a30b4e233c6548ca710c212bc03b4d35a67634d49d551d3841603742c891d2aa0f1a943428ca8a9af3e9465454c3903e328465c88531c0e32daa46d1f111e648ba30dcbab2a0e186aa45c06d04e64dc230dd48b18722d641058697141a2844a46883b0cb6203c333881f1036207465c8c9710a2123c65b92ff25d246c499187a3194e186ca6194d70e8247640dd86630c721c4aa61cb590cea22b469188a1133a256c114882d0d3e03543b285390b161574654548d8d36530ca468cb6a987283450892ff29ae478e38891e2a9171a6c5068a111972522c31c94c2aa37215465c55199972545e42a8ca0aa2b1ed43dd9040aa0f1f6ca838cb6aa270284101533b89064ceaa88c1152499543e42a8cb2aa1b18d4405550b8dee200aa84c847197114c6298882caa0f214465c55058cf64efca2e55038c121452a80cc9729ff382c65d54fd914253ee87c8cb8a9f3153494454f78af21e520bdc1cd02f54de63819378a8c31f6c4c68fd0a6db0994130841ca1571b8ca304fe184324db235bd0151fea3f8435b82588ac33cb478d83591ce10a2e2b0828a8adb1484855856ca9eb1bcc3bb46478d0e12ec2ab460b824620ec333866b0b12182c1224573916224cc457869109a6041c3238572a89f1f7c31c90df100e1bd4a2754f38396068c81a54f19a32214468d54ef8b72176c2dd40c5818a03daa76c47f08f23262a26d44d19d526263a48988a9d70994131846ea9d3073411e54e78fa2072424586210202084c11bd277046d31be6328391154d30ce6378c3897b3294c4298a4a974f2e945db83ab1755033e0678128973b2e745f287ad17ad2e763d487ab17b12e6e6198b9d174e11dc5cd4b9d88ea11f45ce53bf88f24efa979c69725e53e760e78f9c986711e46194b8798f6347c68787ad18f11406280806109bd1bbe3778b86a9cb09841318384a6834d046b48c870f5a3562987c60f1f864c3aa09c18d2825538e3119234a9c31f7c463514189a61a3431185c1032a19ec89481eb0f46225444d8943123e1f3c8a090d08c7f070c9098193112a225c4a188a10c9618fc113494591522512a6fc633049a46d2816c7410e7e1f7c81641ef886a01e40f754dd858a0ae476f51059d3644147b043db9ec20f6c74d54dba9b60f541ef8eeca9b73bc41ec8f4c813b0b843a0409181220274184c027043a0c228abc59b095a455aa6cc4d30b2a04047c954d79b4a1bd497454d583a2080c212808b0146475aa69c20b21e2430c9fbc5eb27ee227a861c67b218543be12390eea9a318e43ed81cd0d32092481086570cb6197430791b70afe08f2a67c2490d75533631c91e6851b00bc1468ff11f0d532e37592a2a993134c3129163128a1fe44379074a98f1f7c2105117a012445c02081b6a7230844917845d01aa4e42a62c7d12181530e42090c51c02202c3c586f520b953064098206935309cc8d882e88c931a4426981070c9226a2a5fcd830db552f62d1941c9fc70cec1fa833882f70924319817b28c923fe3ef8fe2840301a415141ed8c6243ea0bdc201047d04160e1843903d9036623c85210cfe082c34889490ca6251c44f88b511fe24bc114904f28b6389c22e91bf006603640bd81050836234643388d0a97718c43ed8802a23b10a4459911ca3df1a0c7de91eea9731ef4a5bc6f3100952d60ec909f847e427c12253f99d9a4fe4764498993120962a59c7db10814b6e1bc871720054b662e285c70cc2198c96c4f539cfa3b641f08ec89e0b1bdc26649678a6a13ac25a46bb8c661ab217ac3d702fe09744b388b711060ebc1d982f50d762162635cd6725b531860e886370fd10a3e14782a500ce183a138cfe904e1316662c8c6b18c2214c6294c6b90aa214462b4c5998d6318c42b8c5894ef14f453b43e387c63a2478283db1dd90f8e1f18e9707b23a9a1f1c3e307ae3d4a425c84b10a22ab2a58c17f033952be3cc83b2a95b1b9413746b988121ae2a55c8c911a60a2c00182fca95307648c094a78cd60912a52c487133148d62189234a947092c90d4235839208d2896c5b3225952861269020a0eb188c83a48638c6e218c01380910a29253e1088813129d527e02d9256a93b048c0ec87e7230210943c49002a2cf459c919549b832e459c8c451a383e6348c10591a2a2fb19fc80e9301031a12ac8be8222a62f16ac98b54998e024652a4bc6350c6216f2a4ac017003a04a293fc37f04561c74095927f0f2a1e4c1a286c120b9359e6b38d1d1096) (ReplayFast.packedGroup 6 0x89465480dd0cfe06f40048bab041601645798cb31e9e446a112ca8500122eac0de81c51962016457981bf0f462d642ed8ca70c4608940f5818d203a2084659891d249508965428009175606f40e28cb10f46176c5ac820b00b22bcc0df889520c2348c4af91e5045e446c65680f901fe32cc7e785a31872407426e915d04fd07165ac820b00b22bcc0df867b032a18640f58895112e418469188a10e5e257c8f28147211e436c88d8cad01aa32a42558cb30a4a1a142d18558837b2d640048bab0416016457981bf0f462a140de81c51962065430c81eb112a225c69188a1045e04dc0a341c5950a1e8c2c580d7224a32ca0decb590416016457981bf00f6050409d8ca7045e22b445081471962035c2ed8cb319520bd480e41478cf6065411240099942002465887a319721e9c65b81472a1d06ee3ed9018828f4c4c8104009837603e43d18b5900b22bcc54281c51966187c64b812301ae446c4af896519422474830888f186600240a480dd1951035e2cf859d261900262e587a316b201645798a0f141614bc2ed8821194e063403d814703d207ac06d80d70bea06f40e09477001213d437089170971325e02c8af31966187c3d18b59150a283c5058cad0b2e53bc88d895b12be25940f9891d20c2223c64b818d217a32a42ed8687194e01ec95084d321a250540a381e903d607c42918571059a1b84384872901b606f40e09208a17b01645798b5922362594447895d124a256c0f980dd0a4212bc9d29307028e12ac2688ca700da18a428a4c9780b22bcc5ac85972236257c830891d12ba24944ad81f3195a187c3d18821195212bc98384ab194e18a42f048218f46016457985db0d0e50b46538cb700f607c20e2c7a3260240740c684ab0d06189c0dd80f916b22a140e28223114a1dbc4468cad0246328461981490b161a920e2c7a3203a063498084ab03762d6402c8af3150a283450880dd1952176c653807b038a228c3b79061195a07a408e812128f631c421e8ca0838b1e8c5ac901d031a0714a7d8c96838b1e8c5ac901d031a32e434082270c9e328454286990d061e8c980901d043232e402c8af316b2037465485db194e4f2c027818d0c4e170c0dd8a0d1422214c65b81c5087a11146388bf5034e09cc9738821077e19b485e852700b6018ca1f41c5950a0164579807b01f207a444a889b03e622340e28123195a16548a741c5950a30e481f93d483771e8c0e281bb1052431c65b489d913a07a2863cca11243214c65c4829950a20a464b9301203a013c25586830c4e24843b78cad215a1a9472fd12b100924865ac93f3203920a680e818d260212ac3418b5900b22bcc5428a0d1422086472f822301ba32a42ed8829194e32b4311807b0b2a134c27a891b124221bc9b3915e9cbf0864650930109561a0c2e18699150a283450888a512521dbc65688291952397c81fc58b2249397e5ac80dd0cfe150428f866d103e397a777c05915e6134426a8ca70c4640fa414c6830b864f2ca5e841f1f9e1c6c7e4476f914a24a4451891d00b22bcc5ac84af1952176c653862300f616543b744af8cfe03749d641bb838a1e8c5ac805915e62a1465885c10cf6065465081bb0cb21a1465c8ca90f4e037465b8223113e228c452893b125248cc6538fab195a1a342c885210a8620a44a48211192e1a146548b5900b22bcc0ca80dd0446228c49d9233194e487c22290c717e906ee0e28cb119421e8c54284af037632da710c72527dd06ee318805915e618645ac81950d32283450886a50b1606ec2228807100a2fd430287d90e4a1cec39b91b1194e01ec7108ca90b46149c65690d1123622847ff8c970432208433641bb8c621a942c58b5900b22bcc0ca8eef19764efc653807b21c6459c64b8ca90b4632b40dd9140a77f18c43528b5900b22bcc0ca8fa50b4e32a465680dd0a42402c64b8223243f01645798b591146418483981bb8376457a805c68f0cf617041088fff102e487a777c05915e62d643ed91731006325c871807b00f2329c39d8bf4895f32c43d38cb8838b2a1465981c50c3632c42578c9716b201645798195235212ac33a861f0d3e257c83087a322be06ec83981eb00da01ec03c8ca717ea402c3f98cb6895f2d6402c8af3032a19d430f869f095e25720e2ccb3150a186c5ac805915e619d430f869f12be418448e895d11421e8c0e28c97277e3bbc65485db194e01ec0f88cb7285a4fce0c694fa83e307c40c681e903d61fd4a3b4eef96b20164579861f1dde32e29dfc05915e6187c5ac868719723bbc65441c59966457c30681c4a6cf06ec3008b5900b22bcc8289053095606340f5919700f64c3665485db194d07168b981c4a047348c8ec40599942016472fce5f197540864248cba8c37186c2cf8ca6842b18e410a46bb849a1aea732c8b50b82194a72fc849197134d604d8202905f03fc2c2464d8f7e177a30dc59d0b2e3eb46544585892e08ca257d4fd16b10bd60c6908e838b542465d405999420164a8d8cb281b31bd4389874080b3016403bc1cd0492408432e823e80b32d645078a0b1756186c6598ca12986325c02c8a8520ca09346548cb91026214c65b91391f8e486c2d58cb1194e32b42e080d880b32eaca618c970c3632cc3198b5900b2162c35286590d0a32e465480dd0b22166ca468cad194e4fcc61c405996b2)))) (q (q (q (ReplayFast.packedGroup 6 0x4caca2f5191835a08928c6c07b0c4206fc8c687f9232148260ec9472846f040411b51f7a4ee21cc32591e4a3cf10f40cb90bea0d7188c83551e38cf60654a5251e1928624dc9de51918202165426981bf232241d28ebc67d23a5473645688a121b1472e21c8008a34716ac35d51998cf64262803c67f01ba082c803863ca32b18840e492769117040c4455177a15a04aa8b3c86923ad022630a84ad0b1a134c04450d5886243528abc19500f648cc9dd91a4a26b0374a4651298416265a88dd12526021bdc282874091e7082c8e588f3046143863ef860ea02719e480950dda09607aa7cac8eb1f293a162158e84a1b701048bb50c789223f5a85ecfe904d922ae33a820b115642d2858c431038642ae7ff904b20e5425e01890aaa12b1efc0d85083803600940ee932ea06f18ac405502192be41d280cc7db0c6a4c8c4054f139e260b0c78450138c2a17527fed4dd1bf13fce3ed91e329653f3e7858e6306b23c8a7e2c57f0489132602784c89f53070c83a4f4f8d023f5a777c243048218343358e009c5b082c8784cbba1ba084447e88a7218532e633b9156996f01e48764cb38416425a658c67b28b932b633f91d29953064c7504ca788ea40da64bc7d5039211fc40b83ab210531c610581bf212d30e682592348bcb082c2f24c338d1a165403d94c8911701ec44590748ce719cc34f456f87221df42b74bf58c46134c31f4bab98aa317c5acc85518cd2bce2a6912a950b1fe43964a118dee4652507c70b05763fca506c375257500b60f2802d01091ae60bf86b885171c2c14543198b9e00dc18c897494170284233499590a6351a323c24b0c8d26468dd899292cb092c7e2495fa1621282498c39f0669248631785a7242e473248dc92f115a44d248bc6350fbe479a459c6f1096e478413645a18b4248ca442d0270cd60d123cdd0270cd64602323c1152631186e12a8253039a457a2cfc47f086226522cbc67b032a11e44cc45718fbe18e486f9013100d15ae23c84331166467a11bc1c90faa125411b455189a616542b841c5925e24c439788ef215e1752084c47f0916332206bc19521b501662a888850211002665c80d71972165c6508cb9038a32c42b5865b0d0a32a42cf902116b201645798195001246dc90d91390ef2329c2d59233195a168649b81f3237d167e5ac805915e60714658819519721a04004824b19422eaca8294a529fd15ae65c856b0b2f32dc4298ca08ad700248968ca7038a32c465c805915e62d6431886a90d4a092c2d88ca1175632a40df9471093640ea0e2ccb9001201645798b59038a1a0c89691251f8e329c2d8824b0c4632845d5884910a606fc1058cbb196e1f6c2b58c71087a425a2b5c6830c4e1efc980950b222512ee0c6822481af545c6594009941a2844542856b0b1600248928cb30c36167c2ce859701ae329c654852509aa505c25d86290dba1a1c32385a10a2a156437d87510e223ef402d80c30db64d2c84a879b03064d4a004c00916b201645798cb10cf6065430c85d5128222a448b8cb31972214442390f92a0232da48bccb900b22bcc30c800916b219ec0ca85d5127626844a088a90ad6162c5428643044620b406a80dd0eca32a43428fa50aba329c29285951959208633d94108ad732840e28b5900b22bcc5428821195203748638cb70c62245c6388193087a088c44f88a3114a22840f99061125224140f4806d00f601e46538bf50e764cdc6568521095e12ac28c84d1274a15ac09c8779094220d4a598cba922f431c65b8a8516b2208465480dd038a002402c8af3122e246c658861928f248e248dc1c5218e32dc31888210d0644943df905320a206bc72f49178c6201645798b59031a065465886830f7e414a44ec193111f43841114821994220844908cb6904307147d28ca7122e32c431390ad195a134c542805915e601ec3428ca116b220844148c71032607a444b88a11972212487c95009053188c3df822520a20634255889c9043245c65881c50d0a2ef431390ad195a170c4478a8500b22bcc7d28ca700f62084650869300122834508843d18e2231c3df82250fb21f6c3ee8829035e069c65d86db047246ec7e18c3923ee1df47164917950a016457981c51f4a329c03d8623194200245ac867b032a5044894893d128217d448f886f09ee07a43928449196e18c44058cb90fb64082447ca8500b22bcc0e28fa5194e01ec3118685194200245ac8fc70d5232c4318867b032a504465b8941089221bc0f44821838a0024542805915e62d645d5824f1ffa3f1c658476fa4824662370c1950c324a6217ac0dd0d06189c86c88a320c207ac0c691ef273a377a13fc859121a12e2112c7bf28590716a8c8cb2837b005407b400996b201645798a8500122eac0df820b037a07141128cb30cea446c4ad895d1a462284117813304510896542805915e6071403d8ca700da06f40048bab0f46535c5ac820b00b22bcc06e82251962065430c8991028e12ac44f93a1234632b2112cb5901ba19fc105805915e606fc980901d095606348cb908f115a22943b7822f125232b407c85410a3e3eaa0e2c1bd16b200245d5820b00b22bcc0df87a3150a07146588225195219fc06e827f26024074255818d232e423c456891b112e22943b7822f03d624a465680f90c4615047778ca70a3e3ea213fca8516b2) (ReplayFast.packedGroup 6 0x1bd447b853b0f9140461f98ba31b620afc6c6803907be36fca5688bd11ee36c479dcdbf19031fe424f845098eb2e8c6d882bf07be2fb25d1c7b31ae60fcc6c6803907be535c6d38a0d1b862e8c6df86e5058e52b438488c112a640c25d1ca0d04c2199433185c30c0e1c5c94d8da91c4a0ca490b8dbb25b21bd46dc82451b8a173c63a8ba3090e32023fbc5c300963c1457984e10fdb36f40a280868f670f7c2fd83f30c0e01b41018d8d03ca2baa1f9c3df0b8617243fb8d85006a06dc0da8041009e077c6b98dbb058a1bc413788bf10f64b146c483f31b761bc41ef8d85006a0b1413788bf122a535c6d382671b82518c6df8e2506710fce1ef85c3036a077c30385fb0b9206dc02082051ae60b140278dbb0de21fdc6c2803504de22fc43d8fef258a36242e183291b6204fc0408087000613ac0718dbd095a536a1efc3cf07ba0f7c1e88d8d1b8a36cc3d98dbf058e1fdc6c285c920220fcc6dd87ed1ae51fde02394828fdb530c6e087b31b7e13bc9ce47b38dea51aa1f9c5c30b9201041f981b68a771fac2274533897214cc29d87b30f62204c3f687f726f5039e2e185c90082502205ecdbd0b86038407380b7017a14f479d8d8929b7057c55054d78506181430384251b72103400453e3807e17142e480c327c550260fc81b2a56f170c2e493e88f031c3495b94090f0153267fc937920a1351630a85d099ff351467f54c38df651aaa5ec6bf0d821e4283fc61520fd2f765ee885517c9521e6b593f1909235a2714c637014e38a2882c42900111a5610593348af71a54301857b0cd935164ca8d448bef44142fb8e8907be3a9a5c2cb950f5a2e12643cc8718ee214c64453d98cce46029e6c26d1dc23dca9cec53d0079283616c8a0c9d5f061c0d94eab95460e4462f4ea99d5e3aa424c8eaaa3d708648f5490b818605542bc8063121549fe40f907a90fb00c443e4ee584c249fa01ec03d1dc94b1601592c4820b189408240898cee02224c7c623131d325e2148c96916700f445940d78c32035a8f7c62723dd259e3748966a6570554a7c51af829e46ba410c619104137b66f6821e9c13382410f4bbd8d0e2ef2875d0eb043d46d68da93d8a48f18949e651ed903e4fc2891c68d224545168f6935aa06f1f9c99544fb835a13ea79dc67722893c4e341939c991f121c6474f0d8fba1c5c6d24ee98d7e1b2c3ee8733206e1f2a448c49d11213b96378924704d9283602f8a0c9b9b0dfc6e64ee18dd63e1a76ec347017e367a262c68709893b6e76d8f3b1dca0acc15d8ee89db73b6c78982bf058e3c3276dcedd1db60b347704f3b85560ac479d547b84c6003401080cd0a394dfe37592a8a57f09dc95f937ea5570df4955547980120a14614510b8d86442aa3bcf970c1a210a9f2c39f27c9182e3c6860aa8eb1e34091876ea8e709cc9114e87820e120c119421f843e3a1c51651e18c2e170434684d323c1263e2ca898ea71718348b9524d8fa2070c4a143fba0a20fec2ee4a41894a004c01281b12716178230dc61b249924be10c91730c1a427a110d1bf125e249433f85210d1a12b42d093210442150250cc20b0465087e5168a4b043e28645208e0b14b5517e342824b1fa151768309234a8370634a0d4585820e1612a28c195246950fe2c589238a42248aa16c6752131504613982eaa31f091c0e6918ea3ab091c0e68fbe9d0f214c5294bd983b24f3a10fc21f17b228b251dc11529d128de1a281d9294d242e1bf812887b31efc2ed43d787ae242c1ea83d91d0d26ae25286d70d8a0ff4a3747cda9b651d2369c0a101461d0210fc21f145918f62c689228bdb4254510458f837e17b210fca530b1e27044ff869325ea00244ff941113d628ec31e8453004a008410f81c910261a4c1098453094a12a42e28a3713ae28d48f286810d0a22b436988a1133a48bc98980d50f461f342af463d9026084c346852113564c84456863c935719f49d48a3f094a4b84341818d294225ec4d549238cfa1704256861523aa248c49b853f10561742a08c58f1382256c52d8a419092294a51bc9af20ca28d2505c2471415256e0e693048b1f163c4ad89ff948a2154529495b83be18c49f7909512b628fc4eb94110011256e31893ef0ce7070c004458f93d6163c42a8673148923ce1c884a08ce7077c84a8a3f0b2e275a2c7c1df13de163c84a89dd0b2e29022c7c0b31a46256c23c81bf1476291c30f858f146e27742cb867511e629047eb818d044a27fa2c7c58f0ce5505690f89969c2301fc7085411886242aa90fc7a3262542562528013004a4b8484a9300a41b0e4421884a09bfb1efc6fe4ef78d3208649064e8b8d063a2a6fec62d243d0f5e4858dfd07a60f5c77b53f385c6521a9f7c7df277f1a640ec932ea77b1854878465f8cc6197c30753bb8e8e1bac3b58fe925514e963d39128a6cf2aac5f181011aa13ede33a8fb6a6a711e4674534b8c4a110c638530da5025212983cd6b2577214c6b6445f88be240446952a18e06514294cc14307392d3694c8c5e9693168c3554b47968e2d242568b4ca11706b4845529998ce211c634522385ce488c1784a0b839a282a7d7cfaf1f7a02a2260c4c10db53cee1568f3aa4970ea410346bd9042035c37686bca483076484f866b225d48e625584aea067070c1d590328fc71f8c1e18420a43f06b42f052178fce)) (q (ReplayFast.packedGroup 6 0x5f66c28db70006366c330865712f20cbc6dd855f1b8214f456740e58b86172402683f5036d03866d38055005602e46d8813f05960794040887501c203946d983d30d7103962e385c90c0a181c21283c881c302e46d882cb1b6e000c6cd83cf07d21ae46d940bd8006366c1968db68173000c6cd83211b6d021e1a792bc808b1bdc28a40039b6a000c6db40058ea21e4a001c003064e000c1f983df29ae369c30286070bf6361401a80051ae60b140228dbf295a22f445f88f710f6021c6c6820303ca4b146c483731b7202e41f68dc510121fd4228844f08fa2b8205ccdb90cc618143038db30842101c94b8af715b2121457740879b7e35cc30285fb07f20fac6e288090fea021c6c483731b66199433186050c0e36e4210846f080e326461d84771945021e2e185c929024b1427781df1b76013c0d94045800a35cc1628d85006a000c1f983df29ae369c2e186050c0e0b6c7128d8900a602dc02292c503be07946c683eb252610846e3404584ae21d443b88b904de1bbc35a8dc510b20fb41fc8db302fe3632002c00307e6535c6d382610cca198c33085c50b86172430286070bf6017c00282c71b7e1c5c712929b1b52034c6dd9217004e36e4122842100820fb41db8d8d1b8a173c0228807118501166dd8d850cc2170c32b8dc10abe14f46698d3909222f3a002c00329ae369c16c8a0d1b0a098433085c30cae363c0738d8d000a021c6df871725360ca496c8dbb0abe370437a853d008a3052043d4d71b4e000c5068dc305b200d41ef85c30dca52b438488bd1182224c4368953065237043a380870e521db4602844901ba0682002c00329ae369c6c7816d141a370c16c8d850b862a840028dbf010e0ca46e04087806a0f7ca5688c112a621b438486e50b861d1c39587290eda13843fa852f095a37148e78dba800b361433085c30cae4a6c1948dbb1b82157c53b40039b1e36c4001800501ce363401c816329ae369c01f805f057e0f7c2e182691182254c04380b91b7e0b7494d80ad1b760ccc287803d1b8214d46de40b9857e2a12043c0e71b1a00e41ef82bf04d222f447b94d71b4e017c01f816309c202b405582dd03be3cea002c0031b62099c2e18d73000a36fc178808709c213bc2788dbb238a36f2043c02f07be0afc13488bf10f6535c6d39253000e370c6e68d88800b35cc01782bf07be535c6d382610b8a172413488bf122a21ec00280071b12018c0618027008e363404381e50fd9021e2e285c904c2018c0618027008e363438b83331b821bac995890b1b764b6425b86f5008b173c6e2400780a604e404140059ae600bc1ef82bf04d222fc43d83f329ae369c2e184e1000a36341fc92b7008e37140ef8f051b7613ac6de83331b82001c6e1890b25863622003c82b277500166b9802f07be0afc13488bf10f6535c6d3871704c2181c2fd818d03ca080c3fb8dbb09d636f400281391b12242c6e183331b824b6437a93bb10563712002c4eb1b7a05ac2e285c30b9202045508053095a362452f824f14ba03d48dd8fd4800736c415f83f307be535c6d385c31b0a00d413488b7117e22e44418fef10f6236402280e11ae604fc04384e1000a36ec37b8f05098e013c2978d8d01c607940018080800b535c6d38717006a0f7c13488bf10f624547f788bd0dce224c45b888307e61bc400381e50102000c00280e3095a0672003c4eb09c235bc2df8d8d017a0fe41f58dc51b661e6400387b112ea1fac9cc8dc0800f139427685cd095a038c001800701720204a57822703c6102c4a24087827e520404380831b1207940028d8d07f20fac6e28db3295e1014218846306820e52070c7171b0a099c2e182dd253636ec19c86f30e821384287803d0a6e36f2022cd85006a0f7c6d882bf04d222f447b8dbf190236fc6d882bf07e6099c2e185c90c0618142fd81df008a35cc17881e51b1a0fe40d98dc51012013c3fa8dbb0a3213bc608404583be3614a6b8da704c2199433085c50b86172402f80e71b1a078407080e51b76011401380d302ae45e45508507028636f2072c0e71b1a1b946c2803507be0afc13488c112a622fc48a88bd0dce224c1f994d71b4e35bc2df85c3116625d425c84e109c613a46e0852f1b7a05bc550813501ba36240cf91e902fe05f46e18db308e21c241f68b7d16c21ca46e287a50a6503860738d8d03c2079c0ef86e5006a0f7c15f8269117223644608953117e3fbc45b888307e6535c6d38d6f0b7e06540c786b11b12055c07080451b76173c6e283ed1b6614ec6e1870924a61ca427184ad087211243f780e5075e0ecc1cb8871017220641a988fd08b914ee3028607084208aa070c03507be0afc13488bf1fde1ac46c494d71b4e017c13085c50b92009c8bc80b509c2038407292530286370c6de850723d236ec29e8dc087e70f7ca6b8da70b8618142fd83f31b1a1ecc6b9853b174636c415f8b3f1b7e2fac6e288090fea31fc0ca8b5297d70fcc6c680390a76363c5d18db1057e0f7c13394d71b4e1ecc6b98b3f1b7e52b445f89150dca31d40ef805f04c217142e185c917d600fc0b1802723361384076901126be12dc6dd5011832a2d425f5d4c306712cfe2e182dd17d6065459f453b8f6635cc1f98d8d00720f7ca6b8da70b8e170c5d18db1057e404416e929b1b522fac6dd84050de2173c1378dc5117a) (ReplayFast.packedGroup 6 0x10a423e832d0c222ccc5d9868103361eb45d3893e865b1804316862b0c4e0cb45dc885117690cb684f8c5883f311fc40f847900b2215464a847f103e11e45008a0310a647d4a7640bda25a093a02cc1f9017a016440f8473065a3b347aa8251087a27144e191f4865b07e405e8059103e11cc1e58479143a286c58091f5087a094476441f980b20cb405e881f076607e41e5847908fe25fc64d43b38c721f6c40d881f0cce198c34b8265078e4dd497a81d123ea4024101825302de055c8ac94d483f3207c2398ecd103e2e4405e8059076618e43ed832d08e6202c31c87db1036196c0fc825f0df2114498687cb2195114640d881d103e4c7c8d88a1d194e28520fcc63903be1f6c3f5881b103a196c34b84c7263e1144105851903f207d499791b104c2284c173838b223914663e6938d135610a450991b0898f1f3437a86390cc61a5c4f989f120ba0e543898bf903ea10a49c643b3903e11cc1d943df92f21c0ca3743cb817a2f8202cc0bd07962f8423c80588797207c1ef8ceb172211cc05e832d0a32206c32d8ecd0796131c1e38ca71979131e98f84c71ea90f2e5978251049e10f40c983cb0bc90f7e40f847307bd14665f283df887e3d521e5c623225a34c21c6c193248d0cb6633881f017a0f7c23983cb093e10f421f8429071a206c40e8f3d065a20e47668519197a2cbc9b0897f05a64dd477c83dd1d41146641c881b103a207c27182db0e6e1ccc9b08793142628548ef44e390163694318825088a327b44f78be5159246c46d243df890611dc5dd432d9e7a3dac1968f1505a63be41ee83d11d424dd47a843cb8796120c7aa43cb903e2eec23b8f54871b02f45c8881f08e60e345dd8b9f173211dc1d9438d8416319c1e5838d18510f2e1e58479223a0f7c21d843d098e27cc4f88bf9072a2b5a1efc4791ea90f2e40f8c491802120c1d9c43b1ea9081e1ac83611e3d02f640f84731036207433583b307be1f9c0ec8245040e1a6c228948f017a095408b815102ba087c19a84e31d8a003c1e58515884e141e6e6935a89c71f9c40d881d103e138a272c6ff24b9138e994842508420a649ba86db09b60cea05ec81f103a0f7c33581d9048a1144a4787e7265211cc40d865b09c6109421082990f3e4dd40078025235a1b6c26d84e5205602f416c833689cb1394316926b227913963e382750bed138e3f3881b103e198c34b84250842018c151879f26ea1afc2aa800f050218e48e885f688a3207c1ef81d90cd6206c12287e708a24d8226dc6ff0df617da203c1d9096d081e335881f08e62e441d983df040e101c0ec82450fce114421244c788762fbc616440783b2206c40f8c6304922b8c21e8193080e25f2103c20707be07643f383b31722207c239881b08ee338c1248b01087a064c2108407a6ea3a6a103c3df0cd6076412287e726520ecc5c8881f08e6206c40e865b098e101c10384e30f3e4dd40128ea10326066c5938b210496189c7e985dd20a6525426d924e89c7461c1ef420783b21f9c1248247154a0e442108a47103e338c3f39329101e0ea410388fb120a3ed41ca8d64898f0f7c33581d9048a1f9c1d98b91103e11cc4078321098e092498f8ce3154a309421d839309423cf4481837311f2492c21344c78cd60f7c0ec82451722207c239881b096e4dd47508193165512de3f3842708a30dfc9ad44078766207c2398c6304922b8c1f9c43d1ea90f8690985e920650f7e40f881b078e11cc02c83ad994e002202cc81f19cd00a62148f551cd23d3474d847d075a06c40148047008238fc70680b70266014c02c43b3903e11cc33590270766326c2148ec88767207c40d866b204e0f1c2398ec7075600221d7c8f912050e5640d881d0cc61a5c0e8863921be40648d887130ae10cbe0ec8244865b0d9c1ad8e6b291e3c9a194ce05057a3d0a193c2c91dbd0c860ec811504890c662d1852522da4442138c63920dd09be8b3842484af09348dc41e787563d320f1c6eb04e21db20f0c47d090231a20cfcd1d1a36211468c419d86aa0e620c7c84d27e105f64248b9281cf20ac3b540e59b460afc6e940e18cc2170c32b80511fee14142ae40bd85aa4b3a05cc6632745000e2e180031b3636dc05e80b927e64a6c196832f07ee0fd41f48dbb1b0a37046e28db51b1a36cc37683188173000c6cd85c70b8618142fd80b901c23714381880b0f9103860708dbb017a363c0738d8d0b9e1e8c05c8dbf0b8618142fd8db51012039205cc0bd1b6e02e46d88d8f01ce36340708dbb1b7e000c6cd85c30c0a17ec1fb8dc51b6a20242e782cd0fea09cc61040e587c21fd463f40e18006366c6db832d0b86000c6cd8ff7017a141c0288db70cc2195c197855c817b36d46db80031b3602f41968d84817b02f46b980031b3636dc0728d8d03ca17ec3038203017236c42e18603027e03840288ff70a3616bc53040e1817236c46b9813f01c202f46df80031b3636dc0728d8d03ca17ec30382030596180c6dd851910fa13bc29e8ae91b820f84a618dc481c302f46df8d730006366c6db80e51b1a07942fd8607040602e46d882cb0c0a0fdc6e288090fea09cc56a40bd9ae6000c6cd8db701ca36340f285fb0c0e080c05c8db10596097c33085c70b8a170c32b86f9017a361407082d70e2e2b4436d817d07ee37142e78dbb00a23fdc28287730ab9))) (q (q (ReplayFast.packedGroup 6 0x409c196847307b6136e21e8ec887b7214c563425d88f2214c57f41d58cd600a40c49027065a016440f84730cb606d412e81d50f8e3f4473e88550336065c55a425d87b60974561847915f109760c98e7c83ab1eb4753819b032e2ac423c8aae83130cb401487e7103e11cc40d881d0cd606240ea81d9048a4ca412e9209291e4d8421082990f3e4dd401291f520ba095426d815d02a20cea12ec1d500b2097425bc85510a6357a12ec32d0052016440f84731036196c12e8321080f189c48843218f8e4d047538853171e066c6ac425da6b6076433582450fce206c40e881f26ea06d425b931083ab00a40c4832d04a2093c12e87e700b2207c239881b03aa189c0da87c709ca14ca0eac32d049e094432d912d00524d6c0c4825d0fce016440f84730cc61a5c352817302d605bc2d5832123a21c6c30781d524ce141a190c21f25064d6c40d881d103e1e4c82e82910642101c38293010a0f139424e8f4889cb1ea45ce84792899101e272833e86434d147cd82ea84bb1f9c40d881d103e196c318931326c24d6c3528ee9052248620c4c32d00521f9c02c881f08e6206c32d825d0b961eb40da850703120ecc128824f080e065c0cd8ab68313207c40d805900521f9c196825d0b961eb4283865b0f3e005c0c4832104a2093c318865f26b61a948968575098f1c6c26f432180b209743d6879f0312003c00e881f103600a43f3832d0b96141c239866b1f42131ca5a83210c62197c9ad8377255615fc7d280f72875141e0da84730f8e14ca263c79f0312003c00e832d0052207c239881d061e131c0ae81512875131e40f84730a36095212ec32d0a0e1e7c014825d04ca207c40d9375004a062428a8fa10fce131a28ac7e71036207440f825107b640749708fd30e021b6c38d935a8a0f0974014881f07662d8c23c8b3887b72d8423c8b36876719ac0ec8515048909761968059103e11cc40d83db045a120c23c8251049e097440d881d103e196c2838193136e26e457c8adb0c4e0ecc80e4507903e196c42984070b8a2bfa203c6310d4a05cc29d43db9036207c283840707b609769ba825c87b70cb440f847307b6171621e8e9a84bb0cb412880290fce207c40d865b036a503c313825d212a47d212ec1b508e610840ea81b124ce01043d1825d087610fc21e8ad4880f00a440f8473103619ac0ec82450b8a092c28d840726ea4d6c1bb853a8a371f9c40d881f0cb614543cf9375292a146c318865f26b615d435245c58cd600a40ec8245065a207c239881b04aa057428a93750a77127474945158fce1452283c32d031a064c28383da8a371f9c40d881f26c21084801879f0d7e474400782810bed141e335802903b209143f3881f1036131e283936087b7206c40e881f0cb626cc55f8251158626d423b8627203a2af41d9c9110f76545492d432d80521f9c02c881f08e6206c32d832d07b60ecc263851b06a21f1c753853b0b8a214c5eb45c5849221544298d568a7721540cd853b0b7f214c59d453b8492214c5c545339d4e4d842fb8f61087610fc24c8f4905a630840cd8b448a37207c40d80290fce0f6c0e8932908e6207433186970c724bd49b0897f0406155436d851b0f76513a28dc51b1011131e40f881b0fce0f6c0e887a3098e18e440482030a374fcc2fb44c78f5a1ea440f881b0fce0f6c32d8351173a092442a8d568767207c40d80290fce0cb41ed80590cb608b423c83b306a2131c3d4944c8767207c40d87e707b6074499486630d2e18e497a91f526c225fc10182530aaa0ecc05092ce898f11e440f881b00521f9c1ed805908e6196c1a887c71d4e131c0cd851990a62d92263c81f10a633721edc1d107974dd4210432d8052016440f8473065a0f6c1e5848310a6311c98f8bff08763b221e5c02907b60cb41e5805887b7206c40f900926ea25fa1e5c66b204e207c263432d8cd600a4813881f08e6206c32d8479065a4dd480483510f8e2e7476c43518c5a2442196c97f005109767068f6106a21f149a286f51eae3bc47ad84ef059222ca0fcd1b112f100a640f847310360f1c1d6802882f7009400984a503624bda014c1f91036207c32d83cb04ba00a47e894b326261eec0bd82491736278c4f0904082f70f2c12e80292626002423e881f212a285ca59881f2a2a3112014c25d07960cb4004842903f2207c40d83c700b211cc331865b0d2e24440149051094a05ec93e926707b61f340c187050aaa41720bdc65b20a21294214881f07b63d8413087a902f62ee2014c65b10360f2c196891104ba00240fc881f078e0164239866b06a247443e293450dea00a4263c853177100a60148451839a092411f40298b9610a41ed8f571de200a400b800f24923e8415282a704960aa41b9919b09c222ca014c1b10052002c02082a5054e0dcc178425d88a20162014c4291e9a09740c685d90052128c7ab4451903e14621edcf4d08223c421e5c1f90796207c5db43cb801210a440f881b078e11cc335865b08a208fc0e681b507963f443e383db1e990f2e02c881f0796131a228c059103e114428cc85519bd131e42a8cd888a310a440f8473049206d41e58b6115f2064c74d43cb80b2207c6c08afc865b0024214881f10360f1c239832d08223d32196c6010cd60cb4122881f001210a423985ff108208ac788432d8cd6207c02c81f90012) (ReplayFast.packedGroup 6 0x3e1a2f6d1e71861175e315860e813b1be404e45cf8df20b8439f45cd89d600f22e2cc5518ce214c632456996b231522a1c21f0f2649543c7453382720d1c76e8ffb073114563e09052898716ac9aa4455a46e175c309861916490f7e98093cb097e16da1e3c81b103a410492d43b38c4e499a022c0450e850c9e215800883eb227c2f5902283ab002c8ba40598326110465b40258422244c8f8401383ea00940098059140a075465040598a8607d4012881f08e6171402c81cd103e206c20283c7075619aca598f51048a08ac787840d1e99016602c85c50a86004c7158bc485334de41ef41d58d2e07520c4c1891bf105ee1648eac804b150c0098b0b03ea1f6c28a80590b8a0844009865b13160094451893b231214ec6864025802614542e28059103e11cc299802503260c9c40d881d0cb608440fa817b0db61f6c22a8c9f098609441d981d905321092261c2111316227c691881b103a1b6c0c98681103e19ac333880f1b26365c73e902712924dd45e181bf045e4d3c6299041053a3b5c21385692692340a22ac0590a2a1714108898b114624ec8c48013103e11cc0128193064e206c40e865b03ea05ec36d87db0cce1a5c7db858b1a1a18ac405901909861c542c0859282f728940bd861f21e22882193c26504c6503c7478e9708aa3a82012c1f5103e11cc28a80590b8a0844009881b103a17340c9898b114624ec8c480250b9e17b419386db04be503c74b8e9b07a23a222e7c3cb03e90096132879f004a47d22e6c013161514ce0fa881f08e6145402c85c50026206c20283c70a860eac2e685cf0a6606d4583819b1d2d14ce32d86310fb6206c29989bb137a52cc7a8904109122b722e7c211032610ac4c588a311ca173c98945d98a42252c83845cd8b8a150c40f881b080a0f1c23985150026173428d8b088b9f1e8c7c845cd9d0a2c2a2a1c01318ed0d460cd8193160d0a86006915a84bb4d1415041f5802607d402c825d065b53c468a425d90a2344a0fac51500b21714009865b03ea18cc83e94a10d4a321c12e85ad0b46084440d881f0cc6196c34b8bc519e638ac9de80091a1a1f9c0e8835084bb1a043318cf9178a2a5471591d301ba0024682948d25e631543c685770edd07d6643881f0a2a01642e282110026196c0fa86a504ba16ac2d38b0b0b9a346212ec65b04ba3e94896801319f234142a18a9484bb196c40f801300b214542e2821103ea1a942c586a9101e09742d8824f1616064c4c588a320c224ec8c485cd152e33d46838d0f20d60cb40e1935b194517360c98681088643b4679807b152909762db824b16160844340898b113e228c8308cf904ba341c9a58bc084bb1a340c982110a4225242f8825d1a3107d6308862721e22c1c0da819303e9150e346881f08e6145402c85c504221a0440d880f0b22037486c8521113e2294891894912521de42a1882b26b637741e393451b42373c1e88dd086a3459c1a8937508451716009881f199116fe0c9807b111d14ee315853389c61eec40143b3903e11cc40e866b04a209540ec83b3296a09143cf8151291e0574007943a8a3710ac0f345198f1a248228ac01316dd141e0cb8b6a89cb110c0cb87ab1d3d0eb630083ad2145138e37b86f520a1130e335865b0c561fc4405871116690cb641c87791036199c331865b0d2e244419693eb0986157c06a925f044606c444f81831f4207cc30780f922a50f6e108867f2246227c848432d8cb649f4520883910361f1482e92670e36060c32f43278d9e47d2190d123113d0976221926e83eb1f1c2398b871d4d01660098d1a805319d44c1401380263224009802900b2004c4fd89fd23e901660098c86805321546414013903e11cc02c8029064e0c840fa801304ca1e7c0128f5523ea10f442a8b228027207c2398327064207d43ed825d002643fc19640138026097440f8473064e0c840fa87db07b606d4a07862b03f10f6e3ed881b103a196c1ed83e3271a1f2c21d843d0c56202c4df881b103a46c456943db84be1b6c1ed8ee907bd0f6e40290a30e2e108a009c81f08e60164193832103ea206c32d86c5004a004c25281b128de4c4c42a8a4487971f6c3189313075b1bd4405432d8fb6094427186f52625097640f8473005244147aa41f99fe6202a0fac7db1036207c33186970c7209741e381f903ea432c6d293050e261bd482e83ad142d07e640f881b04ba0f1c3ed881d0cb64ba46d286f528de1294196825f03f10cb6882938c864300a440f847310360c849ba8f511eaa0f541e88f6d268a3be2190c81f00b20c8402c8855065a00a440f84731036196c1e58ea107b613947b684070f8d0f6e5c5819316490f2e40f847300b200a4196850707b607643f3881b0795141e7c78f5489cb207432d87a30f5a20ac7b484e5224a4c0431393eb0a96499c32292e489cb06d45c28ca9163d0c86239881b0cb60c8226dc39519c90f6e5ef8b8f1e9e2ca2190c35106410e5687c922529810cb64298058864f00a440f84731d99097634b945903ab4bd41ca4189864e3c6a014c059103e11cc335865b00520cb40c4902703aa3f4412e885517b5097632d8fd1103e11e426d885515f5075602c866b0052062481381d5103e16fc23c851883ab0cb40ea818900b2207c1ed847910a6097421e8c710c3e3f1c67043db80b2207c33580290312)) (q (ReplayFast.packedGroup 6 0x48d48559061188a2a34483847d2852128243bc1950c32070c218923521564184624890721491ab631885a18fb607649f7932923e9126670581950c3218c43ed8ac30c162104700821f0f161e1432d86670d4a00240e18431246a435c85588970f46285c45094bb0a86088c37b93230de603542af85b6842f126408788770d5a0ec410b85971962120c6224217821e168410b8abc8d5b085c70586ac940f32c45f045a1842e382c2d04877842e065412a87db1c161ab43fb8e011082196c333881d0f161e349b6821f0a86406481e94b9075a16ec43b880508420dd437b93f90aae0fac54d8e808d5b00242cf81c3086242ac5db45a197b6165c66f421784aa1f6c8b988850012070c21890ab1562337a087c217021e382c318824b262e528c13c86ad1fa2162c32d91b70ef2168457e8b1916262cac58a8813044116867e8865b236e1de40ca8ac719ae33442d08cd4821f085c0878abf1646043e3ed9173021e21545528acb140e0022565c1c3086242ac5584aa5832a18643ed91731c02339c3358fff296a2826451945d0011043e0ca86190fb645cc5218cdf148a3ffc10888a3132e41843d19235001207649ad83450cd6206ca5a8245084a2014087871d05461cdc96f4a0783b24d6c1a2866b103a091421281172879130e08b9048842f130c10b863104f2281c5e8863104f22c542cb859f1c163242503c63104f22b0c1d88bd10c6209e458a85971962120c6204217842e17b4004859f0931085e10b85ed957a2f6a10bc3b1042e126655f8b22842f165c558821684f316c47f342178b2e06fc10581950cf6094424c82791ac2337ca388227090644844518c5f0522418410b8c2284f3165c2cf81bf0416065430c87db0cf6325465a8a07141251c48948227186e1e8c45188430f0a416c830904120e607ac222806d17e60e8c13c94388933082c0ca86190cf6172c0da8227113e228c69190611962126407885ec893306fc10581950cf6089c4519061074241cc24c8e7a8f0710f4872909089872a945628aa5157e2c8c318820b1c16130c57e89bf16562704a69881315d62b2458c85ab0d4a196c3c191b695933a1c447c88f1159130e5528e0b04161a4455f8b230cf6170456f8ac315fa2cac00488131f3222b444789471632147c3c684c28f071e243c1903d26252afe42a8b2a954b2a9455e8bdb157e2edc563c21128292b0e3ed88410f1a087c9b691f4957f2a9455e8bdb032a19ec1d88009038610c490f8e1e957b21545f04aa58b3e2a9455ac3b100112a962cb8aa5156321546734aaf8f1a130c33391b6954b082c33d8619032a165c113899711461e8c830893b217e48cc222931317f606ec6674217888a41ca090c2170242009a542c3392276100253bc10314c31a3431291310b2a134c44a81f324ea493252fc43d27f9291e8d290b321b12906224913108ea257a0bac1030aa10236139824d04ae028404693d7034603a40ba4a1d842208a205ec0bd2315286e09192611f5528561259510808b011439f4a139a1a35644298d5a8d4722140ec87e70b5a1a8c1a2935b0cd63f1432f4a05a50a0cda501c273236906f600581bc940316dc3524649892e19224fed14b25c927ee8fe922e837311040dc49f3a68616e2455c599115527c61dc925893df1f6c8fc49ed8f7a3fca4f1c6232459278621b90c0829b088c859814c938b1a64a2c92f50429270e12388848f3f029c3cf49bd97aa47c462e49bb8c72516497e863923f61fda4dcd44f084116262c4821e8ee720649f293d30eea1dcc90a40f581ea4fea4dbc3b118d526d60c9843d1d3903c60df848323b103ae07580f0936711c41818fe09357356c42a8d0c93074e2c7cb497d903e25124bac8132721252e2ca918c928b086434c91730afa3e9a32ac2490caa41f2496d435222d24ae9da91a11f65237e1fd88de91fb0cfc19a93eb26d1132e1fd87c109964dc21fdcff907f5237e94094c926ae178a0ffc633049207340ff460380f610f4496814c8af71a1420f40cf80ca180c336857b019d229e970854d2249141e21e938c86a30d442838ab28cb33c941ac8e6886ab3cc41aa8e5c81a7196432e80d28b03129c2548581043d21761de885c8cef19dc83f48998f464002447c68d272d21f61a68f068a3b46ec28e48778fbe428c21248758c721e8c83748718426440c8cf4859895a16648d4483996862b4c5fe8c291b56307a40cc78b0fca210a3cdc7db2a1912d63f381d9084a1e6c6e6824287ab1e54a5e920e809b0f540269067202e12d2026c04d07ab3b2476383d107aa0f4c76c8ead26f239f2404c6cb11bd12d67648ead07ba39f2026c04d1ea63fac00784b4809b01349ba86c305011ece61187b318511fde3ed87f580263802364c6bf0d92496a3f7c1cf28411fb68e68f8c8f931cbc41047b3908e30aa3d8c67f12f51e960ca889920e51e7e81581fd039a094a3b7c81f08dd1cae06e88a7125645a486c4715a2ce108a380d0d309411bbea768bad08ea2ee2373c393154d1b160da8eaf07fd111e5a0844716b51ae62fd8acb088a10bc57a457d8c0a15f235ac6051f86417a330d30120d24072322c24925e118467dd92328c0f0df402d857902b6033225ac3f126ad00de37480370969033606681288bf717ec5668acb15a917ee2fd8bf10872302a2fdc43115962fda2fbc6e50592) (q (ReplayFast.packedGroup 6 0x3e84497812326321ae467283cd1d71048e1d08254813301141d18255047e01141d1825506ee3bba022c1230132011412a801f048212d412a85cb08aa1ae467282431d7d048e04c801f02461be442d873f0fca2102091c04504aa007c04c93810246002c4c192410d72371c6728ea91d7e3b2c75982ab08ea2fda04cc04504aa007c04c825f05ae09dc091836b130609542e5845519ca090c7608ebf1d620fd41f48e7b1d7a06542048af486d71f9c97741238246492410f851c84873f540ca8a091ffd048e30581230c1a090a04cc04504aa0264a3b801f26b6339400f832f965242c4004423f9082183411f81b38cd620fa04cc04504aa221404c40ef8cae441a04cc01f008a09541208099255603bc11592490e224e6427086f3253a14bc15485cb1d524afc173803d03664a6c73f8195165103be00f80ee848309544c140ef8b9611541204099808a09547774045803e03bc02286f910b61cfc9ad87e50d72210c2954045803e03bc3a18045022e415c334832f01de007c02281170d860daa022c0ef003e026408a830526b6007c0778099022a0c14022836b8d7214aa022c84328ee17fc30487e502ae057c02243058e2249ec42d4099803e03bc04c94a90d720be4a54852a85f30dac4214099803e03bc88587430b96115433d871110b60be436087931f4224bc92083cd080206340d993e9013205dc2c58305209e3392182c8a112ba1a7c6af40ef803e292418280ef022e52a4361852b10ff00242188b28860b087c18286f301de4a2a42fc4711fc115f673190591e450c16182857d022a03bc344cfa7291e207441f457d81de043a295c01f03a7002459481c303a50c1613980ef060a210441f860d0cd608fc0a88338860b03bc9ad801f0b961154361824186720354120410f908220fc30694a681df007c524810f022e1c4400f80ef27321bcc7d6929c81df1c44087811704e61e3407786c30f2e00840068015022e51ec4c9852b03b205bc15382e683a72b2c8558ce081df043c00f85cb067203bc079868903a5090612088a320c20024a288b28848319ec18241d3822e15f4333866b20ae0904122938502d6074a2bec1170d2e380430686090afa090c334816b0b051b0e8b9836b8c1a457a087c711021e098413186d50f2604541c0410f8e22043c37987510a85043e139810e824f0864237410f803e1c4408787930d821cf4052881d068a172c093936305ce488c42f929308010c161118a1d032a2bfa093c21903ae0b9a087c21f0e221e1408a85431f421b0c37c86f5125e043c1bd830524b20b9a087c5cb27260f3420093e91fc5007e087836b0fee26b431c931307961edc4d7820b003e52cc43f90ad024e436444f8d23267627dc4fa91de90ff1f6c31c880b003e52cc38883cb043e1e4c36a8ff28d9f19ec2e582270452063406a94572055049e51a8a3323bd007e4d7820b26261edc3d183cb135a15cc31c867b0682382c561800908fe3e640e488ad11421cbc4ce90d90452279c8db880f003e42b44908cd51a823484438887f1059007e1e5820b1586002423f81c91f3222b445090d913ce1f6c405813113d60064367801f1466049c7d294e5073e1d024f5c21f0796082c561800908fe07247058f99115a228486c89e7236e196c352858b103a203c33d82291a46240c457891d11f61a443ed880b0e4a46c480c89eb0942285c2178c1b17fa303ca60840b8c2a102c93b49eb872604fc60d8c0f0c2a43424f3c77913de1e3451c8a3329b23e9451849af8fb618e440583cb0ae6279c4f58ff2935b18e43ed85e90796202c4d689af1fe5267e10590c303ea267a50bc5c121b212842178c191802304c856845b0c2a3074205927093df1e3410f90409383162c7f345e9849a51822b9c6390fb61a5c0e694d1299e41f432b860f081f13fc836436b821e0dac20785e90ae6094c2e589c10012402488b818712fd27064e085ec8bd3043c2f4840e938741044c2d05d236d15ce2b987f692b710a44c2457392b618e43ed8855100e15cc40549bb88ea26ea4dfc8551551103e207810e91c70d14004440f881e1fda309d4b3148629143ed878b0f0a184a44cc01306890f960cd87ad07c9184e81e90ca86d7043c1b588e3137e270c30985ed1382002442a8ab104e2226464449c38762002455e89c190aa4bb464449bf8c72282c8778247231e1a5c23989c31b2a0a7c75a856910aa51e24ddc47d188926162178bec91c7043c2f4c6390fb62154403880b14a615ce52789ec86d7043c2b98c8303360dac66f867b1ac2534c3d68bdb1416270c6118009087617a22b9c10f081f290c522863913dd0dae8778bdb06d6320c1d6d2ed15690dae4718c5f21de2f6c2418a43148a18e43ed867b214200247cc897b039222c4691818d11aa240c8538c230142544c8e389850942210c40394cd075a1de43db8d2723be18546a581070ae6103c1b54985871651ca471d18f17b6382c66f88e31906534c6b048e3a31e2f6c7058cdf08f2082c1a08a43148a18e43ed867b1ac2204c4dd8807101600243d187bd0f6e3e644389041115a20ec450872f133a4c8c114882d1a4e21fe43f8d448bd30eac4c2893f11c617ac2f48f94893309c43d18217841619ec11393f71be5043e0878217093227044df91f48933126412794608933065430c8e0b09321ab400481c30862) (ReplayFast.packedGroup 6 0x282c31c821523aa46ac363825f04c61b540ac87610eee0ce204ac5cb040a0254069824d0969034e22a8205012a259400f80d30982478c59544c1840a02544b2845517c1034e33d8b3117ce065430c810b191a034c0908c6c81a7082c9cf8c2f01a6089a085c20b0c32042a22ac205012a259400f845503a2419412690091f7e0634424867b17c6350c697820b096f379c91944b583a21f7c47f892c88ab2124102809512ca007c33d8b2d17c6065430c8cb10416089c24d93e6879342fc2228c2a81a7228c222940a812b08143188693003e170404a82790012034c12691a32942486c32b8d6d1a9e34b430a84d304ae2f8450a8a0b0f2a0a7c63394791d6d095e3ea868f1f1a04b60e4812c81a7095ca518b2b1a82034c69643ad9a8e2cc40698d3284af095c2408a071655095e598859f17cd071630c9450812b081400f867b1092002404a8c6903162f8c7cc897b0b3e348c0c68b2d1206095c8538c2a831700240f08c690c6209e46a18a571c1219ec98b824b2946354489c8d2f0a42162c0698b2d28ca282c10a80f91856322c4ad914f050a066c3d681c481a7070c218903a812b295c704867b142a2f8c10592ed1f3225ec2cf8c8b115a0634596818b1142093435d94a1045207f406a815b012a0c0c0694205803e01120e9c7df03a226e2022d2d310aa21246b1401f840a0f240228013225e4bb400f8205075a53b4639899e808b007c10283ad03a601142e587c708e62f7c12493411db10eb61e4804503a623841d6801f17bd0f26102801f190d081602283c903a619543f390a103a2007c33d808b040a1004119cc6f19ca2f7c1198d691a7e44d4632423388f208443198fe7215a162c62d8233115a22c4450888d209e506c0a5440183a21f9c04586330d2e4c7c1828421084a38049ad829d0cb6198c32f83750f1a1a948b385011f820fac79e849b1e6d081602283c903a21f9c0e984b5011718cc34b824d1f7e52848d182050cae196c045860f098e20ea1f7c4b71ad10f2600481d307920fbc2008455096a007c8038bde896b007c553445583a6115400f8d3e88ab007c37780450c663e948568aa719ca2f7c6958d4d04223e640e4861529b249dc3bc87cf1081100603b804487df074c022801f20ca09348d194a10d76486c32e858b07d22f7c6728d691a7e35344918d2a87d3093431981cd047a056c8d543c983a6002402288e1003e2f7c00f8045079219ec319881f04163e640e488ad114208a41f48d3f01ba2a9a1f4cfa5215a2a9c6958d4d0c2a38043e79276879b2a9c5ef8fa70416072423f87790f1a353465694d91a7e3e9469543c9808a238400f867b20ca09348d186bb2436162c5ef8d691a7e3534695869104163e6429084ad115a4c8449288270a7d0f16319824d14050eee30a93de87471dd495641d383a6007c6b4432f885e3ce217cc1a91a69074e00f84b6808b007c594804503a6004c897410ba3ce412c8614045808a074c00f83b102162f7a022c01f1ad2074c04c81d9032a1f9c00f8045068a4d6c335824505f20cbc21083a907750cbe0ca8e9d19ca11dc63242f986fe0daa022c2f903a6011404c81d9032a1f9c00f85cb25260dac197834526b6196c335881d0e3a09143c982a3273615e4154842122ba0ea41dc83eb07de3abc9f48f59009e0e8c1ddc49b09b50e8e7068e3f1de23d5c29b85cc865f074c1b582f903b21f9c305834526b63b94a5343058dce309a17cc1d3008a09de125888483a7007c2e581d3036a2b9413b8aed03362cbc2e587ad269909de00f81d30b9606d457281950b961f1c9a08e9e83a7007c59481d30012007c2cf8bde83a7007c0e9800921623392121d1731f4e1f947e6423f8d0a168c88841d3832a1864022801f1306092c4d98009154e31942189235072206ce23e895e8243120c658409983b24c2a022c099008a007c4db8b290bda042e2cb8ce48133011400f80091652167c5ee4045821602649ad8045047e09541d383772631011613b810b003e02649ad81d90fce4ca402286970b964f3c1b58421200a283438e83bb0772074c11f8255204e1c843328f9f025206cc2bc8517094a1304090423f8132074c085815d1109042e00f809926b61f9c2e5823f04ee042c1218a3682170764085842104aa0fa49fc427791320262085c1d9265209dc210900507720be40858117043e009a17cc1d9265209144c98669043e4efc82b863a847f08fc04c935b03a6090e6e6836a847f026411f824184aa221211fc09903b21f9c02281d30216045c10f87f5265210844f882f083a728dc04c41b38c764f1204cc01f047e06cc04c41238cf641cc70780d681330ec400f8099125e048a04cc81f107e026412a847127f1026642f86c322e6045c3f291c8808b0114009801f01320d1457281d281330ec400f80450132048e2e581b518b200245948c8708fa26d204cc045002620fc0228013003e02641b883771f42090409181d9206d048e5728ce5078a048c75c42419f42004c093861b21260f241d1910a81330114009801f068a172c0da8ae516520654748849d1d39011600f804501324d6c11f947705f2057412a40998132011400f81b3047e07641208743074e0c1408b926120ad090616d836a847f0cbc67241b3930609540ae86c281330264420860d0366427a04cc01f0132442c022837106ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb465f4205a1ca413a100d093019f033c30741819d56282c9ca412189025062060c20b0cf6089c45190610c32266424d90be812b108421283b905362642037c01f0cf60254102863100de04846738d6d1552084423d80c127b6319c1008b2b03022f848f88215115a42b445090d91a8106060e6824920fa533c32e858b047a03e40c0420199ce08444cb887703331e8c1da40c1812a0484554806f19ce007c6b6881708f6081431881991656030403b8be1040200243ef81d121be09c439287a3133e085c0c6820300da09a41548289115a516c8e080f91a9e3ec48568d2d19723502144c1d10fbe084445088fb21b2116c6a083a91f4a108c14e857084d33224595800903a20d0461482e50522108417183ed1dce3cdc1448f0a84031f547cc81c9200e35048568fa51a9e09a469640c18c62339c0cc8b2b0682293c52985cb07160e4c24f8c29065e03043ef81d10522108486f8271122e513c950879d0e6e405c1f68d2d05f20ee44d484cd238e3d5c2568307004e3504076833481832f846148ce71ada205c23d80091976322413980c0833308441e4412180de081404a801f033221241b482110c620f949ae867b155631a41c8820117c61a448f8840b115a00240e890df04e21e8c0904199803e01bc1028095080621241b4821126ba18c4555819900ee2f8c348840b0012074486f82710e4a1e8c10b818d040601b409088ad28b603e49b38fb1215a34bc65c8d42824319ec2e088a1133a251c86c882d0a3e350c3b28120881711e47cc81c9200e22b46918d4311f6240c8568fa5298212846a8840b1a5d09a630a92768333295c52d834126ba18c434985cb07160e4c24e849f18560cbc5f194d3191609cc06087df03a2437c1389427122e4cc4a22873307da34bc0478f571ba612b43078d43215a137a060c691042219ec2e080091f3225ec4388ef3115a06641348947116e03043a7922a865f0924197847327f1100e00f806f040a18c41f2c3691092084459683c99ffe265c45187a320c207141dad06f00110da64248ce8865f18c40e682490c8a41f48d594f3008219748dd823c85130a2422743198b16052a100c249039a519422880f90cba0824355858b0303119c81a806d031a052c859822682170e8c2ad855d097a4592037c205012a007c03781811ada042c64488e117c2121c9768455133d042e5548d6d11c22f84105848702164f6c633882f01fe22c446a8471040230a41d38319065e002218cc6310d261f7c0e883b708460a0c07a83690cc619942364201955223845f0820b1ada042c633882f116222342438631042a51a485682011a5908565548be118ce03fc6b68d4f0f2a04ac3be8e788403350406e859b2755042e243867b021600243ea81c91f1a22b445788a111de11c41818201185210bc20b83a908c908061058273073e0cd406a822883c31f7c98e41c18d0a0c620c5c27325ce42dc1fe4181803e0254102806f1092060464587ad11c22f8c10592ed133e430c004848311461f7c0e88c6911ca108498e83a9185610ec1f24181824618c433d88e102162f8c10580091f32401c23f88ad1162350c450888d04520354238818118d203fc8bb8e6a830311c41818fe7215a3e942c593671a5e4674615839f26e5048e4248aaa82431a14367410b83a223fa07ac60f0aaa080203ac47104e60c0c498406f840a18c404a801f0b9603d40378d6d16562aa40ca8075036a322421e810b17c2424c0ec80f9024230a403c839303d2225c44d88a1111a088c0a580dd0b163f9c6a041218fbe449c4da848518cd01d60ca867b1fca52945f0406f909219ec5968aab14b229540ca86190242322c3d69189087a43c44a0893b29361944474806f134201e403a83e7117e3b8441641218c32065433d8fe5076e2f8c1058121044e31a4451902520c20f2207ac453012a007c2e080f51ada2cac5288a4d00121a3c0ca861909021f540e281c30862435444a889720c2048c47589a51286228439789070dda105c86782830e1e06043219419106e0e2c9ed877926a106063cc86190d1e19ec2e086bd0f5e20544c3883711061d2c1da8181129903d61028095003e00244248b2d155636040e284311916418448380f503c223cc63440f5965a06540e288971142088c06e8d430d0a11c406a84310386048c25590d50f46167c5f186310b960c0c06980f50cce30ac2ac80790b16168c2d68d51228234ba07ac273073e100c07a86c480df21bc45482270446083c10680db10ce070403781ea830f11ec62440d3843248c204ac01f0b96025410a8205049a062c0699009030e06345f0849919cd034e1268e0901a62ebc25a8ecb185210bc00444b5849a18e476680a1049a11cc1d28a0329220232069d0650cf6170498b80d31ada1a3c6738c891a82353c004821108f6205c2ec4187849a1a4c0c340d3849a419470480d328c9061e98b81868317212400f8095042a08140c5824d20ca468c35d921b19d22f8c6a18d2f287e35420c5c8490b961a4c1269317030e0734a50818b0cba045411e4187839a18e43ef89c52012445c8ea85c9030e1c5222ac8750011085610a88491656081410a88490c6211542cb900b04f22f846a093170a42353a22ac095042a21246734215840a18c404a801f0cf609e46748b2d1a86165c30c8be30ba6528c2568d2e81a7) (ReplayFast.packedGroup 6 0x46049b689ee81bf428c12040958722317202cc181003e01641248fc71ab615cc0c14059803e11440c080df01fa0164233809502464f6c55482011656061c67394e11912064c21e8205094219fc4838d411f4a418491e8d2c8403119c6768c6d166211dca70847307e63232091d3db15522cac6b6818719ce08043df9301095640740c68009224a10c42c58123094235048cb890483d309fc889409588ce425434186310d322aa40f487df241202546b6820d165611cc673847b1c2601e4614420d8b863eba0f4c467155235b46738b2b03d2080600488ed191107a63df901d260206bc00491250862397c091d1250b161efc34186310bb642b46968d4f00f6134c4144059830203f400f845100b2119c06f812303d221242338681040253846348b2d19160e4423e420188ce33a20f4c849065e33a4596820d0f7e40740c690f911422414004920d18d1048e233812280b3060407e801f08a207a4233909501be08049048095041e21243408ce90422322c02c8c2a8403119c100820f90922cb2100c46701be21241008ce9041b322c0048193075611d41ca42018d021efc80e818d19d2084487c889f114622844759061120a002421881c308ea48d487684a120ea42bc0368079071634bc1418c2b0e76504204ac7df03b24ca43df8095035e40720f4c46708a2048a07ec01f01fa356a0c1c8491ab903f6424801f147e007c0c08d5d147a47d206fc20d0d0641f410680df01fa060c1f090950d06170c318869903d21f7c0ec93290402531c93487bb1f92155421241e98d0618c45548b2b03d24e6c9ed9125215a32246a08d2d0b16064c06e860283d32cac55493db03d23e9420987d5090232240c98121097a367463341e9a7b600248928d2d18ce353c21881c30b16222a0c1c69904320f840f4929f24121f7c0ec9329212603e45548fd309a2046c84a86830b8618c422784b7041e460c3f48fc90cda0c0c296846f03061b441e08299237a497c19c838b224a162c6a0856d1a9d113e34c81e9253e1f7c0ec85c30c623e9413741e987c22aa45958683089e00242408431038632246a0819301ba088c44f88a3114207cc8308905242607a483a84a10bce04e469693b52736353a227c63100121a3c3ea8fa5215a32246968bf51a9d104e6558c3d0ade32ba1f0c7bf260240740d7909504321a648928e5f149e1a0c2e18bbd0a2e231a1ecd4951f4109fe2718804841f1a0c3188a00841b356c07ec84901bf382c06f82491f8e357206fce0b165a0f641f08e0b1ada425434091250b161a0c10c8e0b0d3203f46a180dd01be322c0c9843d0446228c45288e520c224a40f4807900f634bc9cd8d5122fa12bc3d188b307cd037e06e858b1c163f943df8009203a4c048be81c3031a12ac6a8916b0b4e225c06f40fd94ae296452a91250b161a0c2e186310a5e2ef47d28517215a34bc6a8807b0c46134c4638c8b032610f40f490ed112a225c44d864f041e08340f988a1123e453c11184f509ee03f406d86e304fd037e8358d2e80e7188c892858b03261a0c91692350c7e083c106889711361f3c3eb87d31142247c29d82230cc2037c3d192e30ed21d9c29e895100e613d20c1c683230642542e182191c1618c434c901d076649a40c1846f143613344118fc920be1c4c26b85550e450f867058aaa87b3382c6ae43af9cd20d9c7af420184321a6410042418f7e14aa0c0c4db089e011422881810fb60f6412080091562232c42a8455157d06062288181075e1f6c0e684bb0026238a1ecc1cd09761fda1d7c241001106063ed862b0b86114434c83d9039a183c25d847307c206041d78ce318c6321423a83ab08525064481890511d623e4450841320e2115c142864306b60d64612818d0f3e3d7c2bf8e68875f1f6c25d8cdf102611d46419419075e41c225dc62b0f7e06b429f8dfc87c3184c3fb43d98b2e11442cf8eab0976338c593821108ea10c40e184a11206241448388eb1142418486c83e120ea34f464283d91a5112ee3408cdf164626ec108881308621c0425080dd1206241469d88f9114241c482784bb1905167e3ed860b043e3804521865b0a760f1a2cbc451154514fe8c88df6889f007c22742018fbe0802295d191035a37f48158def100914762e18bbd0d0e3f24a5f45178fba417c7e48d8289b7382c02244cd8d6a3f2c38d860e88a312d4242801f1ab62124228448584963f1a0c3c485030d131e32e82092809130631585c30fbe183c48b90c909bd12f64818905134a2284321883688a312d41258fc708a112de2e193eb0ea9114600f8451096a357412593171c161ab4a518fc729a234dc0048b1d08621f6c7e8865b10761de43378fc71b22356c6928d4919b646fc3468521129d12d625a804487c311d41f044b5803e119c22744999a7621546a0447d88ee1e0a236c583043d114600f945f008a1144233c8cb0fed11567428c8888a3517c227c9ab1aa9105e1308263070102560ec87df01290f9633d84b680df12ac1f2401f803e01bc9f8401f80de007c6b5440ba672133a201c59b22ad0436238810c87cb147c2ab427b841608445dc4111893e3d52086c111021a03a413d93e081830654060418b88e2062a1e4c615288d0eb606e8268865f0cbc64e8477187d0da60998e3e865f11f423a8c4a84d3184411142179eee3bf41588f18842b)) (q (ReplayFast.packedGroup 6 0x116412e93c685ef3f1c89285b1034e093a0ebc3eb07da407208fc2190d06170c40f8c6f083e075c1ec80651f1e3e248f5812706263ce478484111e65019634986830b86086440f866d0a4e14a4a758ef70c4e047c8a1802722be01947e9928f03c71f049e541a784321a0c40f8ef729d6238410c86830c4e170c349881f03b619b408f8529228646f40d381e2840b03c400441e3877a44ca0edcf89035f0c0c3b740f1803e0134509807301e2013417b8204823f06bc262411ba126047c08d929f043e08640ec87e7103e4ec440c91ed2806076c1be83c107860e8c0f181b0840b081403986270b861a4c0268fc704f23e94856824f290e0c1e0e887e704dd076e2e186dd098a137c0ed40eb81d605da102c07301e2081402682f7a90e0a6e31386830d4a191c0ec87e705360d149df93290026022c3e083de85371f9c3054205809a01cc07882051f8e093c11987e71c0210040094233809a521a106c9051212228439584f90445081603986830c4e1a94a5085ab043e01345948a4900e603c45ef86830c4e521c3f383b11c02022c67280130a2a11e40c6820c81e3013400f8a1300e603c4026820481e301346b480f100e6189c0268681290e3f1c13c83b1049e2a9c0e8823281e301346328073009a03c4102c1d9290e1f9c1a2935b0cd62074988824481e3013469f804d01e231bc1028289809a2a9a078c0730d06189c0268bdf0d4a44b4a50858b0b5634ac5948d4d09a603c408385212665090613c824e841b34fc9ff8bde840b01345ef848304030134039903f18ca34fc5ef80ff01ba1a520bac77d02e9078e92f928106710646290820482431a0440990f9245e530422e818d01aa0ea413982f31509025625384a90b11022e1e3907a80e701341f7405988fe4472026c4b50c621a4c02c808b0b8601cc3ef82410242074402680950322212463387df03a2082ca6f8aa9267622b445090d91a82401410040958d2608340e882410fbe170c3188c691ada1a0404a819181ea109204ac20b29be2aac99d80ff115a22c489288a1111a162c113941327a9013625a808b00e604840f187b50f463a5402c824104160c642438849191202542398ce7102e0c1c614804d08760934554839309420a2448240959d2a32243ef81d11fa61a4c97a94590c624c74212842118520a7414d8095075210ec0c882f71a82063433f88e6863308343d18e950482082c3ef86311ada322c34081d11fa64c74212842118560a6c04a83a908760bdc0c688e685ef1a0c97082f70405025634185c30d26433404a9166860f07443ef8631284e405c87a9425235a08048f742f79f7a13f405641918c621a4c0c841e380e609c4090c059096a022c03982410d0604843df81e3060e1fdc64582f703262cb20f1c48710922cac64481e314bd0c1e56181210f7e09043418b2d1ada322c0df843d1966188c05e8d2e85ef2cb46b68c690d02120c4cc424197c20bdc106824085ef2f8417b87bf04822e9456287df0d063f4400991250762093c41d858b0b562edc2d8877917a6204c1ed8bd085ef4c4c120c84917c5083634992f528b247d2100c6310d2642b426041918a3a061c10e41218fbe18c480e9301009e3f1c8928803049e16c48954073896a022c341805900e6193410080091f32348c481819114a608341208c89024235b2120c2f70726293c341864d05ee44942c58f99116224cc10586310d2632246b68c29192e1fb46738d41215a3e946a78d2d0202453c320897b031a40748e384c50f6a090217bc68329422aa2106c00908fe082c341864d0fb6004c989883b29423224527951527b644720c8c00908fe082c341864d0c621a4c1068849031a4b8480e84a50f6a064452b8c8b1c56447467494a11556401c1c98d43185613148e382419dd2087428e420f8d065282100c20103231a0c32687f6812b09344664073896a022c02c8073012a1a0c0048f99115e41843fb81911656322490981e38c4602f4696419188fe21245968f4f1915060e6968f99115e4184a7187b1162d01ce25a808b0d0618c402c809517c200245628ba513ca27a47e89125017a093c5e682790b562f445e9868d09a601ca04ac08b096a01643df901d035e4c043188fc7224a093c13c8e5e811712d43188059003e083c3ef819103a22f540c18ac30762022c66d8aa11ab602543408c5d137a03fca468025116203740c6888d1a6e080c7f3806d063106465ea820b0fbe18c458e818315860c1c1d88cdb048202cc7eb8999115a348c1ca88a111f6267448193131016356c3d1822901aa06444098c5d08ba20b417982f70eca09fc1c584a1088a079460f83a504e60b94550824f1bd243640f1427f86760fdc19c424188f2120c621420f896a016400f820f03062f543ed85e9154236941e580090c62401c69b90ad043e28f47f9420f896a18c402c801f041e060c120832f060e09fc1cacb1d032631f20c1c1831ab50cbe00493130f7a0904318830704163e644568d231142240c11480d5163a10c4250838b0c621a4c3ed90830fb618c440594611c023fcc127881d04be098c13c94f506710c1e337867f0d521a948748d3684ff25ec4cc8af0848311e423f8e0b1925083e02c801f17a90836340897a840b16348a740df8f7e037a100cbe310922f820c3c1ab09890606232923f08d5048e183838481fb) (ReplayFast.packedGroup 6 0x16413d800f10a604c40e793db0182003c429820b0cf606cc0e28ce718ce2cac8f880ff004a18cc45688b1031a228444690f521b201b46a089c127a90716007885319ce15ac00441b3801e214c105867b0c2e066c02683b1279206cc6438c6700124cec3e8843300e622b41d4818a8367082c00793dd1852319ca62800883171cbc0c5405984f6003c0e7885303662f84007885300ee071467380591656112485890e3001201e45ec8838838b066c02689b3190d06ce007885317c2003c429813127b601dc0d9800f10a62cac6338ce708ee112497541b3801e214c1d8800911c2003c2198b2b18ce06cc0e241cfa576003a0cdc0590336073c133419b809a01640cd828d079e1f1c144824911c211cc76c428d879e4d02144c00f10a62f8213fc1b5269909ee02c8267809a284a0cdc00f087e01640268a130c2e19ec0cd87ab1dd624fc1d48267079e06d43e383d681333a1c08380991161091e86d91ee8483189c341925f01ee0a84789423398de3462110c2af051908764118762841b1b7c6b84205808a4aca101c2bd28fd08061238a3a824f207c09341f1805e17da01bc53d006d079e1f8935881af19ec06b41dd8062259a0edc6e51de9073e9e0800e830f18b40c341af80962bca0d3c857001d01363f5804c832314bc17a41838c4207c2048d3f50121057e2c6822080b301647e34121801e00245f08d2d1a9e1f448ca8f98823f353c6568d408237510444a40cf8ace0d9c3c0409992660642032c8a3044501660078059019e003c7ee805980ca0924126800f0fd63a2c341862701b6293c5548be100b2177c3e08099001211fc7cc8d231206046c93f8ce7200e35047d290ad1a5a539c6a7411b801e002421980f1a7b6128204cd1250b1606b497084ab0d06177c3e0824917c209345548a4f0fd63a2c31385c325e607441d884fb225e134467391b31a5a417423c806d0c42487427a8d4f2856246202cc0650492036c5f0820b049a2aa4527800f0fd63a2c34186270026322421f912f00121f4402c847f1f32072403988f1200e0e2c9ed8393115e0ea46738d41185223bc0d7927f030e106410e93cb09c61c0c141808f05d501960078099001e047c03280f102621a0c313800f0fd6112431280db14a6293c67382110236350433f80dd02be0024090847503ba1c040c693db0a2a022a0afc06501b6339c10880f10236350406e867f001e1124098824f02be1c0423b829b18cd057e098824f05364f6a08dc06501b6339c5278a5301e204c400787eb0236002409081e31f4a022c69693db148104860048ce7191211cc7c4851a823703c4098824f0d464492078c00f023e003c08d800f0c4a112403280f10d06189c12780db17c2339c10586b3016611e41c6806d115e1794644891d031a449405e92e10b1616ac0b983fb1a5a12ac6a784d309e6501c39282f11851047e4298b2a81e3003c078811b8496214c55440f18c4e0902032c065001e026604c80cf909a35b204ccfdd001d0196341800f0fd603c412780cf12fa026410c881f0d06170c032841f034e0f62067c0f1049e1a0c00787eb12fa093c40f82190d261a0c2e1866d083e149c06781db07b20ecc8e887931f4d033e40f821929d61a0c31386930b86424c3f3811b03b2033a078c24b156a03c400f80db16561a0c313800f224a44b45298be11a82293c696858b0b56082c23f8f991a9e491c4588521031a24cc8a78515020e49fc63340f1803e036c59580db0d06003c3f58c87225a064c0c18be081b7214c007401f8c4e09e2007c00f003e013450940738392418c7cc400f823e013407880731f8e003c12486ef04f609340ef91250b161a0c313801f19ca00245538bdf1f32401c4568d231a7e228447d899d120642b40af8c870bbe06b497088a70a960484250842f039e04ac62d8e6b266a39dc72683f707da036c72b8e672962407ca6541cf809a03c40048f991a46240c250842f02be321c03990071a7e3e940e78813184e21c4179839f04fd073e02680f100123e64458888d1aa630b4080814b073e522a090c04d19ca0e2c18281211ad1057e7158d68801f01cc0078131009a047c892858b0d06189c078948719ca00241088475039e292443f82011a7e43640af88a318de4184525808b03ce1f0425f930084032924a4386271f4a42b40f1821f011604c463784a1120e41840f3cb291f5234aa0eecc39209d003e026811f00e63f1c89286830c4e170c078869319ca0024553824b0b6216cc0b9923b17be389c45688a1039e0fec69f867f209e0634970901d227a132c005800f0e8607744128edb184d073e2398f891f1e079c643415f81ba19fc10684a0823f08cc0af82050262207c03980f1009a047c470804d00e63a2c09880f118de00245ef820b28963e6402c88b1190e223410081ad25c244942c586830c4e170c34990ad030e151462d866d029601b41018471039e4cf410e411f903e3f1c341824f128a047c004415f840a04c40788073009a057c47083cd001109760f18c86840b08140398fc7049a0a22102c04d00e603c412e91251f8e1a0c17b897d049e02f45ef85ab040a3e64458893318ca34fc6a693af1a550bde7e391250b622a1c08f824e84bb3f1c0af824d154d057e7d3878d043e45cc3f08fc7224a1a0c31382f712fa093c05e817302be05ac20b927f27d6))) (q (q (ReplayFast.packedGroup 6 0x5262073cf450dd622e44ab8ee101ce00e44068e9283430cfc00380811c0a00fc7a28f470e8e3b9c19b80c702ce03dc375852f0a9a1db485e8f3e833b4fe45b74111807e2812043c59d1a25020e27483b281032dbc24e8110805b00fc0b380f6800f001c0168080808f398ca0e8394805b00b4003833f008e3dec0a280f314dd011e19f8007005a14bc0798a6f028a3bf40238f78805b00b400380819e8e14bc7738f45008f1d1c022c6eb254a4dfa01ecf811e063dd4277803c805b001c19f854d0a5e00b47c18f031eea4dfc45c88d901023c7c02283e91ce90116003833f01e60cdc1bc8390805b00b47808efb0e8e1ba43b6886d11ba224477c402d805e4f3446088b910da23644488f690dd635c2003c00700da0bc45a14007867e011c0038055067e0cdc17980451e823b9c7a28f4726fe4eec45f882b122a21ec7a481dd1e7e284440684e11d2600b49c4404580aa01147c18f7b1e060514017937f117e245443d81dd01063dd42708a10808b021c1a788c5202a22e446b8399028a3bf49bf8f78800f0cfc0238337000e3b9c7a28f0b005e3d1c7a080c726fe4eec45e88bf105623dc48a887b1e92077437a8f3f00962844267880d09c2449474980451cc6014c09d8082808b0de4231840528ce3cdc022936b07ba1132003c33f008e06840ce8f83000e3c0a0cec33f008e0d4c0ce800714223de4739858707290e5e0a281391cdd001e19f802f033a1bac9bf8a11117e138443d80071cd239bc24f8145226d068619f804703423e0c7bd8f030dd6051401783de8697054475a41a1867e2d0c0368337018e0b9c1bc846328ce2e4c1a981a106963d721a9cef10697127c5b741a1a77603364248b6e808f011c02a81af019a3b9c7a3802f279a22dc80a92b106ca3cf2066c0cd1f063c04043802f1fe24f32066c0cd1df63c0c37487470e1a021c1a788c5119240544ab890111ae1dac3bf8849072d033601793cd116e22e480a88d9010e02067b5849d06960e5a023c0cd035e0cdc0638081035e031c01793cd117a22fc460889310f621b40ce8f3f1cc63d147a38f370de2014c3a383e10eda03dc0238e9307ba079401684ad034106761ed83e907e5033619b80cd1dce3c0c76f83791de2127c62a83531df103360d7802f279a22e446c80cd1e1604be0ce8f1e819b06bc01793cd118221b40aa8337018e1c5c097837900c6118c066812528ce15dc0ec83911e7e372437880e70dea08142d3873d292e43821c8ca6f169e0e445b743f39cda398c73a8e6b04da118444840e79e8a3d1c7a4874701cd06764488f1481033b9c77d8f031de2395409c8031033a014c46d8879010207947448ead008e05ac07b43e1826205ac72883e11d810fa609c83e087b700bc7b98f571e7e39b4375849f07b50f8613688b911b21bc4017819d07bf44dc24f8f5e87b704e489b43d986e20cbca7b871922e50f5e16e92da879b143c1d643c78e3a1d741bd9295054e0ec43c843b980be0b741dc43c1881a2a0a1dec5051ff10ee601f816725950ece29a803c833b04e40ce43ad8e220b8c87b43958ace2dfa1c6c4ad17050ce65378b7700f62ada197c57923910c6655193b31a250c4e01f9364860f1d7ca47430594ba2c0c03e8acc820f0c14536810714cd0c1607f810116950bde3ed949713f90bd617b82f526a6347217bcbc517c611ec5db42f5890e1244664429b87ee0fd42f1428d801e19fc3408cfc825b01ec311891d20c204b2037c5c101ae01bc3294289998a332c3d38ccc84f7003c53980dd177d099e0d8946d08d1085601f919a83ff105407a41cf9e1a15c20e2ccad1a0106ce67984ad19f1069e4899148834751f471a419b833629d403f8a90833701ec03c8c02831708e47d541859a0a1df462a412da2aa41aa090c1950759046e0e187d52426046c91640db90ae036a089c7a30f4e177c50940eb8a4a169408980ea823f061433641159e5a3d9c1ab8f1a81e3068c1dc9132804b38140998e62801f069c012800f01b7214c6b040c1a29a13240ff4099832a0f92012c00f109a1a4c007827b0b82185c06d80250c6603043488d6d01320934a5086572346486c6a78d2d060e134c00487d1025a3e62060c0db01322f840128073a9421aec32e83e8804b036c13d80c101b62f8404c8025009b092c08a861c804b036c0398025009a09dc5f0404d809a036c13d800919ce42c45954025809a036c012827b001e298c5478a7f08923ffc23b88a1120a03c2039c04d01b6009413d800f155a2f9c5988ced049606547ff88a31276528c8c98d3324662652026c19b009a047c039809929424f0c6434099804a036c554407381b6047c090820b00e641941268c671a82468c90d8d4f013234b2039c00f004a036c08f81211ada082c13d867b0c2e066c5408a7f2142120c54487d108663e6403990c1115a0ea40c58a7a8243036c08f88e117c1047e06d827b023e03060608b2a823f036c012811f17c20164554411f81b600945568be712ca036c012827b155a2f9c12594a32326085202cc24b1305009613d800f00b208b442980c1004a073c0d9811f07262cac6148633263e00248038d41215a3e94090411f801e214c3498ce7165615ac31980090fce0744700935b084a198c3c691671f4a047a0d9c00f033601348b983b1190e00243e7843308fe01cc1d493d2804b) (ReplayFast.packedGroup 6 0xaa416b80531e6e3c2c7e78259169e233c3c3900f0db6417c1438401100e10249508f3480970fd40268f450106001c19b833f1dce1bac02590eb08c23d0c1ef87eb0c623f9c856854d0a123cfc78592910e164b5413644619f4a1d7438881510c6242b48fa878e82a33e6c7a4882b172a1fcc79b404b867e0cdc06380070eba0fd40268f45010605f40258f43172220ac7a4846108f203dc23d85091e164a445a182eb02a2058c89c447b93ae1e242d591a3207a065e8928197170511860268467009705f419f83f507be18c43ed804b28c238040b5865b0d49012e1ef80070e2205f40268f451dce1bac19f8337018e1d7407b800b007e012c1e38e051e7e3c2c15792a9117e24540ee8f4108c216dc3c9873508c91186003878d08c111e6005803f078e0bac4b444619c1611820cbcb51156e06d40cb8e9288ef0eac8ef446f893233e2234ccdf15623322142c3ef17560a14004438d871a245c0f344679e862e3c3fc8f36883f0b5c7e74025804a38f21c9cf4305763cda0fdc13b1cc5054619f816705d502a60fd81f70c1d020e12f8263066d01360268b9107be0e4c0be404d82fa020c1ef80070e2205443c687850152087c70589d517222dbc5b18b7f10aa204c3468b890c6201345618279167200245bd8e2b0426467c2908b51115a40f4990911b170502a61ef817d02a2001c154873708ca0cdc171833b010602a45b7415182a22d3c9e88b6e82a30f7c39d817d0106001c4ea89d717222d3c5b7849f10aa2e24318827916f6107c16b8ff927f20544981441f8e6e1c4482e87db066e0cfc230875d076246c42e3841e819b03345c94083810605f41ef846717220e4e5b787db10aa0e4c5c444678722001c0be878d043e0f7c39b8465066e097c7f944658f1a087c1318ff288c72dbc42a8b8882fb2dbc0be8b9088c30cdc3ae929488b314f471c44018f6a1fc20a8c31b02a20d1a08fc5c30c5a17747c5811e87b70f6c200885710a62e3220fd3f902c6107a161c2c305560adc77f42c39dbe0b0c78d44578bda2f1222ac7110e32202a0e0cfa50f2a52f42d1912503811146021825f08a2201481e935688a3010c12f9485075a144481e90c4889f3c6429a8f1686330c642b483ef071e10da224cd2d10aa349a21fccf903ca2c2a21dcf2b06863c6221bcaa3137e2a5220fc69705ce488c8ee886888330ec4955441198aa214c63343979dd220120f2c1e526050e5612f903d271d0e3604090df03cd0d1e1a38e5d0686396a1a3c34710f905160a2813f1c8908561cb8e17027a378a0f3c2e90e3a5222040c21505e1001e5c88b6f07ea079c00380811e8a3d1c4158f4907be18c47f3870321d63e94342825f072a21243ff8b931e6e20ec4c2866700261c1c3998717118e3c2c7fb84110abd079e0408f45000e079c5c883f5105618c47a48b6f0e06275c5bd825f072a21245c991b7130a406432d873316ee3fe446f838d1e7d0fd65c483f516dd105e58588491655105602192d687df3024611885518510eae4ff8a2c83cf02047a28007171e2e4441588451e922e4c0f3935b1f4e3cd40048b6307562d441398f37086e2d0a1bcc37901b7036c1f744138a7a14e479f83bd1e81104629787470a9a0c6c79f8f230dd20d6c3b6897310da3fd4a55841b0572398c3b08e0488032e2c42a8b9487eb21545c843f39a1a2c2c68d8d8118ed0fa65558aa9108e2a8a0cfca9515562124554418f833e063c98343e199f2343467988591a25020e0418b4283cb0f840f283b887c33a94718853d1d450f7e5b78b8f10a62e421edcb7116da21445b943d780a2141489243b99bbe386c29e8e14827304e46ef81351bc50ece5b98b71108a2dd209cc139027e38ba1ccd323033b02b405886391f3902a624f819d02a202a21cac84910aa214c5c98b8903da2e3a1c9c63110150de6a788d1286ab0b3c15a8f1a86a70acc706434985963c4217fcaa310962a9a088caa91546214455340e781ce38641658f5a81cf0b3c1668e0c815338347348f5d0a663c92016c35506920d1c73a4007800e00b477380e701523c2c1568f3681cf039c0168047067d02a6073805f02220cfc01f802d1b92372c00382a9066e031c13180a9015a18dc7d29417043e009c0e58555259e0de47608fa104a50446073802d067e011c19f811101cd0b067a182c71e6d039e0168ee7000e38141628f36805b001c19f802d01e6020a067c2b31de1020e537839316dd00b60038337067e031c04180e71e02033c76f92911dfe37bc77d802d03423bf2067c08301ce001c0678eff059a3bc2067c33707ae033a073c007066e0cfc06382c30556039c78d8f1d1bde3c5c0168f19034314d45bd40e7867e001c94382bf05863d6c067c05f067e00fc00382a9066e031c1318def077236a438b8581259e009c1818fa126b62dec5c98b63167212447b140cb819637c41678efe81970b0c1608e188107001c0418df105963bc2041c00705820afc706404782c63b02003c0811e8a3d1c77386eb0e8e001c702833f034216047a080830a5e1db44bb88bb04da3b841358f3f00720f3c2a485531d26011c19f803f1b92372c19b826300b6032c79e866d106a004c5c940839e8a3d1c3a38ee7067e4a1c73180cf1e16020c7a18def05ba3cfc29a8c1681073d147a386eb0e12020c79f80e712da0bfc95c8f4909c2)) (q (ReplayFast.packedGroup 6 0x3147858f1d1b5e36b40418007001e08145168d1b119620ac94d8d0d1e423c5c9bc87b71d1a065458580ed0146079436981b300923792076c2050fb60c640ce89ef264646da062c03b018a0e4c15b82b31eb5031606880c5007603b415983790106001c0078f5d01ee4fcc10287db11964a6c9818cf90ab601241e6883a81ef1be400780f7001e081418c8a2d011503b601d80d1018a03b41bc8e3d1e8a4fcc003800f040a232c94d8f3f0a7a072c1e691b7009233e20e5cf451c7a3cfc29e855b19f103b601d8f4501a203149f980430106001c0078379008e03b20b8c7ff100205c2076cdc91aea08143ed88cb033a4a6c31a850f0a063cfc7a0860f0a6a017467c8a2d221e03b40e58862810f021c7734171a2020672068c03b01a205c20fcc329056e0ad470c41e582c63ad20b8cf0b069237e207bc1310636053c79283471cd20e6c76e40e39102038a068c03b01a20ad41a940d19c0a0ae479b40cf807603147858edf057e3c42062c03b010e033c7734087855a0aac79b403b86f2034401d8705040a097c25287db03f2014631586351fed00ee01d8379040a03dc70380498cb6461201dc0d106f208143ed804900a2021c0b0817302e20fbc07b846f018a0c441d0803b175501461de80511ff218a440540c5818a1be4432850d218a4de40f24087874e47fc2dc404981ee0344043837908de01244bc805107425384142909d1e31021e23783f5086e037400780871c8907f61a88ae683cb07f40f2843f02bb003c55b40d186e20e9c068817109310346157820506f21f6c1b883a707de03dc19e855b01a205b41d386f70e2221947e6850b02ba3eb2068c8431076034432d855c855f0dc41d383ef01ee12441578217056211ba157c2af08dd0dc610280f7067a0dc41c44189801e33e20b6c18902da0ee20aec15d08f1104e0ac8460855f01246f78413213a128c1578f010a7238da251ce1b0a72377a250ce391bf2050478c40f7862a03dc0b28169064611e41f7449f9812003c5a1449d9a26003c5c440f7874e03dc1bb8399840a0e26a59837881ef0c8c24c803f07de03dc22c82050d2e0e9c1bc87db071238043c68663043e0e6224cc46107dd12460b9817108f111f638e922908fa0a8a243c3a7040a120e1ba94b28903202c31a80b088ff28349ad92cc88fb00541d8879688f71cdc7f944138826385a23cceb51bd60abc75644679b4a45e4176446188c23ff4788446188c20abca6e8ef088c337c41568e0c88b3293c52188551451107e3d994b32925106e29292a682a337fc1ab8e1281ef03dc0a88f5b055a3bfa209cefd055e3c621b2cf831e3a0d947b4435d8ff2283a103c2071c390b1e1ae82c687bb196478842b1881242741ee82b10a723c02204cf7f0a72391a025c04b07ba04dc73882b11ca90f7671b82b11c8d0f5e7178e5b1ce2068472a43d3875a3ad21e8c6df0dca3c021dccead1d6a0ac4769435d86ba396c1ab8e5c86bb0d8c1ae8f0685f70bec77683d31d110bee1e883dd1d2d0b1e7358f1506b23c9a15ecee31dbe0d6472a415182a203da15dc2bb1dfe37c41688ef085770aec16282c71c310aee7ad82c91c19054615d82b11de101360268e38818b054415e84591e3901260248f79018a392215ec15107720af47bf853d1c8d0a7e17d829e875b38d40d08eac86cf0e541b382b11e060d9477c43959f020d947b3436786ce0d9478181a11c950d9e77c81a11c810d6e3848258853f013405a829f03431c2c372872924a24a8a0c4c1a103110bee05a82b1053f3e041b38e70850f4d6c36482a48343068415882bd1be109b61b08e7284b74e1c15386670e3e20ea12cc6e505924b540f842079bfe106c6f141c186c23b5a0d7cdff1c3a0d846f141a19dfe38641578f1a832f170c2eb41519ee2385415e8f16819305440648f1f06ae3cc20a8cf271ed60d6c78a411f81721a5c9ad88410bfe0a7a07bcf1b1dbe0b1c78840c986ca0d7c78340c58a6e3dca05acf0306ce3952026ce4b06ce38ba025ce39026e396a024d3a70a7214d4721403b80763c7c78383611cb500ee01d820706b639d201dcf3106ce3972003c3f5016a18c400380c51721001e1fa803b016a43ac02580830df23fcc026804b000e1be41fa803b1f4a219479b83ad1c0a1c4434280b50c621aa485682791fce37247a28dcb03821e3c7e583410da21d743ad875904123c8c19d8049035e3cfc139803101921f2c7a4880710561f7c5bc8a7117022d745aa8b9709da01ec214823712b22aea064c6e90d0a14bc2e588a7097251b4486907d023e3fd422982fa816b0fd401d8fa5009a3d1400384670e22054201dc3f500762e4405a8631018b2dbc42490fb172502d60268467007701347a283f50096020c00386f907be02d401d80c9018a2192064c3d70b66068479f40c584e63b040b5824d032d02d6025804d1e8a38f42098b7a80771be43888dc91b96012418d80f71e46005401080b50186032412d87491cc6031482e8f8b0d06014479f84a304da0a1c39d9313072a4a849bc87851e6a3a4c151803b02fe3c2c02b88d104b109b60288f3f0df21e347d58b47083e2192062c04901ee030c18d8f230e92032401080c50e2237246e5826d1f961a0c0288f3f081206860d08f4088131a8476042878b6e2a6c7a0426d9cc63c8c31886f90e223eac1d688651c0a) (q (ReplayFast.packedGroup 6 0x38e40238f1b01064a64963839d1e32396c09f8df90c0e04ba041c6df019d011e0008379000e020c023803a80af0de40188f1d0002001c007803b0552024c04782e9063603dc0a78eb500ae0952047c08f01270de40188f1d0002001c007803b013600fc049816701e604a204dc031007600040038379022a0d2c04d412999f245ec227409b81aa026c07641158076000400380311e3a0b9c00782a9063603da067c8db11b225bc4ab872d0e52138406786ae81ef3c2c7838e5b01a2403476e40cf8a5e14f47fc8f16804b04e401240318002001c007803b00620cfc1bc80cf05c6015424e87a301ee08143ed880b1b4a01443158b0b0ab634340ca944881ef0b8c02a87a3093a003c67c82050f361f6c679880b1b4a09cc2cc862b161631dca218d0c819f0de40008007010600ec1778047801e28b439b8ff3040900c60188001000e003c01d849d019e02940a7816702c6011c6798e511da20d342c98599039633e4a0f8204819f00ec0008029800e0de424e800f01da024c02a87a3040a1e6c3ed8cf310163694014862b161625743e48d0c812703b406a809b000d00c606780f306f200ec00082ef0e760b9c0678131063600c42da815501a2072c1c2878d040900c6003800f19f21274516808305521ccc39b873b142233cc99385991c2e3de47b786e9036600c468682051a3626141ce91371056236c77e8f7d1fda0c6ca8a80930686072a067c37901aa0004003803b01da0bbc04dc49d0cea003c39d8cf300522574450822904223324705820481273ca40ee8f2a811f0004177803a80d707ec7a0400180760e94000404d8ff201ac12a4001809a000478d8eb504aa3c443fc806b8192015e6d287db040901564028378800300ec1d2800080070f6495540018002013401d82a900060c4402a8f7f1c923c0407b81a080ab000402a836f0622072c001804d00760aa402b806b017e0954053809b011e0de495584671c161f742a3408f8d12359c1b3406b80760134000831105d9015e1b78311039603b424e82a91c8e3bfc76986eb29960954460839510da4aac1ec8f77081205043b88e1910aa029c84d405580060004026803b00aa0c4403581cb0622015c13182a9012602fc12a825303ee023c04d89930c3600843cb40c987be030e0078d18817f0eb43fc8ec881270a7c3fc83ae80d70bb401d40579ce20d8c7b34055873e00ea001c315000303b4001803b00020cf416f839f04e6072c0648151007253dc3fb8378807300e41ab8e3b02823caa01ccf6502823902001c03b00020cf416f80ed0006392473981331c35000e076803b00020cf416f804d055202fc1cf81cb0ac20f7438586df0ff21ca44b68957000638bc72e87490441000e09983591c75000601d80011e5e0e7c15b4001807601340008039018603e406a838b01da0e7c0e5849d0006162c9958149111a258490080c90af216ec09480930c6a18a45094003873e072c19183d10552000c02a82af1dc63cac9bf92510405000e1cf81cb01da030c1c582a9007e4a1ca4f91af0a5e127438582ab0ff21ca44b689570eda1dc43a4885500063cac1bc84590756081484d86350fb6450c883405582a2072a01cc39f022a072a000c04d0076000473983231e5e3dfc1ac805707a201ac0e540018646013401d82a90002015401c870b0dbe01ac0e582bd01ee0962035c2a9068203dc14540399e5a39c40358efe800303541c582a9019e1c2c36f80ed033a0e7c0e582bd07ba1fe4394896b12da405445c8f8704d6000401c911f085210ac5b78d131616029ca11814c833b37fc4c48de2819f15841cf8baa817f38646ff8de3019e3832026c03b074a013401d82e5017e06741b7831503ca0ac425080ec83cb067401d80bf062a0a120cec03b009a02fc1708edf05ca37e478e82a9067a3c1c3a4819d03ca01142979289089d067601d839f033902fe01d82e5009a37e472d80bf062a0afc71c40bf85ca37e472d82e11dbe00bc78e82a91e0e3b8405f88b71fea0b1c6cf404d80760b94170804d1c363d7415c833d1c920e7c1d282cd06521c442a392ab05620ec47bc81411ed2126c1e04329807601341cf836503950b3673982bf826603b215cc04d00760e7c18a8f2f056f072c1ab8f68856b05a476a42b18e2215e47e641e5874a0ac2035c6b7116e4dfa026c03b074a0e7c17282e103ca0cf402682850e22151c03592aa850b0b841cf828506790ace07682a91dae38d4756874729961bac7f48220850b1a2410242218eda1dac06e846280d7382c1bc404d81da0cf413181cb00760aa41108285009a1c447e68575016a095412981cd00d6186c3cb800d0042264a05ace3502663942026c0b5009a04cc73a8747008a03741fa4285850a39140998e6e850b050409d8e2e8443072c6f183631c25079601d83a5073e0c540ce81e5050a0884158c5790b761cec1bc4221862a0e7c0e583a505c20e2c15482ab055e3b8c79386eb26fe126c20688c11a262a54110886d0d5e167479542af86ae1d2477c80450a5e4a247b142aba7120d5c7aa428583960b940a841e580760e7c18a82c703972d3c0078c54833b03245d540f78fd60de2076ca6f001e2a52068c3471f9d033e36f835c818b1fe412c403b80760fba051d1371df900ee01d80c51e16028c78d82cd1e21028e06880cf00860de49f986f90076) (ReplayFast.packedGroup 6 0x41cc87510eee1bfc057412f869a0f5a094cf431e360d34738411585de03de22c800107321d44379871129ea16942a140bf9da602fc75a40f588763d0201cc0390941039e3a886ff0eed03963cd85ba81971d4405d409d8ea2097c37f854280870274174880b1b4a010c31a9178817701143bb403980720542056c0bb015a032a071c33105d102d605a8e3c81c318ac3da880281b7003c51140cf894e12a423640bb817638ba065ce63026e3d02063c263251502ee71e813d1c8902de00a9220816b002c7858ee703423d0a057c3d31da502b60a181351cdd027604e80ad1e82051470b40ad8282050c702409d9c7a05146ef40478086011a047c1f91e1607e41aa8df8810f03cc19a40698a9e0bda02ac1bd26ed011637d94b68053021c785400b85863c2c9488f42800f003c1fa40018052002c003800f0002344c102804506f21f6c03482d70f3601548368da510161e8c585862b1a1a065489491a707c22f14261859280d308141bc800b000201a419d809d296501a60058007001e0de468d80d5040a1f6c34b8d130cea1a2c00094b30e3a37340478c551b320a8c1d88a3700d2019c6648bc5032e0844409922f1a1a227c2e092fb1a4625242c591f30a3e15949538d04808b081434b800b000e003c689802900020cfc19b80c7015a0de43ed94b306f60f1c28480450f2e315414b806900ce03cc2d486c30012065c2378cf3178a343430a88aa815b002c19b80ad0409024e04e8fa726b62602014c20506f21f6c0058029067e001c0078001152a024c16b82d51b4a09540d18ec0815b00041cc809d86f611f2014c00b0052024a04dcb4d005b00b42be409380020e646e6800b011e36641028a3704a60c64760408f8732002c000837b066e1c74003800f04c230245168379040a1e1404584510df202160738f431e6e0b44702406ba59a0142029c2c11dcd01460658ee71c0a0b247a1403183fe03946e4402b842a01ac702400b8002002c1b680310e3a151c0158045883208aa015c02b0002002c1b680310e3a151c1d2831505b20b6c07683790fb6369401ec255006f02d46f5403180560e94015800b06220c5401882b31da900c6000802b05b6095404d820480570004005836d00561c74017c47d0a8d00ae000800b06da047c102400b800200bc19e82d3001600c401583751b9a36641bc820521be28dc1288ed48057002c0188f7f005e392479780bb00020cf41698f83006e00f470d802b07dd00f67c18dd91bb60b4c96692cf007a05641368baa807b010c02f841518c202b201bc74d06820bf422f8f688063002c6ec8ddb000200bc19e82d30e2e173c04e863500a60dd46cc92c90fbe019c07a402b85a23d72005c001005e0cf416980310e3a0dd46e68d99054601a4033800b255e00ac1bc82050fbe437c4058a3704a2014431a8ed31d9e13bc2248cf28057027401e84e101c2362c6c38dd7006e02dc099802b0a7a038a005c00100622834017833d05a61c741ba8d99054601a40338d7f1af600f400d800b04c20114a2987e71c0209f40094045a97a31ac14087df100a202c1f884d8807b1be48164031800200bc19e82d30062014c1f78379040a0fd43ed800f101618e431a8b0b00fe33ca018c03d000200bc19e82d3010a0e84018804500be010c967871f06f2011e057880a807b0004017833d05a600f402383a681070da4734404780020dcc07680cf016900f60428001005e0cf4169808300be105401e82d304c20dcc0234083810a0004017833d05a638646ef8083011e35dc9ad80451699023e70e8207035e234c53e8b4f10da023a041c34106e6020a047c0dd04190216017833d0002014e13087170df2389404a85cf00772614102402f80760ad401d800106463c0404782a905b60b647bf8f5d1c3607c43fc802f117e230443d89530126036c4858e7300a6138427785bd0a9a3dca029c053010a077c12a8ed481b73dfc7bc84f10e59024e7bf835b1f0501360b88270807b11fc96690df18d500ee01d8001007a28340268169074a0fbc19180931bd50136000803d141a00ec076804d040a0fd41bc800f0f361f6c6798da5018b01ec585404d9c3238340268dea81374bfc1bc403d8076000404d82d305b200f40a983731756011406d8ed31dae3ab476487090189036e031837304aa0de402bd0df1e1a0a9a022cdff00ae387201ec03b01360e9401d800101360b6416982a9093a03b406d8bab035e03dc10281150a5e1534022803c822b16e40de89f327b2096a07bc0f71cea04ec7bd40f7808a167473783611e55036e01d839f0135033e129810f0409026e0008261013648440b2805f074e0dcc04a828718d6437c78682a481370fbc047815302d20e845d58323035e024e0bd8ed2811f127400083a7040a120c06d94f0810737fc70c82071c3a384c3a4845e80af0d7c70940458e8e015c1b08e71008a395202bcee31e5a011616480448077000416d8e2504c200ec02f8a0d008f025414382048077011c01d800105b6127a01dc3230002389402b803b1caa0b1473440578646000416d8375074e05a475682c51d9100ee01d81690062070475d403b80020b6c01d404780020b6c0238375074e05a46f5404780020b6c71281af006200ee243837880630e840e5400186f21fac0188f1d00023c2c003800f00760aa402b833b067e))))) (q (q (q (ReplayFast.packedGroup 6 0x33cc82f8ed3101618ac8e18d0d006a12cc25884e901463d02012c00b000e00140318001008a00a40129383040a0ec47ec833524ae4ddc9ad8345103604d2014c001008a002c002802527061f7c10283b11fb2021c97240258016001c002806305ae201410287db101618ac950802509b20a9a012c273072d002e0058378802f053c16a83348017001c002837f005500160028007002e009416c800b08fe00a46354025800e001400b8025259e1c7402f92c9259a002c000935b00524b7496082ff005a0e3c18e805280534b3c38f805f2592015c240402586f20004003800b002e001400d82dd00be015c1028bab0fb646dc3cd802d10861d4c05b830e80370b5416e87510e3a079c3c883b106f2079c86f8917071a02dc1878334800b002c0038001004a006c00288c30051001600d8005004a005c0038c5918d6024c016401b805e001401280170016001c000832b062e0c9408f87b3169a0fa40d7808f058a020a002c025001600040029315003600a6088832b0051006e98a81110086524a002c017004a001c38e82a300363664000875104c200143c88045228900961bc8025005752cc102402586f2005c0008751000e1c74012879105b6002c3ed8da5065600f421b4025802e0004012831f005600b462c80170002009418f802b005a002c01d803114f900ee00b8001004a0c7c04d802b800200940058751005e0444015854f066253d41784025804a002c21b4029804a00a4a494017800e005c1ba839880530c9415d401786f2001c0058017005200ec10294b300be0dec96890df221e105419a4043804a0cc4028403b8052005c000804300760092021c0170052002c0428a7880770cc4028800b00021ecc53c803180d200aa014c00700020a541308029012a016c1024029808a00a2017c00b0002081421b802b00d2009200bc001002e001c38b83010de6098401780950075005e0188379012a001c16e82db00021bcc38b800b04c21cec4c283e9002e0092018c007000200be37980298ea2028200bc02b0a9e16f2005c001005e0cac000804b005e0cc40038029063e002c00b802d17d231649ad803100d5005e0148001009600bc198800704c21d4438e8793259e0a8c00b801b01d6010c02880cb2925002e017800100520c7c0038ded001600b45d540318e2e1bcc96492b50e82019c3ef8635006100a6000802f040a0e1c1bc800700021d440228028813b34740078b92811f3c0c72a83611dc500be1cc80070e3a0004025802f06ea0014151808f0b4a106a047c001000e0c94506875107de53d415d402f800e012c01780010ea20cd437f808f013a02860148204813b1c743c992cf2861023e01780e7066900be38e837b005d012e1d2804a806b390c77d8f711e7e00d4922404b80960e6202dc0451309012e102800700021c743a88379008a4a7407980290f26169429281770b060b7483640298e3a0984057400b84c21d4438e94bd10121b6a003c20507320004003845906f20fbc02d84370052002c1d3832b064a1e343c58e0706ee012c10f881b042e0e8c17b402980b61164003820500020e643a886f30e2200a405783a680530e6400087510e221bcc02d800707de1164102808f066200a40578318811f0e640008007208a1d4438886f300b610dc1bc8459040a023c04e80ce811f02b4287802480b70284005800707de0004192816c801708141bc87db000e0fbc00083990ea2002c047831d008e006c02d80d117561e2c22840a1800e0fbc00083990ea21c44a7a904501420c941d0800508263eb2050c3990002001c822875129ea16bc22c80430e221bcc1028379019e1c4437987510f1a0274232821f02ee114419a403981b6274a003c00100720cac000803901c60004102837900720284034843708b20e643a886f30e221cec18f80af175603d4003909a815f1e342a140a1807200041cc875101e602ec1bc40438ea203cca7a4039840a0de43ed82a900020e6402180a1062e0ddc5d580af074a10dc192803905ca369412a80be815f0ddc3a881610af21e4c2dd87110f3502860218001073e2eac18b82c6808708141bc87db014202d407280af008610da057c0e501420de43f582a901c20bac0ab80ae81c302d4072800107320814050809d17560de43a886ff063a03d413980e1072e1e4a070c3790fb6116423b811701c2115c24e83f50d3a26ac007820b18ee43c468d40e580020e6410280a1013a0de422c87510de61c44067c1150f2502763c6809c816b0284102837908b200041cc87510af2087c04e87930d961c444d48396813b1e2c1be809d0669028607280ad086e039405683790fd60aa400080f71756034418e80a1025202d41eb812f1dbe38e437281db006a22fc89b8fef001e1ac2050c00101ee03940bc81770142033c10283790fb611641cc87510e2253d48d8879304a21004292858306d617f400488070f6e0fd400783f281ef0de4000804501ca081406784590115039607b8001040a0de417b87db07321d443ba80e5026604d42dd87930c6a115209ac45908ed04ce40d8e0081cb03dc099820506f20e643c680e482670004102837908b20e64379873b0b76045623b86d71fe503de07b83790fd611641548001022a05bc09987750b4a087c09a8bab01a20c74057413581160812099c11502de03dc1bc87eb0552) (ReplayFast.packedGroup 6 0x34434280050c661a942c590ad20fa3e94019407184e21f7c0e883ed084100ce0078d1d178a289c5158cf31a0a332417a820b09a6040440b91c12856036c48d88af1162221c44f81cb11f624cc030845b0aa2453c17987790ef61904291822704520bf4019817f119e218403881c710d6052c141838b0705033e3428005294203b40028633215a03440078d05019e0404068820b001e01240028633215a087c34286a50b163e9468c8d1d145233cc26980db0396033400481c9092a3e3411b8f93285622c430a8779110e227c4998d0d229e037c5de8641044e08a40c680d5203a4b843da854b043a1b6c7748c09053201f454e93c681b705d48b88584819f033c068cb6f000a1a14a5080ed000a18cc8568b7f01a204040be8049000a18cc856821f0d0a1a942c58fa5019227545bb87db1bea3804443881b103a46740f691b116850346342800520fa2ce2066c7df03a207840e784248093009406880cd001e1fac34280050c661a942c590ad29423e9434980ed19e6341468d862102021a04028800903a21f9c1d88df51c0211cc664889f126e266c331880f009a48bc8b3882d01aa108c3b2804903ae12ac2e88a1281a30094067c00f000a1a1483e8bc4819b1fac0c7405189a6188434881c90fa247dc4d3402581422dba002c05104f218c401280051572003c5864005804a00140078b0a800b001455940cb8d1a139a012c05104f218c406480512326032c2d89125012e09e4318824b0d0a02845b780251789032e0658051268e09e2065c09700a209e43189193049616c48928a130f4e032c89488530765032e4298845179502fe5ca800f1a3d02ee5c0800f1a11025e04b8d1a815b2f240078b3c80df481c41a942a80a31a1403786310d52093c05d80ad1616382c23988cb00a22a845358ac70101014670584730d0a18c435286a31f4a032c03d8b6f1a36332400486810386014405f40cb88e618c45b38cc10422431446587a3132e33ba056c00f156e02b40078a6e815b01bc05d86850c621a94354824f0d46162c8568fa51c1611cc0078b7f16ee0ce400486230862070c05690750f7a226c71094ba818f43cc41040bb818e02ec239868500de18c4354824f0d4a162c8568fa502fa003c68e8cf31a0a346c63b868f0c46134c065811b0011032e0078c771a0a33cc31886930fbe076484980f9019634342e1826e8197134c8c493bd126e193c8ed40bb8176031e063800f082e2c42063c0cd157502ee342806f0c621aa4127817d016a03b43408631215a3e9405d80bf801e1a1431886a50b1642b47d28d0d19e6341411287bf29c2188c03d818d118e201400487cf0e4a070c8b1864b244d02ee0ca86190b82003c68e8cf31a0a1a3c03d84d3016e00240e187d522c102de00787df1fca201c0578cc8816b003c68d40af8f464be2046c20b037e0232056c21f13aa2dfc004808b03860e4444581ca810710c40e18475204101be342818f014601bc2d18525215a44942ff8a1322e6020c2558b6f01372c2c06b8941115246641088cc880df028c7d2809b015a093c7e38a1316162dbc0ca806f152e33d4683898f178d01be057806f274a2a62057c195015e342467b898f179102b60518b0b01463464076818f0146026c2398b6f1a36029410f80ad015e284c0f18a291a0a00240458a6102063152057cdab199102b67d28cf28137063c342809b049e4dba04dc18f103e0ec405186851f4a1a4c8b982190d863e9c2ff86050f9e1f9433680f90d4a0cbc28f858b024e2dbc04d8a131616170430c80ad19ea341c651868d09a6453c0e185f8815b02b4844894101da21bc04a40ad9532342467b8a61194902969ad8a371dca0daa051c0c90143214c04b409b83ae3e2204bc00f1721025667991310011006e33c801a80bb189c7de805d0155018640b845c80bb01740308fd281270374661408f8c3206540f5408d8c3246640ca90dc810f0734124908a810b1a0c32640838aae0ccc2ac40819516003c534406f94e6003c532406b8cfa084c2c7405380a62c2a034d1cb1615019e99f841c804b082c3488a1322520094409828880c710b47c7405b83be25c421a8ca280af082c902822e804b170433d8195004a089c199889f1146252449d851f2406035a029cd19088631da028c619032a437487c404d8fd6044a025cbc9092a329201ecc8f0079011e5c3827e808b2c3c01f8bc880874c0417882e70a0a1c5c54f403f837e082c33d8195209a41ca01ec48d175100ee0ca926d20e500d60ca8fb920e500960129098806311c4664402f8fa24422016c3eb084100ae2bb8196805302341e240078492001a012c8a3115224ec037401b8cfa34da00bc2111999002e4b885fa800f18cc8d5400590a62aea000c39900020de4003800b008a001410287db06e609843a8871d0f2604cc23b400b800e001400b801b0016400c35f86cd005237341bc8205004a031c19a4029a0061c7c03192c9008e0de2012c14f062609849f1803f1baa00940e8804d21bd00960a783131e1a4fb200dc007000a005c6e6801b26b6081200dc005000e005c6e680631b8e021420f401786f2002c003800500c6000401282dd05aa015c00b820500361f6c3cd91b7108602041838334802f00040038025008a0b7440282d5055200141308131002e056c0a780a5012e055c3ab93f9145a)) (q (ReplayFast.packedGroup 6 0x2c2a039c7eb004a003c0398a13010e2f1204ac44b1c21021e01581d7230e0014341897d1f8e092c0438025001e021404d80ed1616332405280dd273648bc8258094814b0014015868312fa3f1c12591250b16009400780ed1992341406e917d245e0fe445292e1125248e204dc683001e33345878a99194a084486c88a3114a41844949131020a33dc0c6939b25c248e405d4085800a06240124073804a003c0428bc500e6528c0158277262e00940078d1b161601a40048d0519e61e9c0ca87d10386032a042c025001e2f1403b80a5004a003c23880c10056001404283450cb64e6c0d9809a814b11c4060802b014a021601287eb001e021458540c1804a003c0028b0501021e9c67e40b391c211ca054c20b001e33f48438b04810b172c012800f000a020414487a7042232940428a988147077c2e580d0806b2f540078034810b070c21c87a480fb1f440e491e0804b00ac03e80250fee2e3a03ecb6f00fa00aca3080a28107111c2178433168901f60418085005601f412683df0c621f6c0f688cb015202cc0608e011082196c40e871124321a92060c691172219f455780c116d22acc5af8b5716d6148440982130916399487340c1955e2adc5b18b8316fe204c07340b38056232c0f68083010a0f2c98987b7172202cc4e889cf1fe502ce98987a301822adc5b18b8316ee02cc6fd867681830f2c561912d0cb646dc5b189d513ae2e0c0e588130426477c5648b7e815300ac70583de80fb02a4041822d010a00ac12783df0fb607b446590cb0f461edc700881d0e4a27544eb8b8316ee29bc8d88cb900fa2d0a054c62f010608b4042802b000a1a4c12783df0fb607b446594cd0e6a432c3db83f707f21fbc06380cd01820e441d392c901c64e6c7d884d50b4e195c99c80a92649038e116812b020e398472c8e53055a2d0a060c7350e62146410f80c1139e270a066ce0b0055031e01581ed13b627747f940c196c62dfc9d48a6e81070f7c04180b7a8c200aa041c08304962ce2041cb6f07be11c459c802b03da001405b80ed0fb626341248009156e18c435287db16c603042db8b770c160e4404140c193ae27543ed93231c0102de31885a1005500be08185910872454444a889b11d607cc446802f16360d3c0a540b590a60322056c1bf0c46082c33f868f0a42134c9bd8653106622d4905409984160262049c20b034d02264098211129102160028b7a809719dc7dd90d8807b16cc35d402b82fa003c68e800502fa0a34007818f007a00ac67c8c77010a012c06c94a10d76468c34185b30125012e0078631082e064c0258d0d224a162c2d580b510222f14682820b1e9e089c41a8320809703cc3d187ad20de012a042c00f19f20a340cf80dd010a02242e19125015a2f14105811521b2033444f8c551a4620ba056c69302361f7c86f81d109fd02260cf80dd03a6046a042c00f18ee105c1278fc71a1a03ac3d68d1a80e3003c05680e319ed00d60e28aa0805705f401e8473001e063c0028cf918ee00ac98b94a30496259450a81850f2a44e47e38d0d01ee105c68d9465141603043d6816102b630240d98cf31a0a02247a582cf1c4500ae0be803d08e6063c0cf88e1000a003c67c80dd08e61a4c20b803500e2343489285b70056002463b8cf3085616fa015c7df21260764015407181c2044a01ac417000a003c67c80dd09c2021401a8d0d224a162c2d3800918ee01c4682403581c200d411187a3114624ec4104085882e00140078cf90d261f7c0ec80851a1a170c892840f1fa5021606e863101c2088c451893b018d01c60c9842b044645f444e88a3114a1e8c03c88e512520f9c45984ae807b00140be828d001e063c038803d010a01dc05b824d2346486c67c8093978a3434105868f001e346c40880090faa07242e08cf30126341205bc17d00e200f403b8005051a062405b811b822204561058229113e348c7c680088223003c5e240938c2a4df201ec417031e05f4049800f007a044468687bf02290446007912d0d06343201ec17d00e20444238800f007a32c45e2404b801e02b40258cb0822301c40be800501264c5ca51824b1f8e105c07bc00f1a1a18642e0868f001e00240d98cf31a0a1f540e1904701ad024e20b800502fa003c0c7811101ee024c68681158c62001434181e8812700140c7817d022203dc0ca8093016e044e007826919e5044600787a30f7e020468640f782fa003c0c780f71a1a44949808505100903de038817d031e024c05b8035801e00d4402873b285d03d66068435194902de06e819e806b19cc01a409382fa003c0028cf8810320844a088a9032a003c4cb8223042211c4049808080e3063c0388417031e05f405b87df0c62201c3d194e1001e3434079c00f22522f12075c821225206544a0827b24f102de0c7863102fa105ca70800f016e343206cd4a10cae093490d86310d26437c13881d129be0362073c0b30426223a072c1c926f5038e10583e481c3172c007819503f903460da87c709c9010e9b88042819f148431e40618c4a064c22185e4809323ec030403384161fb2002c685000a5284076803301a2003c02480050c6642b410f86850d4a162c83e8fa51a322f145148cf31a0a033c3ed8df510362074009891903da193439291b11a1a0f2460440cf801e381c68c4033800a1a14a5080ed019e) (ReplayFast.packedGroup 6 0x31e066903c8183033483c403b819a1b6a013c0cd004d00e69968b8e8023004434d84588023004401c40238fce098413281d9084d00460088023007606c4002825f04ca0304071800f0a0e26c201dc0e3001e038406080d10492271c01d89cb13b6031c71587db22e62732071c0e104be099451189f9000a1f3436c86c70fee1f12070ca2901c6003c07040d19f8e001412f8023002209940db80d107c5038e517800f13bd038642489da81a31b6436387ca819f31dc0078b50819b28b400789d681971a145a4403b8fce00ea063c00f13b6214c4ec40c39452003c4ea40c193f2003c4e440bf8b2a33ca05dc72f1142051ca0680d68173070c0f740938326024a05bc7d113c102ce0df90bb1f4608c2057d0f103ea430a028c119043e0432010c10100a1007683c9172802b0104133400d80420054006801d27ea0c22054c01710b90296316896305f23a6204dc00f29e2026c70580888137026c051c00f1991026e34d8453012902663938cf281030994363825f0db21f0c040409580fa0002046c00f18ee484c0044089801e50ca043c6810111016e222805a810b0b5420a4083802e40e2040c01707fd01fe00b83fc80fb005c2394079802e4cf2039c5911255019e002819080c7005c984404b802e3f6a023c683080d011677491d0807f003c041403b83a24ca201ac00f167100b60ae8b0a802f005c015c0050409005e00b800f000a0fd200bc0051a26001422c8a2d29e21f6c00b8da529e21f6c00b89ed2195005e002804508e2331c0028045002e00ac68a8b09006a2f0c0168c53091e2db40028cb129c2342a016c005008a00d45e18213161206fc0168c07144a345c0158d15002e2db412886810076342c01f808d00f201fc16582d1152633c41d0804b1d8500ee0028a250076301c3158081009633c4311807f244e06342f090530cb6011a01dd36d0f7a0fb4033803a80974db439a93230075011600b80450762001423440459616005c0168005006a53c4a7080450c6a0fd44d580af2189011e37b88652301011600283f507de26ac5e28cf300fe023201dc04b01f900d600b802d06d64d6c6e68a36802f00146898b0b00fa1f6c016803b01ea32945b981c31196344401a9173002d00ee00283f5005a00141f78ca1086a070c03e87db22e6332401d8072805b011c3f3802b000a018c03e8081008a342c68b8679010a00145e18b090102342c20282a9079e2db41288195225200fc046820b044e1e8c22688a31fbe406c47a893b0c0233c448780d7246600b484b8e82808b011c031807d01020014042845913560ec440284690f7a0112042c07d00c6011c817918681031efc3158fde80fb00ac002832c80c70014689800529e21cdc031404580e215a4585800507ea011444f8d23269e2f12038c08b28aa087a031c45907563fca025c7b70f41011e00280470056345402587db100a1e8c4658d0b22e600146638b0925f22db2025c047000a00ac68a8a25144611ea023c04729e21f6c8b98cc8808f53c458588cb000a011c3d183f50422265c4d540478c3e232c00281bb194226ac1fa81c30ce206540228211244e228c450893b12ba035c90084eb19e50116108942c808701ec0c1402b8fd600aa01ad073209650b2012c02521f100c60e187d1186500ae0028378804b412c0824005804a00ac018800508e601143fb80590762003c01a94a1234600f43418b8714262f1468c8cf919e6002403e8d04806b01641d8800f00c6010c50991250b6600d4105804718f202fc6518b0d13c633d2023c00f1a3631dc9a58b0a806b003c01a8bc6808b00ac01887f7004a00c4239802b000a011405980c3031201140888047224a082c1d880ed00e2002486c85b7113e49cc69190b50395011e0078c7b142601c402540458762003c031804314263f1c341897d049d010e00785cb01c2011a01ac00f18ee2f1458580a312fa1a0c5094031806200940158043006a0934a50803d0cb6030c0f691b726260f2c43283f9237100d6021863300620094007802b000a1a4c022822d0416030c3ed88cb26260f2c3db818900e2020455080351442287c86c91df113e02e48db89851a46199c9a490c881034c4c3d1804b8416003c076804b19e501160218025001e00ac022931307f219145e2404580620094007802b178e092441e4043804a003c0158043008a01ce4658d0c808b009401880c2808700940228043000a00c4007802b00e62c2c90f912880e7082c0078cfb161a0264046919919ea01b4451862f225a16cc49d865b01ae38042559502808b010c0188025001e34645e2824b016d010e0188025001e00ac00280c91616232c686921f010100c601287eb0062284c7e391250d06001414d800f008a0934896817302de010c3f58743161633cc60487270129011601287eb0062284c7e386830c4e4494039822d0056001412781ad1d16177c28a87b9010a003c51480710b6e477c9454031808a01cc012800f010a021c8d1803d012e33cc68280cf0061021e0428073004a001404b87a7010e082c00780ed036643647dd9114810f01140128073005601c6319820b001e03b465690d91a0a227c9cd89211f62135469186570f1a03e497981cb1432124c0044045804a01cc007802b000a02a4043822d001e2c3c0228195087201c465280bd0fce2632043c7a72252))) (q (q (ReplayFast.packedGroup 6 0x457c2ff80ed11c201e405e806f1f4e00ec00e838b000644947f380e3142500ee3f287e70f9e238403c80bd0e4a00ec54f8b0b16de01a498090851425007605c801d04ea1f9c3f2948881c72dbc016840319f10166071805921de24bc05e86c3022e090a071c09b01c3337c03c808119c9026e04d80e110aa2d7a070c09b0d36382c1ed40df90a6036e02880c880df01bc67940bf8eca08fa013c6270d063f1c127801f07f6189c34191251f8e009c0b980be802f005c3544039837e41d200ecfa7003a02f2002c005007103660029242802b001400a400d800a003206bc005058d00de002803681a7001413340c7800a060205fc00511f902f60028fe0817700144ba40b9800a4fd2056c00524c902a60028e7c814b00146bc409d800a374204cc00508d502560028f60812300146be408f800a39aa046c0051bc500ee002830b007647aa018c5ad01f2001c03c80c9014234146798101178a5194351802d0062002203fcd05001e2dfa01dc6f5007501f6016843d019d009e352816b0d51006e319801b0d062442000c001000b0014013837880c7127404d8b6e803b1d7400e40519c1601e404a403f80f2001a00dc1ab003500e603f807c802f005c9fa881f0152206434b940101a64f0c181924308d60efc3328fa713de09f401c83a100a24f841c080e302d60a4c01f80790fb6094431c828e807f45cc2ff86a506f100e68b98017103e034c129824f1f4e005c40f86090c1a01e492183bf27ea27bc13e83032802018c04687430122003c01f8039011d02463a18089011e0264064408f802e3d6a046c633002e11ac0548fa501223f040d481ad22320cf498a86fc81134ee468c4075817e3412031c01727ea207c00680a904e64f9403a80e9014a3e1403140838c6643d2040c853199101f606782fb271901e606180e080df003c5bb405d8d060172010c5950041019603c8010807709943ce803a80b7313403d8adc801717ec01f800b00b62c32027c081002101260cd8304808b0edc07b402b97520ec45d8402780fa382c015401b834a009a003c00716de02240194007813a001c427801a800f02744278007093900ce24e801b000f0274003808316de025c0c78631009233e40228033076901160418b6f19f2475c682820b045a030c34987a3008a013c34191250f761ed49cd803321b2002444f81d10fbe348c90e8197105e15c401d85750aee31541cf82910245013e116808316de082c67c87a3008a475c682863101fa013c44f88a31a4624ec7c68677001233cc0e887df01de4e6a027ccf904164362024c18f0c62025c003809d01062dbc105822d026200143428fa5215a3f9c3548cf31a0a162c12784d3020201bc06d8919113e24dc4cd8c55009e1e8c02480fd0b8218548098257031a00248b790f480931e8c3408811041608b406f8187045220b406a876500ca0bcc18182f51992012448d406586760cf41cf9356809f04c411686310d52093c340820b04e2002411b861501fa42e480e4045826200b412786e11f8e03f2003c09d01062f140c78b6f000a0114585907d28ca09243428cf901ba001c9438e34808b18c45b780450b8202743478619032a013c6798fa519f2023439d891700121f540e1806520c224ec439808f22fe035a032c0dd00c902365b780dd032a19ec24f80650c32418449d80b903321752027c1950c6219ec270804f1a0a42b467c81b301ba0eec2cd812d0c9e249c2a0404f80f6065430c85c10b2a134c02780090fbe201c3d18821127a247c82190d0809f1a3c3ea81c3205241aa022c09d01fa063c027868320fa00b489285ad19e62dbc06180970d02162c3138693008a4c0482a84ab031a04b440388a30fb21f7487c84c701d63322022c68320fa00b489285ad19e601ec2d18d050186025c7e38b6f000a1a4c3df87b5019e064c04690f91316332410480eb008a127c88684411c1902365b780cf0326188c44f88a303e641840ba81b9011a3154904849e809f03f4341907d005a44942c58b6f0262001467c80dd009e33cc03d80ad0f7e09041238dde815b4c0480e84ab031a04b4032404f81fa44942d38d0509c22dbc67c80dd012e1a04341907d005a013c3d187bf019e064c11188a3114a2394830892903724eb424f88b3122e0c9c1f3404fa24a4c0480e804f1cbd006e24e801b01da027404180ad178a121407e40ad81062f140c794a319e6185498b8d0509a6092c8c98cf90a422dbc33d868f0b8218c435480970cba20440af8831030a2854323820119920024016821103864dea041c849012d006e04e8691045a03b406180ad01fa063c3188279012e2044424801b16de33e410580bd005a186405d90f1115a033c9058f8d05ea125c004808311fe448462a830d21460a7406340bd8c6209e467c85c10d22468c01e80d91a0a33cc004852109a618543ea80e4815b063c34194a1005a06fc89285ab1f8e05cc0b5822d017a170c00286930c6209e404b881110922dbc67c8cf31a0a0a3405686230bde192462a88fd11be0fec7fc9281019e4bdc13a90c728da1d54a1b8cc881fb2e0c0078d0c81ef09cc03f40cd819a042a07ac0cd25190076066801c814b033405240f3819a4a2a075c0cd0a3900a6066802881d303343b9408b819a022a048c0cd0121039e066851281c7033407440e1819a47d2068c0cd23bd) (ReplayFast.packedGroup 6 0x78c07e8dab1be62c2c0c6863325e6020c28086a4801b011c5148d1b000e1f9c03c83b1004e0034585863303a22dbc001801118aa01c4a2a912f0d7e196c32f86a512fe14048d990170129003602380070762332468d80791a3200d40068d05129600a40078cf900a63f9a007c81300d500360038079008e3464a2a8411000b2dbc001c001000e005403c80c9001a0844001800f178a009c016848f23e202cc03088ad093e033c45088fb012e43e4a608273031a0ea40024015812e00340078003002e2f1401391f1115a2674450807904221a044098011291a436441680d5017e00ea008c0c900b2010a006c01f012e000c1a0800f004e0074006824f00222ec45d08ac10326001c0548013036a0a840ea801501a61a0c313812524be00da008c0270d0203fc0678093005900360078cc90042074400e8011002e009c04b802301fe033c003801900f21f9c0098a13001a3f4c4bf84dd0786006a011c003004210140078022803b000c0108405001e0074011c02b000d0076010801d01464284003401d802e003c6648003049e009c07f820b0042003c1db80cb0076037400e8045031a423c44f8d23105e452402b87e7162100760138341093e0e9c1c78e4f00aa38ca00bc01700fd00661058e2d218617ac8a34003802e01fc01080190002170c3138007003a000a00cc001007e008400080190d0a168c0038023000600943178fad282e00743c485c727c6033200cc02100020064003802583b21f9c01180030c5e135499b93a1003a197c37b85c701a2460200cc02500320084019913f000200bc98b81d90682019401887e700060dac31784d5048a021432f811d0096039ca4e4031804e00c40378fb1124203d4a5e83d5013e216a018c00f006100ce01080010032009401780411d5e461c003402f83b218cc12480f11bc2423411e81a901ea51640274025800200f4334865d03161a9a00cc0211132001a00bc00100661a4c2b180210682005c001862f03b21f9c9ad83450cb6198c335930e802f025c00b803523ae009a00bc0070076005c013803b003e01e40648035004a00b4127894b0031009601a8341003e158c09580270206008400780250ef24ec4664848f011d009601081d1004e00d408180c30076025c03c80c90fce158c0078fa500de01d43108551240e24d448c88b5215247cc24f8cc92616207c00687e3200a033c00d8e2d142500860008009004e001c0178079019200940378003004200d2012c02f004a01247d2803a809332b40134025804a003c03b8bc4805f0094007802f00de341400085a7299e00040038025005e01bc31b800f1a0a169c03c80c90012007c1a08035041602dc24f80a71c524e8439c8fb1215a4494205402f800e0094000863309c2003c00180270012341401a80ff0416124c11a88ad114242b486c803a804b001c016800100f203240078027003e002402481c3012e1a0483b8d0d0d06189c8928fc7049e000c7d2939b007625f403f80dd0102040c2448025245e00bc0c6889f114a01b497081f31252141403940598d06003c02687a918ed014e2d6806e80a301f40294049801200b421884391a3100ce34d8032808f028401f80c880871e9c509403d8006001a014c62f00dd009e076801f800e007c01a8003012e528c24e885500c5007e0238027012e001c06d802d0086007c01d80c300021aec8d1803d041e162c03f806f01fa134c49c80290e4d011e04b800701be011c0678027005a025c0038b6f041602bc07e80db041e214424e4047800e004c70087e70fc200240848493018e0c0c0e54027804e025c021c0b500a2001a013c007000201e401380c9008e03f2013c09716de077c116800700f203249a580cf0d0644b4013401f800e000483280790d0a00b40648043006a007c023c0970f4e214c8948b6e806b00d45e2401f803e03f2021c745000500ee0c48b7a80630324509803116e633f40908b0e8063284c4228b751622048467f401d8fce07648834019a1fa01ba00bcfa50005002e40f83030132086c05680d922e600042ff80172635000e0058b6f0016346c00e800100f2006450980030422002c585908701b5007603b800080330004341907d0002002c0378fc7049603b406280010c4e0074856912500163f1c12580ed0b161a0c001807900762c2c00c8091014a28a401885c30d02084434b80f9047608e40a588871112021c450851f044e262c336818d190e207428a80c101164c3c0794031811a00047e3824b01da029431390ad0062449200cc0011f8e092c341862700f201747de87e122f202ac00c805f0086078c86d804680870304045810f0eba035c2e2403b803a00040018211001601bc7e3824b0c4e42b489286a301da01e458586230076449435180790012030c916825d011500ee11981cb001229dc682401d801600047e3824b01da44942c5868300061a04409821100f201bc2db94751616188c03d8cf921b2019c523889f114622a42f985f10bea08cc043891d20c2268c021853109e9002e05080da8007025c04d80e100b2000406f917301da238403c80bd0432183430287e722be03e4001800b16de207c0378303186a016c56e913114c2226c628888d0af6498c627400b8606315a001c07901921f9c1a080ed11c201e4001849f0092002c058838f074e380a001c3410c1a)) (q (ReplayFast.packedGroup 3 0x42002c001008e009c0028c55000e00d400680091a362dbc0078cf901ba27ec0058cc8801f009c0078011800a3152007c6851a36001c03c8d19001a002401a8011002a33240849081019e0064016863316de003c009804d093e22bc4aa87fd002d006634290e7115e418401c8029002f014c35240158016001a009c0350416003400481c9000e479411780fb1a0900465148d1b000e01e468c800d001200d49db808916de003c0748cc8801f467c24588ad04e60e7c45088fb017500360038079006a011c68c8d1b145200343f987fb07623324109802716de000c62a945500e244bc68286bf0cb6198c00991d719f2) (q (ReplayFast.packedGroup 2 0x34640058cc916de28a40018c551a3600340168dab1a1a189410891250116003c35181e3001248b4067400f800a018c00380791a32002c6648b6f1452000c62a8d1b004e00340168dab1a1a44942c5808b28ea3414346821119f2037429090d922fa227c3e0808700a20272006c00500ee018a005c0070016) (ReplayFast.packedGroup 0 0x2001c03c80c901420014031800700f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31565 : (runProg 6 (evenMask 217) (s31565,get4 s31565 0) p31565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h30 h56 h64 h78 h86 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3092,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z614 u92 92),Z4470,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1357 u92 92),(R Z5371 u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2230 107),Z6812,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z162,Z3375,Z162,Z162⟩,⟨Z933,(R Z4836 u126 126),Z933,Z933⟩,⟨Z1579,Z5642,Z1579,Z1579⟩,⟨(R u45 Z2339 45),(R Z7182 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z309,Z3613,Z309,Z309⟩,⟨Z1068,(R Z5010 u126 126),Z1068,Z1068⟩,⟨Z1870,(R Z5768 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R Z7457 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3823,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1195 u95 95),(R (R Z5176 u78 78) u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨(R Z2810 u56 56),(R Z7788 u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3150 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z676,(R Z4568 u96 96),Z676,Z676⟩,⟨(R (R Z1409 u92 92) u95 95),Z5405,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u43 Z2250 43),Z6863,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z184,Z3452,Z184,Z184⟩,⟨Z984,(R (R Z4890 u56 56) u120 120),Z984,Z984⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z5668 u56 56) u96 96) u120 120),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2476,(R (R Z7257 u30 30) u95 95),Z2476,Z2476⟩⟩,⟨⟨Z344,Z3660,Z344,Z344⟩,⟨(R u86 Z1132 86),(R Z5045 u126 126),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u45 Z1892 45),(R (R Z5792 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),(R Z7537 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z485,Z3876,Z485,Z485⟩,⟨(R u86 Z1230 86),(R Z5237 u96 96),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2076,(R Z6313 u30 30),Z2076,Z2076⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3262 u95 95) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z774 u95 95),(R Z4688 u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1427,Z5534,Z1427,Z1427⟩,⟨(R u45 Z2299 45),(R (R Z7001 u30 30) u95 95),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3496,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1001,(R Z4927 u96 96),Z1001,Z1001⟩,⟨Z1773,(R Z5708 u96 96),Z1773,Z1773⟩,⟨(R u113 Z2507 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z3715,Z366,Z366⟩,⟨Z1148,(R Z5076 u78 78),Z1148,Z1148⟩,⟨Z1965,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1965,Z1965⟩,⟨(R Z2677 u120 120),(R Z7654 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4108 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1292,(R Z5270 u96 96),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6434,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4747 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1498,Z5578,Z1498,Z1498⟩,⟨(R u109 Z2322 109),(R Z7108 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3557,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1028,Z4976,Z1028,Z1028⟩,⟨Z1837,Z5744,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z7406,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z389,Z3761,Z389,Z389⟩,⟨Z1164,(R Z5142 u78 78),Z1164,Z1164⟩,⟨Z1995,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1995,Z1995⟩,⟨(R u113 Z2726 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z568,Z4210,Z568,Z568⟩,⟨Z1323,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1323,Z1323⟩,⟨Z2205,Z6725,Z2205,Z2205⟩,(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3102 u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z618,Z4496,Z618,Z618⟩,⟨Z1362,(R (R (R Z5378 u56 56) u96 96) u120 120),Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z6824,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z167,Z3393,Z167,Z167⟩,⟨Z958,(R Z4847 u126 126),Z958,Z958⟩,⟨Z1583,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1583,Z1583⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7193 u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z321,Z3618,Z321,Z321⟩,⟨(R u86 Z1076 86),(R Z5016 u96 96),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1877,(R (R Z5772 u96 96) u126 126),Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z7502 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1200 u95 95),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2048,Z6118,Z2048,Z2048⟩,Z2830⟩⟩,⟨⟨⟨Z35,Z3163,Z35,Z35⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4574 u56 56) u96 96) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1414,(R (R (R Z5413 u56 56) u120 120) u126 126),Z1414,Z1414⟩,⟨(R u107 Z2270 107),Z6871,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z188,Z3458,Z188,Z188⟩,⟨Z989,(R (R (R Z4899 u56 56) u120 120) u126 126),Z989,Z989⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5683 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u128 128),(R Z7295 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z349,Z3675,Z349,Z349⟩,⟨(R u86 Z1136 86),(R (R Z5051 u56 56) u120 120),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u109 Z1925 109),(R Z5809 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2650 u56 56),(R Z7598 u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z499,Z3884,Z499,Z499⟩,⟨Z1254,(R Z5248 u96 96),Z1254,Z1254⟩,⟨Z2082,Z6356,Z2082,Z2082⟩,Z2959⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3268 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z810,(R (R Z4710 u56 56) u120 120),Z810,Z810⟩,⟨Z1432,(R Z5540 u126 126),Z1432,Z1432⟩,⟨(R u45 Z2307 45),(R Z7005 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3506,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1005,(R Z4935 u126 126),Z1005,Z1005⟩,⟨Z1779,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3722,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1152,(R Z5107 u78 78),Z1152,Z1152⟩,⟨Z1976,(R (R Z5839 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u49 Z2688 49),(R Z7658 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4138 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1304,(R (R Z5275 u96 96) u126 126),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6458 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z904 u22 22),(R Z4757 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1515 u95 95),(R (R Z5583 u56 56) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u109 Z2326 109),(R (R Z7128 u30 30) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u86 Z276 86),Z3570,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1037 u92 92),Z4982,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1849,(R (R Z5749 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z7429,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z393,Z3773,Z393,Z393⟩,⟨Z1169,(R (R Z5150 u78 78) u96 96),Z1169,Z1169⟩,⟨Z2012,(R (R (R Z5869 u56 56) u120 120) u126 126),Z2012,Z2012⟩,⟨Z2751,(R (R Z7772 u30 30) u95 95),Z2751,Z2751⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4239 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1338,(R (R Z5336 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u43 Z2213 43),(R Z6764 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3108 45),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 Z628 45),(R (R Z4500 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1371,Z5387,Z1371,Z1371⟩,⟨Z2242,(R Z6843 u92 92),Z2242,Z2242⟩⟩,⟨⟨Z176,Z3412,Z176,Z176⟩,⟨Z967,(R Z4859 u96 96),Z967,Z967⟩,⟨Z1588,Z5655,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7228 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z332,Z3635,Z332,Z332⟩,⟨(R u86 Z1122 86),(R Z5020 u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1883,(R (R Z5777 u96 96) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2602 113),(R (R Z7522 u30 30) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z470,Z3860,Z470,Z470⟩,⟨Z1209,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1209,Z1209⟩,⟨Z2053,(R (R Z6253 u16 16) u92 92),Z2053,Z2053⟩,(R Z2835 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3216 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),(R (R Z4606 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1419,Z5516,Z1419,Z1419⟩,⟨(R u107 Z2274 107),(R Z6908 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z192,Z3464,Z192,Z192⟩,⟨Z993,(R Z4910 u78 78),Z993,Z993⟩,⟨Z1745,(R (R Z5694 u56 56) u120 120),Z1745,Z1745⟩,⟨(R u49 Z2491 49),(R Z7308 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z353,Z3683,Z353,Z353⟩,⟨(R u86 Z1140 86),(R Z5056 u126 126),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1949,(R Z5814 u126 126),Z1949,Z1949⟩,⟨Z2662,(R Z7602 u30 30),Z2662,Z2662⟩⟩,⟨⟨(R Z506 u78 78),(R Z4050 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1276,(R Z5258 u96 96),Z1276,Z1276⟩,⟨Z2090,Z6402,Z2090,Z2090⟩,Z2970⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3276 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (R Z4715 u56 56) u120 120) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1439,(R Z5544 u96 96),Z1439,Z1439⟩,⟨(R u45 Z2311 45),(R (R Z7059 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3524,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1009,Z4946,Z1009,Z1009⟩,⟨Z1784,(R (R Z5721 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z381,Z3737,Z381,Z381⟩,⟨Z1156,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1156,Z1156⟩,⟨Z1986,(R (R Z5849 u56 56) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2708 113),(R (R Z7697 u30 30) u95 95),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4152 u78 78) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1309,(R (R Z5288 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2176,(R (R Z6533 u30 30) u92 92),Z2176,Z2176⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨Z148,Z3343,Z148,Z148⟩,⟨(R Z908 u22 22),(R (R Z4766 u78 78) u126 126),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u86 Z1550 86),(R (R Z5594 u56 56) u120 120),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u45 Z2330 45),(R Z7140 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z286,Z3578,Z286,Z286⟩,⟨(R Z1041 u92 92),Z4996,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1856,(R Z5756 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R (R Z7444 u30 30) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z398,Z3800,Z398,Z398⟩,⟨Z1178,(R (R Z5154 u78 78) u96 96),Z1178,Z1178⟩,⟨Z2021,Z5972,Z2021,Z2021⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z7777 u30 30),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4306 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1342,(R Z5353 u96 96),Z1342,Z1342⟩,⟨(R u43 Z2218 43),(R Z6784 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3124 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 Z660 109),(R (R Z4540 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1385,(R Z5395 u126 126),Z1385,Z1385⟩,⟨(R u43 Z2246 43),(R Z6851 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z180,Z3434,Z180,Z180⟩,⟨Z971,(R (R Z4866 u96 96) u126 126),Z971,Z971⟩,⟨Z1630,Z5660,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7246,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z336,Z3652,Z336,Z336⟩,⟨(R u86 Z1126 86),(R (R Z5038 u56 56) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1887,(R (R (R Z5783 u56 56) u96 96) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2612 113),(R Z7533 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z477,Z3868,Z477,Z477⟩,⟨(R (R Z1224 u22 22) u56 56),(R Z5206 u126 126),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2060,Z6296,Z2060,Z2060⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z752,(R (R Z4658 u56 56) u120 120),Z752,Z752⟩,⟨Z1423,(R (R Z5528 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2278 107),(R Z6950 u30 30),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u1 Z199 1),Z3489,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z997,(R Z4918 u78 78),Z997,Z997⟩,⟨Z1756,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z359,Z3708,Z359,Z359⟩,⟨(R u86 Z1144 86),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1959,Z5827,Z1959,Z1959⟩,⟨Z2670,(R (R Z7644 u92 92) u95 95),Z2670,Z2670⟩⟩,⟨⟨(R Z511 u78 78),Z4080,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1283,Z5265,Z1283,Z1283⟩,⟨(R Z2099 u120 120),(R Z6418 u95 95),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z2982⟩⟩,⟨⟨⟨Z113,Z3317,Z113,Z113⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4719 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1488 u30 30),(R (R Z5549 u96 96) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2315 109),Z7083,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z256,Z3546,Z256,Z256⟩,⟨Z1021,Z4967,Z1021,Z1021⟩,⟨(R u107 Z1819 107),Z5738,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z385,Z3756,Z385,Z385⟩,⟨Z1160,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1160,Z1160⟩,⟨Z1991,(R (R Z5857 u56 56) u120 120),Z1991,Z1991⟩,⟨(R u113 Z2718 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4178 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1316,(R Z5301 u126 126),Z1316,Z1316⟩,⟨Z2201,(R Z6586 u30 30),Z2201,Z2201⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨Z158,Z3353,Z158,Z158⟩,⟨Z924,(R (R Z4795 u56 56) u120 120),Z924,Z924⟩,⟨Z1575,(R Z5614 u96 96),Z1575,Z1575⟩,⟨(R u45 Z2335 45),(R Z7149 u95 95),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z300,Z3589,Z300,Z300⟩,⟨(R Z1063 u22 22),Z5006,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1863,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R (R Z7453 u30 30) u95 95),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z403,Z3816,Z403,Z403⟩,⟨Z1186,(R (R Z5163 u78 78) u126 126),Z1186,Z1186⟩,⟨Z2032,(R Z5993 u30 30),Z2032,Z2032⟩,⟨Z2787,(R Z7783 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z602,(R Z4430 u96 96),Z602,Z602⟩,⟨Z1352,(R Z5361 u126 126),Z1352,Z1352⟩,⟨(R u43 Z2225 43),(R Z6797 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3099 u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z615 u92 92),Z4472,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1359 u92 92),(R Z5373 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2232 107),(R Z6819 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z164,Z3378,Z164,Z164⟩,⟨Z936,(R Z4839 u96 96),Z936,Z936⟩,⟨Z1580,(R (R Z5643 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u109 Z2356 109),(R Z7183 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z310,Z3614,Z310,Z310⟩,⟨(R u86 Z1070 86),(R Z5012 u96 96),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1873,(R Z5769 u96 96),Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z7458 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u95 95),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨Z2827,(R Z7791 u30 30),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3151 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4570 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1410 u92 92),(R (R Z5408 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2251 43),Z6866,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z185,Z3454,Z185,Z185⟩,⟨Z985,(R (R Z4894 u56 56) u120 120),Z985,Z985⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5669 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,(R Z7258 u30 30),Z2479,Z2479⟩⟩,⟨⟨Z346,Z3671,Z346,Z346⟩,⟨(R u86 Z1133 86),(R (R Z5047 u56 56) u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u45 Z1905 45),(R (R Z5798 u56 56) u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2626,(R Z7569 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z488,Z3879,Z488,Z488⟩,⟨Z1233,Z5241,Z1233,Z1233⟩,⟨Z2077,(R Z6314 u30 30),Z2077,Z2077⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3263 u95 95),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z775 u95 95),(R (R Z4694 u56 56) u120 120),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1429,Z5536,Z1429,Z1429⟩,⟨(R u45 Z2300 45),(R Z7002 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1002,Z4931,Z1002,Z1002⟩,⟨Z1774,(R Z5709 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z7338 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z369,Z3716,Z369,Z369⟩,⟨Z1149,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1149,Z1149⟩,⟨Z1967,(R (R Z5834 u56 56) u120 120),Z1967,Z1967⟩,⟨(R Z2679 u120 120),(R Z7655 u30 30),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4114 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1293,(R Z5272 u96 96),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6438,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2993 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3322,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4749 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1499,(R Z5579 u126 126),Z1499,Z1499⟩,⟨(R u109 Z2323 109),(R Z7109 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3563,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1031,(R Z4977 u126 126),Z1031,Z1031⟩,⟨Z1840,(R Z5745 u126 126),Z1840,Z1840⟩,⟨(R u49 Z2525 49),(R Z7414 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z390,Z3763,Z390,Z390⟩,⟨Z1165,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1165,Z1165⟩,⟨Z1996,(R (R Z5865 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2731,(R (R Z7769 u30 30) u95 95),Z2731,Z2731⟩⟩,⟨⟨Z573,Z4212,Z573,Z573⟩,⟨Z1327,(R (R Z5309 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2206,(R Z6739 u30 30),Z2206,Z2206⟩,(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3103 u92 92) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 Z622 45),(R (R Z4497 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1364,(R Z5379 u96 96),Z1364,Z1364⟩,⟨(R u107 Z2239 107),Z6833,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z172,Z3394,Z172,Z172⟩,⟨Z959,(R Z4849 u96 96),Z959,Z959⟩,⟨Z1584,(R (R Z5649 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7200,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z328,Z3620,Z328,Z328⟩,⟨(R u86 Z1077 86),(R (R (R Z5017 u56 56) u96 96) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1879,(R Z5774 u96 96),Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R Z7503 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,⟨Z1201,(R Z5184 u78 78),Z1201,Z1201⟩,⟨Z2049,(R Z6134 u30 30),Z2049,Z2049⟩,Z2831⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3169 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4575 u56 56) u96 96) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1416,(R (R Z5414 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u107 Z2271 107),Z6872,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z189,Z3460,Z189,Z189⟩,⟨Z990,(R (R Z4900 u56 56) u120 120),Z990,Z990⟩,⟨Z1731,(R Z5685 u126 126),Z1731,Z1731⟩,⟨(R Z2485 u128 128),(R (R Z7297 u16 16) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z350,Z3677,Z350,Z350⟩,⟨(R u86 Z1137 86),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u109 Z1931 109),(R (R Z5811 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u56 56),(R Z7599 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z500,(R Z3980 u78 78),Z500,Z500⟩,⟨Z1255,(R (R Z5254 u56 56) u120 120),Z1255,Z1255⟩,⟨Z2084,(R Z6364 u92 92),Z2084,Z2084⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3270 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z812,(R (R Z4712 u56 56) u120 120),Z812,Z812⟩,⟨Z1433,Z5541,Z1433,Z1433⟩,⟨(R u45 Z2308 45),(R Z7006 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3517,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1006,Z4940,Z1006,Z1006⟩,⟨Z1780,(R Z5714 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R (R (R Z7354 u16 16) u92 92) u95 95),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3724,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1153,(R Z5108 u78 78),Z1153,Z1153⟩,⟨Z1981,(R (R Z5843 u56 56) u120 120),Z1981,Z1981⟩,⟨(R u49 Z2693 49),Z7670,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4142 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1305,(R Z5276 u96 96),Z1305,Z1305⟩,⟨Z2155,(R Z6460 u30 30),Z2155,Z2155⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨Z139,Z3327,Z139,Z139⟩,⟨(R Z905 u22 22),(R (R Z4758 u78 78) u96 96),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1516 u95 95),(R Z5584 u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u109 Z2327 109),(R (R Z7137 u30 30) u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z277,Z3572,Z277,Z277⟩,⟨Z1038,(R (R Z4987 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1850,(R Z5750 u126 126),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z7434 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z394,Z3793,Z394,Z394⟩,⟨Z1173,(R (R Z5151 u78 78) u96 96),Z1173,Z1173⟩,⟨Z2017,(R (R Z5870 u56 56) u120 120),Z2017,Z2017⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z7773 u30 30) u95 95),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4240 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1339,Z5346,Z1339,Z1339⟩,⟨(R u43 Z2214 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3115 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 Z634 45),(R Z4506 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1381,(R Z5388 u126 126),Z1381,Z1381⟩,⟨(R u43 Z2243 43),(R (R Z6848 u30 30) u95 95),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z177,Z3417,Z177,Z177⟩,⟨Z968,(R Z4863 u96 96),Z968,Z968⟩,⟨Z1589,Z5657,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7229 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z333,Z3637,Z333,Z333⟩,⟨(R u86 Z1123 86),(R (R Z5025 u56 56) u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1884,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z7526 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z471,Z3861,Z471,Z471⟩,⟨Z1218,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1218,Z1218⟩,⟨Z2054,(R (R Z6257 u16 16) u30 30),Z2054,Z2054⟩,(R Z2836 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3218 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),(R (R Z4634 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1420,Z5521,Z1420,Z1420⟩,⟨(R u107 Z2275 107),(R Z6920 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z193,Z3465,Z193,Z193⟩,⟨Z994,(R (R Z4911 u78 78) u96 96),Z994,Z994⟩,⟨Z1746,(R (R Z5698 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u49 Z2492 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z354,Z3684,Z354,Z354⟩,⟨(R u86 Z1141 86),(R Z5062 u78 78),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1950,(R Z5816 u126 126),Z1950,Z1950⟩,⟨Z2663,(R Z7633 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R Z507 u78 78),Z4054,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1278,Z5262,Z1278,Z1278⟩,⟨Z2093,Z6406,Z2093,Z2093⟩,Z2971⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3277 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R Z4716 u56 56) u120 120) u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1466,(R Z5546 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2312 45),Z7070,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z244,Z3525,Z244,Z244⟩,⟨Z1016,(R (R Z4948 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u43 Z1789 43),Z5726,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z382,Z3738,Z382,Z382⟩,⟨Z1157,(R Z5124 u78 78),Z1157,Z1157⟩,⟨Z1987,(R Z5850 u126 126),Z1987,Z1987⟩,⟨(R u113 Z2712 113),(R Z7703 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4170 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1310,(R (R Z5294 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2177,(R (R Z6534 u30 30) u92 92),Z2177,Z2177⟩,(R u43 Z3015 43)⟩⟩,⟨⟨⟨Z150,Z3345,Z150,Z150⟩,⟨(R u86 Z920 86),(R Z4774 u96 96),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5595,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2331 45),(R Z7141 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u86 Z289 86),Z3581,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1042,(R (R Z4998 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1858,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R (R Z7445 u92 92) u95 95),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z399,Z3810,Z399,Z399⟩,⟨Z1180,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1180,Z1180⟩,⟨Z2022,Z5978,Z2022,Z2022⟩,⟨(R u86 Z2770 86),(R Z7778 u30 30),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4308 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1343,Z5358,Z1343,Z1343⟩,⟨(R u43 Z2221 43),Z6787,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3143 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 Z663 109),(R Z4546 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1400,(R (R Z5399 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u43 Z2247 43),(R Z6852 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z181,Z3436,Z181,Z181⟩,⟨Z979,(R (R Z4872 u56 56) u120 120),Z979,Z979⟩,⟨(R u64 Z1632 64),(R Z5661 u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2435,(R (R Z7248 u30 30) u92 92),Z2435,Z2435⟩⟩,⟨⟨Z340,Z3653,Z340,Z340⟩,⟨(R u86 Z1127 86),Z5042,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1888,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R Z7534 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,⟨(R (R Z1225 u22 22) u56 56),Z5223,(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2062,Z6298,Z2062,Z2062⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3258 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z755,(R (R Z4660 u56 56) u120 120),Z755,Z755⟩,⟨Z1424,Z5529,Z1424,Z1424⟩,⟨Z2294,(R Z6962 u30 30),Z2294,Z2294⟩⟩,⟨⟨(R u1 Z200 1),Z3491,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z998,(R (R Z4919 u78 78) u126 126),Z998,Z998⟩,⟨Z1768,(R (R Z5704 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2502 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z360,Z3710,Z360,Z360⟩,⟨(R u86 Z1145 86),(R Z5070 u78 78),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1961,(R (R Z5828 u56 56) u120 120),Z1961,Z1961⟩,⟨Z2674,(R Z7647 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z512,(R Z4082 u96 96),Z512,Z512⟩,⟨Z1284,(R Z5266 u126 126),Z1284,Z1284⟩,⟨(R Z2100 u120 120),Z6422,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z2986⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4720 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1489 u30 30),Z5569,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2316 109),(R Z7086 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z258,Z3547,Z258,Z258⟩,⟨Z1022,Z4968,Z1022,Z1022⟩,⟨(R u107 Z1827 107),(R (R Z5739 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z7399,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z386,Z3758,Z386,Z386⟩,⟨Z1161,(R Z5135 u78 78),Z1161,Z1161⟩,⟨Z1992,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2719 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4182 u78 78) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1317,(R (R Z5303 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2202,(R Z6588 u30 30),Z2202,Z2202⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨Z159,Z3357,Z159,Z159⟩,⟨(R u86 Z926 86),(R Z4797 u126 126),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1576,(R (R Z5615 u96 96) u126 126),Z1576,Z1576⟩,⟨(R u45 Z2336 45),(R Z7176 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z305,Z3591,Z305,Z305⟩,⟨(R Z1064 u22 22),Z5007,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1866,(R Z5765 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z7454 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3817,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1187,Z1187⟩,⟨Z2035,(R Z5994 u30 30),Z2035,Z2035⟩,⟨Z2801,(R Z7784 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z609,(R (R Z4454 u56 56) u120 120),Z609,Z609⟩,⟨Z1353,Z5368,Z1353,Z1353⟩,⟨(R u107 Z2226 107),Z6800,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3100 u92 92) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z616 u92 92),(R Z4474 u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1360,(R Z5376 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z6820 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z165,Z3384,Z165,Z165⟩,⟨Z941,(R (R Z4845 u56 56) u120 120),Z941,Z941⟩,⟨Z1581,(R Z5645 u126 126),Z1581,Z1581⟩,⟨(R u109 Z2357 109),Z7191,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z318,Z3615,Z318,Z318⟩,⟨(R u86 Z1071 86),(R Z5013 u96 96),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1875,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z7459 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1197,(R Z5180 u78 78),Z1197,Z1197⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,Z2828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3153 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z693 u16 16),(R Z4572 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5410 u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u43 Z2252 43),Z6869,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z186,Z3455,Z186,Z186⟩,⟨Z986,(R Z4896 u126 126),Z986,Z986⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5670 u96 96) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u128 128),(R Z7261 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z347,Z3672,Z347,Z347⟩,⟨(R u86 Z1134 86),Z5048,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u109 Z1918 109),(R (R Z5803 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,(R (R Z7588 u30 30) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨(R u86 Z1239 86),(R (R Z5243 u56 56) u120 120),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2079,Z6332,Z2079,Z2079⟩,Z2947⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3265 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z776 u95 95),(R (R Z4696 u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1430,(R (R Z5538 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R Z7003 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1003,(R (R Z4933 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1775,(R Z5711 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z372,Z3719,Z372,Z372⟩,⟨Z1150,(R Z5085 u78 78),Z1150,Z1150⟩,⟨Z1970,Z5836,Z1970,Z1970⟩,⟨(R Z2680 u120 120),(R Z7656 u30 30),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4116 u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1301,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1301,Z1301⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2994 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3324,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1513 u95 95),(R (R Z5581 u56 56) u120 120),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 Z2324 109),(R Z7110 u95 95),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3566,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1034,Z4979,Z1034,Z1034⟩,⟨Z1841,(R (R Z5747 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2526 49),(R Z7424 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z391,Z3764,Z391,Z391⟩,⟨Z1166,(R Z5145 u78 78),Z1166,Z1166⟩,⟨Z2000,(R Z5866 u126 126),Z2000,Z2000⟩,⟨Z2734,(R (R Z7770 u30 30) u95 95),Z2734,Z2734⟩⟩,⟨⟨Z579,(R (R Z4237 u56 56) u120 120),Z579,Z579⟩,⟨(R Z1330 u30 30),(R Z5310 u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2211 43),Z6742,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3104 u92 92) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 Z625 45),(R (R Z4498 u56 56) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1365,(R (R Z5380 u96 96) u126 126),Z1365,Z1365⟩,⟨(R u107 Z2240 107),(R (R Z6839 u30 30) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z173,Z3395,Z173,Z173⟩,⟨Z960,(R (R Z4855 u56 56) u120 120),Z960,Z960⟩,⟨Z1585,(R Z5652 u126 126),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7206 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z329,Z3632,Z329,Z329⟩,⟨Z1083,(R Z5018 u96 96),Z1083,Z1083⟩,⟨Z1880,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1880,Z1880⟩,⟨(R u49 Z2588 49),Z7507,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3858,Z459,Z459⟩,⟨Z1206,(R (R Z5185 u78 78) u126 126),Z1206,Z1206⟩,⟨Z2050,Z6182,Z2050,Z2050⟩,Z2833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3183 u30 30),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,(R (R (R Z4576 u56 56) u96 96) u120 120),Z724,Z724⟩,⟨Z1417,(R Z5415 u126 126),Z1417,Z1417⟩,⟨(R u107 Z2272 107),Z6881,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z190,Z3462,Z190,Z190⟩,⟨Z991,(R Z4903 u126 126),Z991,Z991⟩,⟨Z1742,(R (R Z5689 u56 56) u120 120),Z1742,Z1742⟩,⟨(R Z2486 u128 128),(R (R Z7298 u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z351,Z3680,Z351,Z351⟩,⟨(R u86 Z1138 86),(R (R Z5053 u56 56) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1939,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1939,Z1939⟩,⟨(R Z2653 u56 56),(R Z7600 u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z501,(R (R Z4034 u56 56) u120 120),Z501,Z501⟩,⟨Z1257,Z5255,Z1257,Z1257⟩,⟨Z2086,(R Z6366 u30 30),Z2086,Z2086⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3271 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z821,(R (R (R Z4713 u56 56) u120 120) u126 126),Z821,Z821⟩,⟨Z1435,(R Z5542 u96 96),Z1435,Z1435⟩,⟨(R u45 Z2309 45),(R Z7045 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3519,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1007,(R Z4942 u96 96),Z1007,Z1007⟩,⟨Z1781,(R (R Z5715 u96 96) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R (R (R Z7362 u16 16) u30 30) u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3733,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1154,(R Z5109 u78 78),Z1154,Z1154⟩,⟨Z1982,(R (R Z5847 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u49 Z2694 49),(R (R Z7688 u30 30) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4146 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1306,(R (R Z5281 u56 56) u120 120),Z1306,Z1306⟩,⟨Z2172,Z6476,Z2172,Z2172⟩,(R Z2998 u126 126)⟩⟩,⟨⟨⟨Z141,Z3328,Z141,Z141⟩,⟨(R Z906 u22 22),(R Z4761 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1517,(R Z5586 u126 126),Z1517,Z1517⟩,⟨(R u109 Z2328 109),(R Z7138 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u86 Z283 86),Z3574,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1039 u92 92),Z4988,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1852,(R Z5752 u126 126),Z1852,Z1852⟩,⟨(R u49 Z2530 49),(R Z7435 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z396,Z3794,Z396,Z396⟩,⟨Z1175,(R (R Z5152 u78 78) u96 96),Z1175,Z1175⟩,⟨Z2018,(R (R (R Z5871 u56 56) u120 120) u126 126),Z2018,Z2018⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R Z7774 u30 30) u95 95),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4246 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1340,(R (R Z5348 u56 56) u120 120),Z1340,Z1340⟩,⟨(R u43 Z2216 43),Z6779,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3119 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 Z657 109),(R Z4508 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1382,Z5391,Z1382,Z1382⟩,⟨(R u43 Z2244 43),(R Z6849 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z178,Z3432,Z178,Z178⟩,⟨Z969,(R (R (R Z4864 u56 56) u96 96) u120 120),Z969,Z969⟩,⟨Z1591,Z5658,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7238 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z334,Z3639,Z334,Z334⟩,⟨(R u86 Z1124 86),(R (R Z5032 u56 56) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1885,(R Z5780 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R (R Z7531 u30 30) u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z472,Z3864,Z472,Z472⟩,⟨(R Z1222 u22 22),(R (R Z5190 u78 78) u126 126),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2056,(R (R Z6258 u16 16) u30 30),Z2056,Z2056⟩,(R Z2837 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3220 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z749 u16 16),(R (R Z4636 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1421,(R Z5522 u96 96),Z1421,Z1421⟩,⟨(R u107 Z2276 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z194,Z3467,Z194,Z194⟩,⟨Z995,(R Z4916 u78 78),Z995,Z995⟩,⟨Z1754,(R Z5700 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2493 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z356,Z3688,Z356,Z356⟩,⟨(R u86 Z1142 86),(R (R Z5063 u78 78) u96 96),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1955,(R (R Z5819 u56 56) u120 120),Z1955,Z1955⟩,⟨Z2668,(R Z7634 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R Z508 u78 78),Z4056,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1279,Z5263,Z1279,Z1279⟩,⟨(R Z2096 u120 120),(R Z6410 u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2975⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3280 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4717 u56 56) u120 120),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1477,(R (R (R Z5547 u56 56) u96 96) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R Z7073 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z247,Z3540,Z247,Z247⟩,⟨Z1018,Z4949,Z1018,Z1018⟩,⟨(R u107 Z1815 107),(R (R Z5728 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z383,Z3739,Z383,Z383⟩,⟨Z1158,(R (R Z5125 u78 78) u126 126),Z1158,Z1158⟩,⟨Z1988,(R (R Z5853 u56 56) u120 120),Z1988,Z1988⟩,⟨(R u113 Z2713 113),(R (R (R Z7733 u30 30) u92 92) u95 95),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1311,(R (R Z5299 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2178,(R Z6552 u92 92),Z2178,Z2178⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨Z152,Z3351,Z152,Z152⟩,⟨(R u86 Z922 86),(R Z4789 u96 96),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1573,(R Z5611 u96 96),Z1573,Z1573⟩,⟨(R u45 Z2333 45),(R Z7142 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u86 Z292 86),Z3582,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1056,Z4999,Z1056,Z1056⟩,⟨Z1859,(R Z5758 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z7448 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z400,Z3811,Z400,Z400⟩,⟨Z1181,(R (R Z5156 u78 78) u96 96),Z1181,Z1181⟩,⟨Z2028,Z5984,Z2028,Z2028⟩,⟨(R u86 Z2779 86),(R Z7779 u30 30),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z592,(R (R Z4406 u56 56) u120 120),Z592,Z592⟩,⟨Z1350,(R (R Z5359 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u43 Z2223 43),Z6788,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3145 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 Z664 109),(R Z4548 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5401 u126 126),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u43 Z2248 43),(R Z6853 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z182,Z3439,Z182,Z182⟩,⟨Z980,(R (R Z4879 u56 56) u120 120),Z980,Z980⟩,⟨(R u64 Z1634 64),Z5662,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u64 Z2452 64),(R (R Z7249 u92 92) u95 95),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z341,Z3654,Z341,Z341⟩,⟨(R u86 Z1128 86),(R (R Z5043 u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1889,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R Z7535 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z483,Z3874,Z483,Z483⟩,⟨(R (R Z1227 u22 22) u56 56),Z5224,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2064,Z6304,Z2064,Z2064⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3260 u95 95) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z772,(R (R Z4678 u56 56) u120 120),Z772,Z772⟩,⟨Z1425,(R Z5530 u126 126),Z1425,Z1425⟩,⟨(R u45 Z2297 45),(R Z6973 u30 30),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3493,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z999,Z4923,Z999,Z999⟩,⟨Z1769,(R Z5705 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R Z7332 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,Z3712,Z363,Z363⟩,⟨(R u86 Z1146 86),(R (R Z5071 u78 78) u126 126),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1962,(R Z5830 u126 126),Z1962,Z1962⟩,⟨(R Z2675 u120 120),(R (R Z7652 u30 30) u95 95),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4084 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1286,Z5267,Z1286,Z1286⟩,⟨(R Z2101 u120 120),Z6426,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4741 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1490 u30 30),(R (R Z5573 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2317 109),(R Z7098 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z262,Z3551,Z262,Z262⟩,⟨Z1025,(R Z4969 u96 96),Z1025,Z1025⟩,⟨(R u107 Z1828 107),Z5740,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z7401 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z387,Z3759,Z387,Z387⟩,⟨Z1162,(R (R Z5136 u78 78) u126 126),Z1162,Z1162⟩,⟨Z1993,(R (R Z5859 u56 56) u120 120),Z1993,Z1993⟩,⟨(R u113 Z2720 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,(R (R Z4184 u78 78) u126 126),Z559,Z559⟩,⟨Z1321,Z5304,Z1321,Z1321⟩,⟨Z2203,(R Z6593 u30 30),Z2203,Z2203⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨Z160,Z3359,Z160,Z160⟩,⟨(R u86 Z927 86),(R (R Z4822 u56 56) u120 120),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1577,(R (R Z5639 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u45 Z2337 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z307,Z3595,Z307,Z307⟩,⟨(R Z1065 u22 22),(R (R Z5008 u56 56) u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1867,(R (R Z5766 u96 96) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R Z7455 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3820,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1190,(R (R Z5170 u78 78) u126 126),Z1190,Z1190⟩,⟨Z2038,(R Z5995 u30 30),Z2038,Z2038⟩,⟨Z2807,(R Z7785 u30 30),Z2807,Z2807⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4456 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1354 u92 92),(R (R Z5369 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2228 107),Z6801,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3101 u92 92) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z617 u92 92),Z4494,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1361,(R Z5377 u96 96),Z1361,Z1361⟩,⟨(R u107 Z2234 107),Z6823,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z166,Z3392,Z166,Z166⟩,⟨Z957,Z4846,Z957,Z957⟩,⟨Z1582,(R (R Z5647 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u109 Z2360 109),(R Z7192 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z320,Z3616,Z320,Z320⟩,⟨(R u86 Z1072 86),(R Z5015 u96 96),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1876,(R Z5771 u96 96),Z1876,Z1876⟩,⟨Z2575,(R Z7492 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1198 u95 95),(R (R Z5181 u78 78) u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2047,(R Z6066 u30 30),Z2047,Z2047⟩,Z2829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3160 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R Z4573 u56 56) u96 96) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1412 u95 95),(R (R Z5412 u56 56) u120 120),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2269 107),Z6870,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z187,Z3456,Z187,Z187⟩,⟨Z988,(R (R Z4898 u56 56) u120 120),Z988,Z988⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5676 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,(R Z7263 u30 30),Z2483,Z2483⟩⟩,⟨⟨Z348,Z3674,Z348,Z348⟩,⟨(R u86 Z1135 86),(R Z5049 u126 126),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u109 Z1924 109),(R (R Z5807 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,(R (R Z7597 u30 30) u95 95),Z2648,Z2648⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨(R (R Z1252 u96 96) u120 120),Z5247,(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2080,Z6350,Z2080,Z2080⟩,Z2958⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3267 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z808,(R Z4704 u126 126),Z808,Z808⟩,⟨Z1431,Z5539,Z1431,Z1431⟩,⟨(R u45 Z2306 45),(R Z7004 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1004,Z4934,Z1004,Z1004⟩,⟨Z1778,(R Z5712 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2510 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3721,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1151,(R Z5106 u78 78),Z1151,Z1151⟩,⟨Z1975,(R Z5837 u126 126),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R Z7657 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4122 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1302,(R Z5274 u96 96),Z1302,Z1302⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6456 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2995 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3325,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z883,(R Z4754 u78 78),Z883,Z883⟩,⟨(R Z1514 u95 95),(R (R (R Z5582 u56 56) u120 120) u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 Z2325 109),(R Z7120 u95 95),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z273 u22 22),Z3569,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1036 u92 92),(R Z4981 u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1847,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R Z7425 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z392,Z3765,Z392,Z392⟩,⟨Z1167,(R (R Z5148 u78 78) u96 96),Z1167,Z1167⟩,⟨Z2006,(R Z5868 u126 126),Z2006,Z2006⟩,⟨Z2742,(R (R Z7771 u30 30) u95 95),Z2742,Z2742⟩⟩,⟨⟨Z581,(R (R Z4238 u56 56) u120 120),Z581,Z581⟩,⟨(R Z1333 u30 30),(R Z5312 u126 126),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2212 43),Z6758,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3105,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 Z627 45),(R (R Z4499 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1369,(R (R Z5386 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u107 Z2241 107),(R Z6842 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z175,Z3399,Z175,Z175⟩,⟨Z962,(R Z4857 u126 126),Z962,Z962⟩,⟨Z1586,(R Z5653 u96 96),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7218 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z331,Z3633,Z331,Z331⟩,⟨Z1094,(R (R Z5019 u96 96) u126 126),Z1094,Z1094⟩,⟨Z1882,(R Z5776 u96 96),Z1882,Z1882⟩,⟨(R u49 Z2591 49),(R Z7513 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z463,Z3859,Z463,Z463⟩,⟨Z1207,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1207,Z1207⟩,⟨Z2051,(R Z6242 u16 16),Z2051,Z2051⟩,(R Z2834 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),(R Z4586 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1418,(R Z5417 u126 126),Z1418,Z1418⟩,⟨(R u107 Z2273 107),(R Z6892 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z191,Z3463,Z191,Z191⟩,⟨Z992,(R Z4904 u78 78),Z992,Z992⟩,⟨Z1744,(R Z5691 u126 126),Z1744,Z1744⟩,⟨(R u49 Z2490 49),(R (R Z7299 u16 16) u95 95),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z352,Z3682,Z352,Z352⟩,⟨(R u86 Z1139 86),(R Z5054 u126 126),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1943,(R (R Z5813 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2654 u56 56),(R Z7601 u30 30),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z505,(R (R Z4036 u56 56) u120 120),Z505,Z505⟩,⟨Z1275,Z5257,Z1275,Z1275⟩,⟨Z2088,(R Z6368 u30 30),Z2088,Z2088⟩,Z2968⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3274 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R Z4714 u56 56) u120 120) u126 126),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1437,(R Z5543 u96 96),Z1437,Z1437⟩,⟨(R u45 Z2310 45),(R Z7056 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3521,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1008,Z4944,Z1008,Z1008⟩,⟨Z1782,Z5720,Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z380,Z3735,Z380,Z380⟩,⟨Z1155,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1155,Z1155⟩,⟨Z1985,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1985,Z1985⟩,⟨(R u49 Z2700 49),(R Z7695 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4150 u78 78) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1307,Z5286,Z1307,Z1307⟩,⟨Z2175,(R Z6497 u30 30),Z2175,Z2175⟩,Z2999⟩⟩,⟨⟨⟨Z146,Z3339,Z146,Z146⟩,⟨Z907,(R (R (R Z4764 u56 56) u78 78) u120 120),Z907,Z907⟩,⟨(R Z1518 u95 95),(R Z5588 u96 96),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2329,(R Z7139 u30 30),Z2329,Z2329⟩⟩,⟨⟨(R u86 Z285 86),Z3575,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1040 u92 92),(R Z4992 u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1853,(R Z5755 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z7442,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z397,Z3795,Z397,Z397⟩,⟨Z1177,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1177,Z1177⟩,⟨Z2020,Z5903,Z2020,Z2020⟩,⟨(R Z2759 u22 22),(R Z7776 u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z589,(R Z4248 u126 126),Z589,Z589⟩,⟨Z1341,(R Z5350 u126 126),Z1341,Z1341⟩,⟨(R u43 Z2217 43),Z6781,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3121 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 Z659 109),(R (R Z4538 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1383,(R (R Z5393 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u43 Z2245 43),(R Z6850 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z179,Z3433,Z179,Z179⟩,⟨Z970,(R Z4865 u96 96),Z970,Z970⟩,⟨Z1592,(R (R Z5659 u56 56) u120 120),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7239 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z335,Z3641,Z335,Z335⟩,⟨(R u86 Z1125 86),(R Z5034 u126 126),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1886,(R (R Z5781 u96 96) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2605 113),(R Z7532 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z5192 u78 78) u126 126),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2058,(R (R Z6259 u16 16) u30 30),Z2058,Z2058⟩,(R Z2838 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3237,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z750,(R Z4644 u126 126),Z750,Z750⟩,⟨Z1422,Z5527,Z1422,Z1422⟩,⟨(R u107 Z2277 107),(R Z6937 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3488,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z996,(R (R (R Z4917 u56 56) u78 78) u120 120),Z996,Z996⟩,⟨Z1755,(R (R Z5702 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z7317 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z357,Z3707,Z357,Z357⟩,⟨(R u86 Z1143 86),(R Z5067 u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1956,(R (R Z5824 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2669,(R (R Z7643 u30 30) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R Z510 u78 78),Z4078,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1281,(R (R Z5264 u56 56) u120 120),Z1281,Z1281⟩,⟨(R Z2098 u120 120),(R Z6414 u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z2976⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3283 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4718 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1487 u30 30),(R Z5548 u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2314 109),(R Z7074 u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z249,Z3545,Z249,Z249⟩,⟨Z1019,(R Z4950 u126 126),Z1019,Z1019⟩,⟨(R u107 Z1818 107),(R (R Z5734 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z384,Z3741,Z384,Z384⟩,⟨Z1159,(R (R Z5128 u78 78) u96 96),Z1159,Z1159⟩,⟨Z1990,Z5854,Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R (R Z7734 u30 30) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1315,Z5300,Z1315,Z1315⟩,⟨Z2179,(R Z6574 u30 30),Z2179,Z2179⟩,(R u43 Z3019 43)⟩⟩,⟨⟨⟨Z154,Z3352,Z154,Z154⟩,⟨Z923,Z4791,Z923,Z923⟩,⟨Z1574,(R (R (R Z5613 u56 56) u96 96) u120 120),Z1574,Z1574⟩,⟨(R u45 Z2334 45),(R Z7148 u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3585,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1057,Z5001,Z1057,Z1057⟩,⟨Z1862,(R (R Z5759 u96 96) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z7451 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z402,Z3813,Z402,Z402⟩,⟨Z1184,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1184,Z1184⟩,⟨Z2029,(R Z5992 u92 92),Z2029,Z2029⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7782 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z596,(R (R Z4408 u56 56) u120 120),Z596,Z596⟩,⟨Z1351,Z5360,Z1351,Z1351⟩,⟨(R u43 Z2224 43),Z6794,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 Z3147 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z665 u78 78),(R Z4566 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5404 u56 56) u120 120),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u43 Z2249 43),(R Z6857 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z183,Z3451,Z183,Z183⟩,⟨Z983,(R (R Z4885 u56 56) u120 120),Z983,Z983⟩,⟨(R u64 Z1643 64),(R Z5667 u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2457 u16 16),(R Z7255 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z343,Z3656,Z343,Z343⟩,⟨(R u86 Z1131 86),Z5044,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1890,(R (R Z5786 u96 96) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2616 113),(R Z7536 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z484,Z3875,Z484,Z484⟩,⟨(R u86 Z1228 86),(R Z5233 u126 126),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2067,(R Z6312 u92 92),Z2067,Z2067⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3261 u95 95) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z773 u95 95),(R (R Z4680 u56 56) u120 120),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1426,Z5531,Z1426,Z1426⟩,⟨(R u45 Z2298 45),(R (R Z6992 u30 30) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1000,Z4926,Z1000,Z1000⟩,⟨Z1771,(R Z5707 u126 126),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z365,Z3713,Z365,Z365⟩,⟨(R u86 Z1147 86),(R Z5075 u78 78),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1964,(R (R Z5832 u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2676 u120 120),(R Z7653 u30 30),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4106 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1287,(R Z5269 u96 96),Z1287,Z1287⟩,⟨Z2102,Z6430,Z2102,Z2102⟩,Z2988⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4743,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1497,(R (R Z5577 u56 56) u120 120),Z1497,Z1497⟩,⟨(R u109 Z2320 109),(R Z7099 u95 95),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z265,Z3553,Z265,Z265⟩,⟨Z1027,(R (R Z4975 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1833,(R (R Z5743 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z7402 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z388,Z3760,Z388,Z388⟩,⟨Z1163,(R (R Z5138 u78 78) u96 96),Z1163,Z1163⟩,⟨Z1994,(R (R Z5863 u56 56) u120 120),Z1994,Z1994⟩,⟨(R u113 Z2725 113),(R (R Z7738 u30 30) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z565,(R Z4186 u78 78),Z565,Z565⟩,⟨Z1322,(R (R Z5307 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2204,(R Z6722 u30 30),Z2204,Z2204⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨Z161,Z3372,Z161,Z161⟩,⟨(R u86 Z928 86),(R Z4824 u126 126),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1578,Z5640,Z1578,Z1578⟩,⟨(R u45 Z2338 45),(R Z7181 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z308,Z3596,Z308,Z308⟩,⟨(R Z1067 u22 22),Z5009,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1869,(R Z5767 u96 96),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R Z7456 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3821,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1193,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1193,Z1193⟩,⟨Z2041,(R Z5996 u30 30),Z2041,Z2041⟩,⟨(R Z2809 u56 56),(R Z7787 u30 30),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z613,(R Z4464 u126 126),Z613,Z613⟩,⟨(R Z1355 u92 92),Z5370,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2229 107),(R Z6809 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31565 ok31565)
