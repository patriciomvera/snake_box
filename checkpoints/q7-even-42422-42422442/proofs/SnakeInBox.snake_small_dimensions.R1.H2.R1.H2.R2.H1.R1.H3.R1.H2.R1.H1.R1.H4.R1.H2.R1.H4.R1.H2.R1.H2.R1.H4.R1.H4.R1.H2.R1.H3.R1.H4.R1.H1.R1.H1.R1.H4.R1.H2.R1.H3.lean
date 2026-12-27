import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 112160789856286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575931) (lf 828737101985054728) (lf 4362575931) (lf 4362575931)) (node (lf 1728667) (lf 8781415881189735350308) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111943) (lf 783720904101576748) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884532267570048622626) (lf 7600878309163263246382) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362592305) (lf 9445588724443871952904) (lf 4362592305) (lf 4362592305)) (node (lf 16577781927) (lf 7010564480006927826982) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 6715398548333900709904) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 8265069192104676802624) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 114354578391052) (lf 1663051) (lf 1663051)) (node (lf 17248919785) (lf 846774590507466800) (lf 17248919785) (lf 17248919785))) (node (node (lf 119307280490633) (lf 9371729699350954491928) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957911) (lf 1004400584444756004) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 7674692289463813898254) (lf 123709085556937) (lf 123709085556937)) (node (lf 3219847) (lf 9445579743632896262200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 127004935774343) (lf 8264925063722461151272) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823350956091) (lf 6125057697579801018376) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 7674647265562168016932) (lf 778319) (lf 778319))) (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 14228504622) (lf 26941055131685) (lf 26941055131685)) (node (lf 140750441922744) (lf 1062927584632881164) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315742763) (lf 8781496947082539794470) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435957257) (lf 9371783738148436525072) (lf 5435957257) (lf 5435957257)) (node (lf 26941189333009) (lf 14228750412) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306155323595) (lf 1044936275599491084) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114783975) (lf 882808885621522480) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 112160387203096) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651826838) (lf 950362886608748582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 8707601874500905631764) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293455) (lf 9445795916415010439224) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 8265042157312772997160) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216607263) (lf 765686706665242632) (lf 69823216607263) (lf 69823216607263)) (node (lf 876647) (lf 8560136017098110894116) (lf 876647) (lf 876647))) (node (node (lf 9887797121270329483268) (lf 6862873421732043227152) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538124849165) (lf 123157516910646) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412634141899923931268) (lf 855774093314916364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726061) (lf 1044928579018031146) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220629) (lf 113259361976336) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 122604673695752) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858300559) (lf 1153035862406725644) (lf 114912858300559) (lf 114912858300559)) (node (lf 892989) (lf 1153049056546455600) (lf 892989) (lf 892989))) (node (node (lf 105014031999119) (lf 94568603549726) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565532897448) (lf 127558314950704) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728663) (lf 7674647256766074994708) (lf 1728663) (lf 1728663)) (node (lf 3326247) (lf 8781713131959281877052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 918841536031588368) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 102266124582956) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866527) (lf 6936804508817045258248) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241445) (lf 6567806593440074252326) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124972175) (lf 9371657637358869921808) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026184060971) (lf 9371873833230728282170) (lf 61026184060971) (lf 61026184060971)) (node (lf 110514274869385) (lf 1153012772662198284) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 7674692304856976687146) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546515) (lf 8264852997332330070040) (lf 10671546515) (lf 10671546515)) (node (lf 466981) (lf 122607894986764) (lf 466981) (lf 466981)) (node (lf 53331750412305) (lf 6789167509130851991566) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445881521099734106334) (lf 9445579740334361378866) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 303139) (lf 954865386187603998) (lf 303139) (lf 303139)) (node (lf 138001528627387) (lf 1153044112502423608) (lf 138001528627387) (lf 138001528627387)) (node (lf 14564270233) (lf 6567788577942053109796) (lf 14564270233) (lf 14564270233)) (node (lf 3277113) (lf 9445777915210640457808) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 9371873817837565493278) (lf 30239724216359) (lf 30239724216359)) (node (lf 532541) (lf 1044909887320064008) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 846766893926055972) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001325701) (lf 918828892922937388) (lf 92919001325701) (lf 92919001325701)) (node (lf 96218878664843) (lf 7084387489496965791790) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362543153) (lf 8707800026287440527368) (lf 4362543153) (lf 4362543153)) (node (lf 197919140266056) (lf 6936804525309719674918) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1140973577) (lf 95667175669776) (lf 1140973577) (lf 1140973577)) (node (lf 105015105872015) (lf 14228652096) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 140746078683148) (lf 13758980235) (lf 13758980235)) (node (lf 140753462198504) (lf 1062947375842476080) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 972861642219094152) (lf 8264979098121896673304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107859607) (lf 950373881590972452) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432081) (lf 9445579720543152078862) (lf 14027432081) (lf 14027432081)) (node (lf 3211529) (lf 8781505964177399201848) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 100066832859176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356146207) (lf 6789140484234552836104) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827023) (lf 9445534696641506197540) (lf 1827023) (lf 1827023))) (node (node (lf 10403045515) (lf 13691805772) (lf 10403045515) (lf 10403045515)) (node (lf 33538124898341) (lf 7084387493895012302902) (lf 33538124898341) (lf 33538124898341)) (node (lf 1630403) (lf 765693303332175884) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 8560226090190170095654) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731948680) (lf 8265006115321614434320) (lf 9731948680) (lf 9731948680)) (node (lf 35737416572945) (lf 1008922878588747854) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960629957) (lf 882808885621522444) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056315) (lf 1071960072789655600) (lf 2056315) (lf 2056315))) (node (node (lf 12684845205) (lf 9371954879332323426328) (lf 12684845205) (lf 12684845205)) (node (lf 3825655849) (lf 950357389318963242) (lf 3825655849) (lf 3825655849)) (node (lf 729159) (lf 765693303735009300) (lf 729159) (lf 729159)) (node (lf 3408159) (lf 9445588753031174275132) (lf 3408159) (lf 3408159)))) (node (node (node (lf 882795696851320965) (lf 3391869) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 31339370061861) (lf 954875282463490088) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200686117051) (lf 9445498652451324379144) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990885) (lf 8707718976887310499876) (lf 1990885) (lf 1990885))) (node (node (lf 43433863553039) (lf 7600743184681767469072) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915460059301) (lf 7600923351756606799930) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893181639) (lf 1062939679260966924) (lf 13893181639) (lf 13893181639)) (node (lf 1067481769849749676) (lf 7010564482205951082538) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876933) (lf 9371954874934276915216) (lf 10268876933) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 1004417075240370184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 1153051255569743884) (lf 131405532717199) (lf 131405532717199)) (node (lf 115457138711704186634747998) (lf 6936804531906789441586) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 999903581552427150) (lf 7527055295275178770462) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105565532782744) (lf 1004403883919212594) (lf 105565532782744) (lf 105565532782744)) (node (lf 1630359) (lf 7231952420594004721684) (lf 1630359) (lf 1630359)) (node (lf 3309867) (lf 8560172060188781084734) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 774708756306296856) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 954873083708637228) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200551768223) (lf 8560117987306438590472) (lf 140200551768223) (lf 140200551768223)) (node (lf 1062977070777794724) (lf 8560054953404329705510) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 113811198697611) (lf 7084306408210998558736) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637904994319) (lf 139650460008506) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455598217) (lf 846770192460890124) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718383) (lf 9445579735936314867754) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282159239) (lf 8264898033328603856920) (lf 12282159239) (lf 12282159239)) (node (lf 499733) (lf 950362884998135822) (lf 499733) (lf 499733)) (node (lf 53331750363153) (lf 855761998687109134) (lf 53331750363153) (lf 53331750363153)) (node (lf 9408965512754617893054) (lf 8781587025672157134898) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351843) (lf 7379562407478526738462) (lf 1351843) (lf 1351843)) (node (lf 138001394393259) (lf 1062972120223285308) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 8560036937906308562980) (lf 1007643) (lf 1007643)) (node (lf 3506491) (lf 9445804952201567518828) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 9371954882630858309662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559227) (lf 6936615357632695353352) (lf 12953559227) (lf 12953559227)) (node (lf 761933) (lf 1044925280483147812) (lf 761933) (lf 761933))) (node (node (lf 110512261177481) (lf 819750800632234030) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816082649227) (lf 8264979110216524578862) (lf 102816082649227) (lf 102816082649227)) (node (lf 96718788228421268288241712) (lf 738668406630367244) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638257865) (lf 8560118003799113007142) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 7600878292670588829712) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176664260774) (lf 8265060189303468556360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8634004080183119200394) (lf 936846584397053964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140753327947984) (lf 855785088431358000) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1269787) (lf 7600923333064909127704) (lf 1269787) (lf 1269787)) (node (lf 135802505322675) (lf 1062965521542905892) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101206673) (lf 6125057704176870785044) (lf 15101206673) (lf 15101206673)) (node (lf 3326217) (lf 8781532985775163473976) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 9371783751342576058408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576148511) (lf 8707601867903835865096) (lf 34638576148511) (lf 34638576148511)) (node (lf 8657838161) (lf 7674674287159932289060) (lf 8657838161) (lf 8657838161))) (node (node (lf 13624500363) (lf 1736899) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 954868686333149238) (lf 59927477723179) (lf 59927477723179)) (node (lf 1459205866317692932) (lf 1062930883167813644) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040943787) (lf 9445777892120896274470) (lf 16040943787) (lf 16040943787))) (node (node (lf 13959831688) (lf 7600959357463881646096) (lf 13959831688) (lf 13959831688)) (node (lf 11215908654132681342992) (lf 15034122336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062970472298815690) (lf 1071960072789655564) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17114816755) (lf 1062957271447273520) (lf 17114816755) (lf 17114816755))) (node (node (lf 120958896783508) (lf 7084306415907579953182) (lf 120958896783508) (lf 120958896783508)) (node (lf 4362543129) (lf 950373881993625642) (lf 4362543129) (lf 4362543129)) (node (lf 974871) (lf 9445498659048394145812) (lf 974871) (lf 974871)) (node (lf 3195173) (lf 8781532987974186729532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999397) (lf 14228455464) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691307167) (lf 936823494652854280) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892547) (lf 8560226089090658467876) (lf 1892547) (lf 1892547))) (node (node (lf 81605370723245044590043146) (lf 6346391609265000529936) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 103365704237220) (lf 9371810782835944980538) (lf 103365704237220) (lf 103365704237220)) (node (lf 13893165191) (lf 91262686642188) (lf 13893165191) (lf 13893165191)) (node (lf 69826438094895) (lf 6936804527508742930474) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954846693886673028) (lf 6420178589958019465240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094058533) (lf 116009482878988) (lf 4094058533) (lf 4094058533)) (node (lf 8781650092566125265038) (lf 738668407435853838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 115457101795695841518534718) (lf 8560118010396182773810) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509813785) (lf 6863008537417445982238) (lf 6509813785) (lf 6509813785)) (node (lf 33539064487979) (lf 1044957721042681906) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 8707709960891962720276) (lf 6510288969) (lf 6510288969)) (node (lf 3244337) (lf 9445777905315035807806) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79790579942186610048679940) (lf 10200834072) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 828755251310133384) (lf 112161729380396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9371810785588751483038) (lf 7674692286165279014920) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449927719) (lf 828753594659766310) (lf 7449927719) (lf 7449927719))) (node (node (lf 113811198828687) (lf 9371702673355143708688) (lf 113811198828687) (lf 113811198828687)) (node (lf 25841409253391) (lf 8265042170506912530496) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 1044928579017981964) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773255855) (lf 9445615764733333897258) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1677893641) (lf 94568200896536) (lf 1677893641) (lf 1677893641)) (node (lf 34638441930791) (lf 1062965520469164052) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 6936777490517815869454) (lf 123709085573325) (lf 123709085573325)) (node (lf 8657838145) (lf 9445795913116475555890) (lf 8657838145) (lf 8657838145))) (node (node (lf 1351717) (lf 8265006123018195828766) (lf 1351717) (lf 1351717)) (node (lf 138001260109995) (lf 1153044112770859068) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 6567806592340562624548) (lf 1810635) (lf 1810635)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 6715398561528040243240) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 666607514862911496) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 6789203550022498926628) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454313395251101828) (lf 13087653934) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633859947400709554314) (lf 954868685796278318) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197728441) (lf 828740400519954444) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638012073) (lf 7231970444888118886438) (lf 15638012073) (lf 15638012073))) (node (node (lf 3288473613) (lf 7527109330774125920272) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 123158724870216) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388872717) (lf 1153019369732063244) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 1062950674377408560) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 954873082366459928) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 1153044111160246308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 6789140490831622602772) (lf 1990867) (lf 1990867)) (node (lf 3293453) (lf 9445669815625443835960) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 8265006128515753967656) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705567) (lf 6936723444023752441864) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 9445561718239270469668) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9887797105876965343236) (lf 5829855753602429288464) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59926672416805) (lf 8265042165009354391606) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 90163174998028) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 846770192460939306) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 8265060158517142978576) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 950349690455752712) (lf 3959873587) (lf 3959873587)) (node (lf 61028331806735) (lf 1062957271447273484) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250171) (lf 1071971067906097200) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 8264898036627138740254) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 1153037514493132842) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023641) (lf 1153002877057630228) (lf 2023641) (lf 2023641)) (node (lf 3162407) (lf 9445669817824467091516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 7527055302971760164908) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309471) (lf 6936777487219280986120) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 9445777891021384646692) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 7526983229984559317008) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 8265060181606887161914) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 882796790993436684) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 8707691958588081111082) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268893331) (lf 7379409281792660979736) (lf 10268893331) (lf 10268893331)) (node (lf 417829) (lf 14160363532) (lf 417829) (lf 417829)) (node (lf 53331750412365) (lf 8707601871202370748430) (lf 53331750412365) (lf 53331750412365)) (node (lf 141304358953151) (lf 7231970451485188653106) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4362280977) (lf 9371765731446508404766) (lf 4362280977) (lf 4362280977)) (node (lf 94905178124558541550665754) (lf 1004407182856798264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 9445615752638705991700) (lf 14564368585) (lf 14564368585)) (node (lf 3408183) (lf 9445777908613570691140) (lf 3408183) (lf 3408183)))) (node (node (node (lf 84122371432583) (lf 10940039198) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936279962452104) (lf 139649520484396) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 35738356260913) (lf 9445579717244617195528) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257831) (lf 1062940778772693030) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842271574581174410) (lf 7379472327789397770256) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61027123585063) (lf 8265060184905422045248) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560226109437932765320) (lf 101158828245004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960209) (lf 8781695107665167712298) (lf 16040960209) (lf 16040960209))) (node (node (lf 84122774184073) (lf 7084333434206809341976) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 1004396186398179364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027448521) (lf 8560117990604973473806) (lf 14027448521) (lf 14027448521)) (node (lf 17248821441) (lf 7674692312553558081592) (lf 17248821441) (lf 17248821441))) (node (node (lf 125905692598437) (lf 7600959365160463040542) (lf 125905692598437) (lf 125905692598437)) (node (lf 9224227824150619963546) (lf 738665108095467528) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056415) (lf 7231889378995314442276) (lf 2056415) (lf 2056415)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 90117) (lf 90117)) (node (lf 1026913085091496068) (lf 9371864810638310735902) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4094124077) (lf 846751500762972168) (lf 4094124077) (lf 4094124077)) (node (lf 2056395) (lf 9445498667844487168036) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432581) (lf 819749701120606252) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 954863188238057518) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 70922862583857) (lf 7674728314962298044424) (lf 70922862583857) (lf 70922862583857)) (node (lf 15503777959) (lf 8560090982201348735014) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973581) (lf 7084333429808762830864) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 113262583201856) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302231115) (lf 127550328537100) (lf 5302231115) (lf 5302231115)) (node (lf 15906709713) (lf 855781789896425520) (lf 15906709713) (lf 15906709713))) (node (node (lf 119309428007061) (lf 7084369463003828371480) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669491) (lf 950360687451242532) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432137) (lf 8560136005003482988558) (lf 14027432137) (lf 14027432137)) (node (lf 3252619) (lf 7231979461982978293816) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 95668786282536) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356211759) (lf 6272631650169745866760) (lf 35738356211759) (lf 35738356211759)) (node (lf 1040479) (lf 8560090981101837107236) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350187) (lf 123156980039726) (lf 33538393350187) (lf 33538393350187)) (node (lf 140750441906360) (lf 1071934784021839884) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449960491) (lf 9445579733737291612198) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398537) (lf 7379562399781945344016) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622097) (lf 123158993305676) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871749) (lf 1062950674377408524) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114783927) (lf 936852081955274800) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550660251) (lf 113259898847256) (lf 12550660251) (lf 12550660251)) (node (lf 9076653868811560468630) (lf 1153044111294464038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990910679573217428) (lf 9445471637450629873684) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3424537) (lf 9445804923614265196600) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 109962437656616) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405495) (lf 6936741458422261956616) (lf 106115691405495) (lf 106115691405495)) (node (lf 1594332549051072546) (lf 8707709969688055742500) (lf 1594332549051072546) (lf 1594332549051072546))) (node (node (lf 1171471) (lf 7084234350616960499728) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 9371954895824997842998) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670170696942895236) (lf 882795691481792524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676941) (lf 1062942977795948586) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876947) (lf 9371873810140984098832) (lf 10268876947) (lf 10268876947)) (node (lf 1089973376620322978) (lf 950362884595482632) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858267791) (lf 1062977062656868364) (lf 114912858267791) (lf 114912858267791)) (node (lf 14020102023849020457020) (lf 1071986461069115440) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 999886538786652302) (lf 6715398556030482104350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105565532897432) (lf 140751649374256) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827015) (lf 8707664924895688933396) (lf 1827015) (lf 1827015)) (node (lf 3162411) (lf 9445795918614033694780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 105564659515436) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015642808479) (lf 7010591485112017682440) (lf 105015642808479) (lf 105015642808479)) (node (lf 15906676933) (lf 6789167522324991524902) (lf 15906676933) (lf 15906676933))) (node (node (lf 113811198713999) (lf 6420223621556246741008) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637904994343) (lf 14228602938) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455614601) (lf 93461709930508) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 8560136020396645777450) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 86871619387416) (lf 12282159251) (lf 12282159251)) (node (lf 466965) (lf 116011093688332) (lf 466965) (lf 466965)) (node (lf 53331750395977) (lf 6936741461720796839950) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445881521099733975230) (lf 8781505960878864318514) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 8264979101420431556638) (lf 319523) (lf 319523)) (node (lf 103916399648939) (lf 950367286131720252) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008925627771322520) (lf 6789149506826970382372) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3359035) (lf 9445795929609149972560) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1008922875367522334) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575917) (lf 1062924286097981448) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 855774093315014692) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 11544059948) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204361732267) (lf 7527109347266800336942) (lf 129204361732267) (lf 129204361732267)) (node (lf 70922862534705) (lf 8781587002582412951560) (lf 70922862534705) (lf 70922862534705)) (node (lf 197919140266024) (lf 7010591501604692099110) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 26939175854089) (lf 9371729694952907980816) (lf 26939175854089) (lf 26939175854089)) (node (lf 131404458746023) (lf 123158187999296) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772278987) (lf 828760191729549324) (lf 15772278987) (lf 15772278987)) (node (lf 130857723298000) (lf 1071954575231434800) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 972878684850667668) (lf 102264782405656) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802102669479) (lf 1004417077119418404) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206729) (lf 9445588727742406836238) (lf 15101206729) (lf 15101206729)) (node (lf 3227913) (lf 9445588750832151019576) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 9371765736944066543656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823350956079) (lf 6936714436824497684488) (lf 69823350956079) (lf 69823350956079)) (node (lf 2089183) (lf 6936804524210208047140) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 13826023502) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 8264979114614571089974) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 81367081844748) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 8781587019075087368230) (lf 15906726059) (lf 15906726059))) (node (node (lf 114358941237384) (lf 105562780467216) (lf 114358941237384) (lf 114358941237384)) (node (lf 91880723694654925561987088) (lf 14228766798) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854109071898132676) (lf 936852081955274764) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1040507) (lf 1153024867290284080) (lf 1040507) (lf 1040507))) (node (node (lf 14832607381) (lf 139648178307096) (lf 14832607381) (lf 14832607381)) (node (lf 3825655833) (lf 950360687853895722) (lf 3825655833) (lf 3825655833)) (node (lf 974937) (lf 6567806583544469602324) (lf 974937) (lf 974937)) (node (lf 3473695) (lf 7674728343549600366652) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 112161460944936) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691372719) (lf 828737101985349640) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876163) (lf 8781505953182282924068) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 8264825971336519286800) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739125925) (lf 954868686601584698) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503794375) (lf 1071946878649925644) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 8560090984400371990570) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 139647641436176) (lf 14295441557) (lf 14295441557)) (node (lf 4094107699) (lf 1044951121154342920) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092566125297862) (lf 1153052355081388044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 115457138711704186634616894) (lf 7010591508201761865778) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140077751713934) (lf 8264925058224903012382) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 950367285460631602) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 7674674278363839266836) (lf 2023575) (lf 2023575)) (node (lf 3326251) (lf 9445615775728450175038) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 878296495538143256) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 8265042159511796252716) (lf 128105521160357) (lf 128105521160357)) (node (lf 7084410014100092207262) (lf 8707691939896383438856) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 8707628905994274553894) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 7527028265980833103888) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123601455) (lf 7527172407557188288576) (lf 61027123601455) (lf 61027123601455)) (node (lf 119310502109321) (lf 855777391849848844) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040714415) (lf 8707718980185845383210) (lf 16040714415) (lf 16040714415))) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 303125) (lf 950352989795991572) (lf 303125) (lf 303125)) (node (lf 12396576851988690042896) (lf 936826793187737614) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105473) (lf 9445669812326908952626) (lf 2105473) (lf 2105473))) (node (node (lf 1368227) (lf 7527136360068471586846) (lf 1368227) (lf 1368227)) (node (lf 105015911276715) (lf 1153024867290472508) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 8707610890496253411364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 139648580960286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685107373) (lf 7674485120582419595272) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 1062939679261065252) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261243017) (lf 878301994572759086) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 102266258800686) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691421881) (lf 747675606019325964) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638257833) (lf 8781478932684030279718) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140957193) (lf 8264961079325340647440) (lf 1140957193) (lf 1140957193)) (node (lf 1071952929991475342) (lf 112163608428616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 1044932977064558604) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 882806686598234160) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 954868684319883288) (lf 3959676955) (lf 3959676955)) (node (lf 100617327796375) (lf 1062972118612672548) (lf 100617327796375) (lf 100617327796375)) (node (lf 8265082710607389065360) (lf 6272631656766815633428) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178765) (lf 9445615772429915291704) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 7379562412976084877352) (lf 1384489) (lf 1384489)) (node (lf 69823216705591) (lf 9445471630853560107016) (lf 69823216705591) (lf 69823216705591)) (node (lf 106390194929471084095537232) (lf 8560118002699601379364) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 909820593553129611) (lf 15033720928) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 59926403964941) (lf 8265006136212335362102) (lf 59926403964941) (lf 59926403964941)) (node (lf 1459208065340948484) (lf 1153002877057400844) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16846250155) (lf 9445795906519405789222) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 8265042144118633463824) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681310224) (lf 17047388286) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1062970472097464516) (lf 1153024867290284044) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114816747) (lf 1153029265336860720) (lf 17114816747) (lf 17114816747))) (node (node (lf 14765490330) (lf 7379454321087469649950) (lf 14765490330) (lf 14765490330)) (node (lf 3825541145) (lf 1044951123436044330) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 801722100888240148) (lf 1777875) (lf 1777875)) (node (lf 3227941) (lf 9445615774628938547260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 123156577386536) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117039) (lf 1044909887320358920) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990891) (lf 8781587017975575740452) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 6862900443329807499280) (lf 87420906365067) (lf 87420906365067)) (node (lf 129753983303844) (lf 8265042167208377647162) (lf 129753983303844) (lf 129753983303844)) (node (lf 15503777927) (lf 801731996492808204) (lf 15503777927) (lf 15503777927)) (node (lf 13503584176538450182190) (lf 7010591503803715354666) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 2080579607) (lf 6715326495137909162008) (lf 2080579607) (lf 2080579607)) (node (lf 4094058517) (lf 122606552645644) (lf 4094058517) (lf 4094058517)) (node (lf 8781650092016033906830) (lf 6567779558648170446862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141304358985975) (lf 8707691962986127622194) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 4362330129) (lf 7084369466302363254814) (lf 4362330129) (lf 4362330129)) (node (lf 34638576115755) (lf 1062965522482430002) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 9445579723841686962196) (lf 6510288921) (lf 6510288921)) (node (lf 3309873) (lf 9445795919713545322558) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 10939990040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 8265069181109560524844) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9371810785588483047582) (lf 8560136001704948105224) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040927463) (lf 846767993437683750) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 6420241635954756255760) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049810471) (lf 109964048269376) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 1062942977795899404) (lf 128107668906121) (lf 128107668906121)) (node (lf 9372022478413690945710) (lf 8560226092389193351210) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3825410069) (lf 9371720692151699734552) (lf 3825410069) (lf 3825410069)) (node (lf 34638307680295) (lf 1153044110086504468) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448525) (lf 8781451897892126474254) (lf 14027448525) (lf 14027448525)) (node (lf 17249067233) (lf 9445804920315730313266) (lf 17249067233) (lf 17249067233))) (node (node (lf 3020234789) (lf 105563719991326) (lf 3020234789) (lf 3020234789)) (node (lf 7010609527555859234970) (lf 1153044112905076798) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056413) (lf 6789167521225479897124) (lf 2056413) (lf 2056413)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 6862972514117985091624) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244535) (lf 7674512142180183867400) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 6936777502612443775012) (lf 1810645) (lf 1810645))) (node (node (lf 7379454317793297612932) (lf 12215148598) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 8265006131814288850990) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115624304824) (lf 846754799297871884) (lf 106115624304824) (lf 106115624304824)) (node (lf 1049465172316979368) (lf 7674692302657953431590) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957261) (lf 7600896307069098344464) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 9371954905720602493000) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 846777889042399244) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523800631) (lf 1071957873766367280) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 8265042148516679974936) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 950352991003951142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 6936714443421567451156) (lf 1728659) (lf 1728659)) (node (lf 3326221) (lf 8781695115361749106744) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 105564391079976) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638307647519) (lf 7674593206973476683784) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564942040) (lf 7010609514903689986084) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017446539126980612) (lf 6198790635077291409424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 8265060179407863906358) (lf 33538393350157) (lf 33538393350157)) (node (lf 125907840311429) (lf 801730896981164044) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315497005) (lf 855777391849898026) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 112159850332176) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 1004392885984198664) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 1153029265336860684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144052310303654074) (lf 1153035862406725680) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 4228112399) (lf 92369580261406) (lf 4228112399) (lf 4228112399)) (node (lf 101717107875993) (lf 116010825220144) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777815) (lf 6789203541226405904404) (lf 1777815) (lf 1777815)) (node (lf 3211559) (lf 8707908141265799938108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 7600842279266732589100) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200551866551) (lf 7010564463514253410312) (lf 140200551866551) (lf 140200551866551)) (node (lf 8929278100447367282850) (lf 9445795905419894161444) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 7600770206279531741200) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349415) (lf 9371864826031473524794) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 1044926379994693644) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718443) (lf 9445561721537805353002) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671562903) (lf 7526983234382605828120) (lf 10671562903) (lf 10671562903)) (node (lf 417813) (lf 14965669900) (lf 417813) (lf 417813)) (node (lf 44535523155985) (lf 6789149494732342476814) (lf 44535523155985) (lf 44535523155985)) (node (lf 141304358887615) (lf 7674692309255023198258) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509764625) (lf 7084387480700872769566) (lf 6509764625) (lf 6509764625)) (node (lf 94905178124558541550600218) (lf 1044957721445335096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 9445795896623801139220) (lf 14564368537) (lf 14564368537)) (node (lf 3424567) (lf 9445795923012080205892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92918464454791) (lf 13087522846) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 6863008546213539004462) (lf 1400875) (lf 1400875)) (node (lf 4362592317) (lf 7231979435594699227144) (lf 4362592317) (lf 4362592317)) (node (lf 16577847527) (lf 1153012772662280230) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842271574581174406) (lf 7527046280379342618640) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026049777679) (lf 112163071557696) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 103358119936012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17248936169) (lf 9445777894319919530026) (lf 17248936169) (lf 17248936169))) (node (node (lf 101715094462613) (lf 7527055291976643887128) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 116009482977316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206735) (lf 8707691943194918322190) (lf 15101206735) (lf 15101206735)) (node (lf 141304291655872) (lf 8560136028093227171896) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 125905424130181) (lf 8265042151815214858270) (lf 125905424130181) (lf 125905424130181)) (node (lf 9224218816401005428890) (lf 747672307484426248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826971) (lf 7674611236765148987428) (lf 1826971) (lf 1826971)) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 1026915284114751620) (lf 8265069173412979130398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 499771) (lf 855758700151930888) (lf 499771) (lf 499771)) (node (lf 1663131) (lf 801730896981262372) (lf 1663131) (lf 1663131))) (node (node (lf 92918464454789) (lf 837764099630121004) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 8264961095818015064110) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362575929) (lf 9445615746041636225032) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266164902) (lf 8781451911086266007590) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 7527055287578597376016) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458746027) (lf 9371873836529263165504) (lf 131404458746027) (lf 131404458746027)) (node (lf 13893214411) (lf 129749620228108) (lf 13893214411) (lf 13893214411)) (node (lf 17248919761) (lf 936846584397054000) (lf 17248919761) (lf 17248919761))) (node (node (lf 119309428007049) (lf 8264961083723387158552) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091751) (lf 1004403882979688484) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206733) (lf 8707709957593427836942) (lf 15101206733) (lf 15101206733)) (node (lf 3350935) (lf 7674701319752812838968) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 9371729708147047514152) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211743) (lf 738665108900970504) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 8707664933691781955620) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 13087801408) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 9371954891426951331886) (lf 26941055131661) (lf 26941055131661)) (node (lf 565315) (lf 1152999578522468364) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 9445588740936546369574) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219409) (lf 7527136352371890192400) (lf 5436219409) (lf 5436219409)) (node (lf 26941055115281) (lf 9371954907919625748556) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306155323589) (lf 1071957873766367244) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 1044938474622779440) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 14228324376) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 116009885630506) (lf 1515577) (lf 1515577)) (node (lf 972894631594852500) (lf 6567788569145960087572) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3490073) (lf 8707718990081450033212) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 9371846801737359360040) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405487) (lf 7674611221371986198536) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892581) (lf 8781496945983028166692) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 7379382255796850196496) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 139650191573046) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 936838887815544844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 1153014971685535786) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 14228258832) (lf 117108257235091) (lf 117108257235091)) (node (lf 1089971177395601554) (lf 950367282642059272) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405666967695) (lf 1153049056546455564) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089087) (lf 1153051255569743920) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552459926) (lf 6862972508620426952734) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717040758936) (lf 140752454680624) (lf 101717040758936) (lf 101717040758936)) (node (lf 1826967) (lf 9445534687845413175316) (lf 1826967) (lf 1826967)) (node (lf 3195179) (lf 9445804925813288452156) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 9664225296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 7527172396562072010796) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551833775) (lf 7231952413996934955016) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906676901) (lf 6936741474914936373286) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 6715371526736136437776) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 123157785346106) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 801734195516096524) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 8707709972986590625834) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546503) (lf 6420223625954293252120) (lf 10671546503) (lf 10671546503)) (node (lf 4093943829) (lf 140752454680588) (lf 4093943829) (lf 4093943829)) (node (lf 44535388905489) (lf 828740400520232974) (lf 44535388905489) (lf 44535388905489)) (node (lf 9445881521099197104318) (lf 9445588747533616136242) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 352291) (lf 102265185058846) (lf 352291) (lf 352291)) (node (lf 138001394393267) (lf 1044951124644003900) (lf 138001394393267) (lf 138001394393267)) (node (lf 761883) (lf 6936723459416915230756) (lf 761883) (lf 761883)) (node (lf 3391803) (lf 9445795942803289505896) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 14228373534) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 499757) (lf 1152996279987568648) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 882795691481890852) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001391241) (lf 13087637548) (lf 92919001391241) (lf 92919001391241)) (node (lf 102815948431499) (lf 7600896323561772761134) (lf 102815948431499) (lf 102815948431499)) (node (lf 8657575993) (lf 9445795890026731372552) (lf 8657575993) (lf 8657575993)) (node (lf 1621353597059530792) (lf 7231952430489609371686) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 44531361898505) (lf 7084369458605781860368) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 9371954901322555981888) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893197963) (lf 846774590507466764) (lf 13893197963) (lf 13893197963)) (node (lf 140753462198480) (lf 1153019369732063280) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 972878684850667656) (lf 7379562404179991855128) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015642841255) (lf 1044951123033391140) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085524113) (lf 9445615749340171108366) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 7674728341350577111096) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 7084387486198430908456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956063) (lf 7674584199774221926408) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 7010591500505180471332) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 1736867) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 102266795671606) (lf 59926403964965) (lf 59926403964965)) (node (lf 1613893) (lf 801722100888010764) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 9445669805729839185958) (lf 16846282987) (lf 16846282987))) (node (node (lf 13959831694) (lf 9371810759746200797200) (lf 13959831694) (lf 13959831694)) (node (lf 11215908654132681343016) (lf 123159127523406) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 990906280989769924) (lf 1044938474622779404) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1007675) (lf 1062953972912341040) (lf 1007675) (lf 1007675))) (node (node (lf 12617728148) (lf 6420223629252828135454) (lf 12617728148) (lf 12617728148)) (node (lf 35737953558553) (lf 950363986388828202) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 6789167512429386874900) (lf 680007) (lf 680007)) (node (lf 3490079) (lf 8560172059089269456956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 113260972589096) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691372703) (lf 846751500763267080) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 9445588739837034741796) (lf 1925351) (lf 1925351))) (node (node (lf 81604190059559036492267526) (lf 83572547584016) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884139) (lf 8265006138411358617658) (lf 130304812884139) (lf 130304812884139)) (node (lf 13490512007) (lf 1153011673150554124) (lf 13490512007) (lf 13490512007)) (node (lf 69826438324303) (lf 8707664936990316838954) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108257235077) (lf 6198817661073102192664) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623077) (lf 1044957718224109576) (lf 3825623077) (lf 3825623077)) (node (lf 8191291231262545068174) (lf 6936642382528994508814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 115457138711704186097745982) (lf 7231952437086679138354) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 2080579601) (lf 95668115193886) (lf 2080579601) (lf 2080579601)) (node (lf 34638710399027) (lf 950373882530496562) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798002143725928598) (lf 8707691946493453205524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178801) (lf 8560226103384309628990) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926016521) (lf 783715955561054232) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 7600977387255553949740) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371810785588751548590) (lf 9445561702846107680776) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7449944167) (lf 9445498668943998795814) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 8264898028930557345808) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026184060943) (lf 7600959383852160712768) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 882798990016725004) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 9445588743135569625130) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 9371702677753190219800) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 116008409235476) (lf 1499191) (lf 1499191)) (node (lf 12396644407632502292496) (lf 1062927584633159694) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8658083937) (lf 8781695112063214223410) (lf 8658083937) (lf 8658083937))) (node (node (lf 1400995) (lf 7600923336363444011038) (lf 1400995) (lf 1400995)) (node (lf 105015911211163) (lf 1153037515701092412) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827037) (lf 9445480653445977653284) (lf 1827037) (lf 1827037)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7527046293573482151976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559213) (lf 9445372551661757775880) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1071946878650023972) (lf 15101305037) (lf 15101305037))) (node (node (lf 6198790635083801870468) (lf 837765199141748782) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6862972516324592599178) (lf 9371783754641110941742) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 141300197744829) (lf 78068546912268) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638241481) (lf 9445561719338782097446) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 100065222246416) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664260750) (lf 8265069196502723313736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551710733) (lf 1062947375842476044) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 936849882931986480) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959644171) (lf 8265006119719660945432) (lf 3959644171) (lf 3959644171)) (node (lf 105015642742935) (lf 1071972720797663268) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 738671705970737172) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 8560226100085774745656) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 7527136365566029725736) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576082975) (lf 747672308155727880) (lf 34638576082975) (lf 34638576082975)) (node (lf 141302345441489) (lf 8707691955289546227748) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42334217707533) (lf 15033983072) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538393350181) (lf 105565330604086) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747322053) (lf 747687700647411724) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772246187) (lf 801734195516145706) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 109960827043856) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 139653010145376) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1062970472298815684) (lf 1062953972912341004) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17114816699) (lf 1044949469739221040) (lf 17114816699) (lf 17114816699))) (node (node (lf 120958896783508) (lf 7527028273677414498334) (lf 120958896783508) (lf 120958896783508)) (node (lf 11511056563710617518104) (lf 1062965521945559082) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1827033) (lf 828743699055116308) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 8560226102284798001212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 139649252048936) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200686117023) (lf 1062924286098276360) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 9445669804630327558180) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 7084261372214724771856) (lf 96216999387275) (lf 96216999387275)) (node (lf 129754989961386) (lf 109963645616186) (lf 129754989961386) (lf 129754989961386)) (node (lf 8486430125394151096454) (lf 828753594659684364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 7231952432688632627242) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3691192343) (lf 6862900447727854010392) (lf 3691192343) (lf 3691192343)) (node (lf 499763) (lf 116009885581324) (lf 499763) (lf 499763)) (node (lf 1712209) (lf 6789140487533087719438) (lf 1712209) (lf 1712209)) (node (lf 141304358985967) (lf 9445561725935851864114) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6509813777) (lf 8264961087021922041886) (lf 6509813777) (lf 6509813777)) (node (lf 94902964506261946789871642) (lf 1153037515030003762) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973286937) (lf 9445588731040941719572) (lf 5973286937) (lf 5973286937)) (node (lf 3326257) (lf 9445804926912800079934) (lf 3326257) (lf 3326257)))) (node (node (node (lf 79791760605869320014209030) (lf 10201096216) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 14228488236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9371806279240076607646) (lf 8707709954294892953608) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16577798375) (lf 936839987327270950) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600770206283894702214) (lf 6715389541134645952528) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61027123585067) (lf 9371846814931498893376) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443769540) (lf 1153014971685486604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960233) (lf 9445669807928862441514) (lf 16040960233) (lf 16040960233))) (node (node (lf 3825410057) (lf 6715398552731947221016) (lf 3825410057) (lf 3825410057)) (node (lf 93694038668630720082395158) (lf 1004393987374891044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858316945) (lf 9445534684546878291982) (lf 114912858316945) (lf 114912858316945)) (node (lf 17249067201) (lf 7010609525898806263864) (lf 17249067201) (lf 17249067201))) (node (node (lf 10773096719422698307588) (lf 9371810767442782191646) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9224227824150620029098) (lf 639585914816921608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810587) (lf 6936741473815424745508) (lf 1810587) (lf 1810587)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 7084333443002902364200) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244527) (lf 8707529810309797806088) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810637) (lf 7010564478907416199204) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793767399558) (lf 13087719478) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913991695749628042) (lf 105564793733166) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1153027620231151800) (lf 855761998686830604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 8560136018197622521894) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 8264979093723850162192) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189365777) (lf 8265069198701746569292) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 855785088431357964) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114783987) (lf 1153022668266995760) (lf 17114783987) (lf 17114783987))) (node (node (lf 1532059) (lf 109961363914776) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651925142) (lf 122606686961702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 7010501419716539875348) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 9445777902016500924472) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061863) (lf 9371810772940340330536) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672815) (lf 8560036922513145774088) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564942032) (lf 7231970443788607258660) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797121270329483274) (lf 6346364587667236257808) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 59927477755949) (lf 8265069186607118663734) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 828752495148040204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639370194860736556) (lf 882798990016774186) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 12013756563) (lf 9371864802941729341456) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 950352988990685192) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 1044949469739221004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1056877) (lf 1062977062656868400) (lf 1056877) (lf 1056877))) (node (node (lf 86441664369572064459407374) (lf 9371702681051725103134) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288604825) (lf 122607894986800) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728711) (lf 6936777493816350752788) (lf 1728711) (lf 1728711)) (node (lf 3227943) (lf 8781695117560772362300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 878285499884830736) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 95669054717996) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015911243935) (lf 7674647250169005228040) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906709733) (lf 9445804912619148918820) (lf 15906709733) (lf 15906709733))) (node (node (lf 113809185431687) (lf 8264852992934283558928) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637904994347) (lf 8265069188806141919290) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259970569) (lf 1062940778772611084) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 7010609518202224869418) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893319) (lf 7600770210677578252312) (lf 10268893319) (lf 10268893319)) (node (lf 499769) (lf 116010422517772) (lf 499769) (lf 499769)) (node (lf 53331750412361) (lf 6936723447322287325198) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204578824383) (lf 8560136024794692288562) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6510092313) (lf 7527109338470707314718) (lf 6510092313) (lf 6510092313)) (node (lf 105016045559987) (lf 1062965522885083192) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 6272640672762163413028) (lf 15101272265) (lf 15101272265)) (node (lf 3506487) (lf 9445804930211334963268) (lf 3506487) (lf 3506487)))) (node (node (node (lf 92919001325703) (lf 11275624488) (lf 92919001325703) (lf 92919001325703)) (node (lf 32438747504683) (lf 7084369475098456277038) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356228145) (lf 7674701293364533772296) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911047) (lf 6789203551122010554406) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574514024582) (lf 7600833256674315042832) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105904807) (lf 9371864829330008408128) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443769480) (lf 104457765781516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927441) (lf 9445795908718429044778) (lf 16040927441) (lf 16040927441))) (node (node (lf 101715094462601) (lf 954858788715085848) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 122606552743972) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573265) (lf 9445561706144642564110) (lf 123709085573265) (lf 123709085573265)) (node (lf 3187075) (lf 8707709980683172020280) (lf 3187075) (lf 3187075))) (node (node (lf 774711505958748292) (lf 7600977379558972555294) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 9224227823600260169882) (lf 765686706262343688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 8560054952304818077732) (lf 1728715) (lf 1728715)) (lf 3342661))))) (node (node (node (node (node (lf 548871) (lf 3293521) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 113260301500446) (lf 1368103) (lf 1368103)) (node (lf 4094124077) (lf 936823494652559368) (lf 4094124077) (lf 4094124077)) (node (lf 2056347) (lf 828752495148138532) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499205) (lf 918828887084204067) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816082665643) (lf 9371765740242601426990) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362575921) (lf 8560226073697495678984) (lf 4362575921) (lf 4362575921)) (node (lf 1908841) (lf 9445534697741017825318) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 8264925050528321617936) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384971407) (lf 1008922877649223744) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 130849266073612) (lf 15772262603) (lf 15772262603)) (node (lf 17248886993) (lf 1044932977064558640) (lf 17248886993) (lf 17248886993))) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505339063) (lf 1004407181514620964) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556881) (lf 8781496933888400261134) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 8560145035292481929272) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 6863008542915004121128) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956087) (lf 6567779555349635563528) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 8781451909986754379812) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 13423370312) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416811) (lf 139649654702126) (lf 59926672416811) (lf 59926672416811)) (node (lf 1614019) (lf 738671705165299724) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 9445615762534310641702) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059465) (lf 7600923328666862616592) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416605713) (lf 139651667968076) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960662733) (lf 1153022668266995724) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144050111280365750) (lf 1062952873400696880) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12550627467) (lf 123155503644696) (lf 12550627467) (lf 12550627467)) (node (lf 4362543159) (lf 122606955397162) (lf 4362543159) (lf 4362543159)) (node (lf 990909030104334484) (lf 9445480644649884631060) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3359007) (lf 8781505966376422457404) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 7600977385056530694184) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691405471) (lf 8707628889501600137224) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925349) (lf 9445579732637779984420) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 7526956208386795044880) (lf 43432789811215) (lf 43432789811215)) (node (lf 59927477723149) (lf 7527136375461634375738) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302198343) (lf 1044925280483049484) (lf 5302198343) (lf 5302198343)) (node (lf 15906480301) (lf 6789203553321033809962) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 123154966773776) (lf 14295408787) (lf 14295408787)) (node (lf 1089973376418857106) (lf 950373879711924232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 113813078204559) (lf 1071986461069115404) (lf 113813078204559) (lf 113813078204559)) (node (lf 70927023726655) (lf 1153052355081388080) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 999903581552459918) (lf 7084333437505344225310) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495894168) (lf 950360688390766642) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023623) (lf 6936804515414115024916) (lf 2023623) (lf 2023623)) (node (lf 3244331) (lf 7674728344649111994430) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 7600959372857044434988) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551833759) (lf 7674674271766769500168) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 7674611237864660615206) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 6862945479326081286160) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026184060967) (lf 9371954898024021098554) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 828755793682972684) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718415) (lf 8781496949281563050026) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282224791) (lf 7084306412609045069848) (lf 12282224791) (lf 12282224791)) (node (lf 499749) (lf 950352989393338382) (lf 499749) (lf 499749)) (node (lf 53331750395921) (lf 846754799298150414) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445881518900173848766) (lf 9445615769131380408370) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 417827) (lf 9371783745845017919518) (lf 417827) (lf 417827)) (node (lf 103916399583387) (lf 1062965523153518652) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007691) (lf 7674593222366639472676) (lf 1007691) (lf 1007691)) (node (lf 3440955) (lf 9445804950002544263272) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 123155906297886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115557187757) (lf 639585917098639368) (lf 106115557187757) (lf 106115557187757)) (node (lf 794717) (lf 936838887815643172) (lf 794717) (lf 794717))) (node (node (lf 110511187435657) (lf 1144021519279570988) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167038635) (lf 954865387261345838) (lf 129205167038635) (lf 129205167038635)) (node (lf 8657575985) (lf 9445804897225986129928) (lf 8657575985) (lf 8657575985)) (node (lf 197919140020264) (lf 7674674288259443916838) (lf 197919140020264) (lf 197919140020264))) (node (node (lf 3288473615) (lf 7527091316375616405520) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 139650862661696) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772246155) (lf 855781789896425484) (lf 15772246155) (lf 15772246155)) (node (lf 140753462165712) (lf 846777889042399280) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 972878684850651272) (lf 7527136356769936703512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015642841239) (lf 1044957720103157796) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027399313) (lf 9445795893325266255886) (lf 14027399313) (lf 14027399313)) (node (lf 3293449) (lf 8560172056890246201400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 102265856147496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148527) (lf 8560027915313891016712) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 7231952429390097743908) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 1736771) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 9371783759039157452854) (lf 33538124898317) (lf 33538124898317)) (node (lf 11953832472922519257092) (lf 828743699054886924) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943819) (lf 8781695105466144456742) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358941237384) (lf 7527172381168909221904) (lf 114358941237384) (lf 114358941237384)) (node (lf 11215841098488869093392) (lf 9371954909019137376334) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1062963875027697860) (lf 1062952873400696844) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523833403) (lf 1153025966801928240) (lf 8523833403) (lf 8523833403))) (node (node (lf 14765211796) (lf 6862945487022662680606) (lf 14765211796) (lf 14765211796)) (node (lf 4362543145) (lf 950367284923760682) (lf 4362543145) (lf 4362543145)) (node (lf 974931) (lf 8707628896098669903892) (lf 974931) (lf 974931)) (node (lf 3178789) (lf 8707746011679214305340) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 1008922876038610984) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200686117047) (lf 855758700152225800) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 9445615761434799013924) (lf 1990887) (lf 1990887))) (node (node (lf 81605370723237347941498886) (lf 6198817656675055681552) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 105565599039546) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503843527) (lf 765703198936973324) (lf 15503843527) (lf 15503843527)) (node (lf 69826438291535) (lf 9445534699940041080874) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295408773) (lf 6346391613663047041048) (lf 14295408773) (lf 14295408773)) (node (lf 466995) (lf 116008409006092) (lf 466995) (lf 466995)) (node (lf 8781650092566125297806) (lf 6272631653468280750094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 115457138711701987074490430) (lf 7674674294856513683506) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4362330137) (lf 9371729702649489375262) (lf 4362330137) (lf 4362330137)) (node (lf 34638710399019) (lf 1044951123972915250) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 9445561709443177447444) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 9445669818923978719294) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926082057) (lf 878297595049787416) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 8265060173910305767468) (lf 128105521160329) (lf 128105521160329)) (node (lf 9371810785588751548574) (lf 7231970428395444469768) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047274535) (lf 801731996492890150) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198697607) (lf 92368640737296) (lf 113811198697607) (lf 113811198697607)) (node (lf 34637770743847) (lf 954873085050814528) (lf 34637770743847) (lf 34637770743847)) (node (lf 119311039013001) (lf 936842186350477324) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773452463) (lf 8707746001783609655338) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410071) (lf 6420241640352802766872) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796967) (lf 950367283447365652) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 1152999578522746894) (lf 114912858317001) (lf 114912858317001)) (node (lf 8658083905) (lf 9445777898717966041138) (lf 8658083905) (lf 8658083905))) (node (node (lf 1466531) (lf 954868684722536478) (lf 1466531) (lf 1466531)) (node (lf 138001528610987) (lf 1153024867290570812) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 765702099828031524) (lf 1810643) (lf 1810643)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 94569274638376) (lf 100617059377319) (lf 100617059377319)) (node (lf 105565801365676) (lf 6272559592575707807752) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843421) (lf 1153011673150652452) (lf 1843421) (lf 1843421))) (node (node (lf 7379382255801213173892) (lf 878304193596047406) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913991695816810658) (lf 7600923345159537033262) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 141300197744825) (lf 801718802353078284) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241449) (lf 7010609516003201613862) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361882121) (lf 7084387473004291375120) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 14228717640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162629) (lf 1071954575231434764) (lf 59928820162629) (lf 59928820162629)) (node (lf 1126035163082014898) (lf 1044936275599491120) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1302683) (lf 105563317338136) (lf 1302683) (lf 1302683)) (node (lf 135802505322663) (lf 1153037514090479652) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 6567779561946705330196) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 8781587028970692018232) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 954868685393625128) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705583) (lf 6789149491433807593480) (lf 69823216705583) (lf 69823216705583)) (node (lf 9445746397716005191888) (lf 8781478931584518651940) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9887652990688889487364) (lf 17047249022) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 9371810780636921724982) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 765702099425329164) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 828755793683021866) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 7600977371862391160848) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 116007603634184) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 1153025966801928204) (lf 1695823) (lf 1695823)) (node (lf 16846315707) (lf 1062963868517138480) (lf 16846315707) (lf 16846315707))) (node (node (lf 14765490324) (lf 954855490582806558) (lf 14765490324) (lf 14765490324)) (node (lf 106115288719529) (lf 1071972721200316458) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777863) (lf 1062930883168043028) (lf 1777863) (lf 1777863)) (node (lf 3326245) (lf 8707800054874742849596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 57728186064937) (lf 6715398563727063498796) (lf 57728186064937) (lf 57728186064937)) (node (lf 105015911309487) (lf 1152996279987863560) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925283) (lf 8781695104366632828964) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 7379409277394614468624) (lf 113809185431691) (lf 113809185431691)) (node (lf 129754989961380) (lf 7600977394952135344186) (lf 129754989961380) (lf 129754989961380)) (node (lf 1646665) (lf 846767993437601804) (lf 1646665) (lf 1646665)) (node (lf 13503584176538449985582) (lf 8560118005998136262698) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3691241495) (lf 7084261376612771282968) (lf 3691241495) (lf 3691241495)) (node (lf 3422855189) (lf 122606955347980) (lf 3422855189) (lf 3422855189)) (node (lf 44535523156041) (lf 6936714440123032567822) (lf 44535523156041) (lf 44535523156041)) (node (lf 141304358985919) (lf 7010609522600271380530) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6510092319) (lf 100066161770526) (lf 6510092319) (lf 6510092319)) (node (lf 94905178124558541550665770) (lf 1153044112099770418) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 7674728321559367811092) (lf 15101272277) (lf 15101272277)) (node (lf 3359031) (lf 9445669822222513602628) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014209028) (lf 13087473688) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962468488) (lf 123156845821996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1581121) (lf 8781496930589865377800) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1044926379994775590) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842263877932630150) (lf 6862963493724590800912) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026049810447) (lf 7600977398250670227520) (lf 61026049810447) (lf 61026049810447)) (node (lf 7969930299079227113608) (lf 97859890708492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17248936173) (lf 8707908131370195288106) (lf 17248936173) (lf 17248936173))) (node (node (lf 84628054252196339615170568) (lf 6862972505321892069400) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855654) (lf 950352990869733412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085573321) (lf 7231952417295469838350) (lf 123709085573321) (lf 123709085573321)) (node (lf 141304358772929) (lf 7231970454783723536440) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 95119098552453) (lf 7527172388865490616350) (lf 95119098552453) (lf 95119098552453)) (node (lf 9224227824150620029082) (lf 666607512983797768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827019) (lf 7010528450110397169700) (lf 1827019) (lf 1827019)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 7527055300772736909352) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 9445399573259522048008) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 7231925407792333471780) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399556) (lf 12483584058) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 9371810776238875213870) (lf 1417261) (lf 1417261)) (node (lf 140750441922748) (lf 936826793187459084) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449976939) (lf 8707709970787567370278) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473609) (lf 102264245534736) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 9371873843126332932172) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114947084) (lf 882806686598234124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880247) (lf 855787287454646320) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 8265060162915189489688) (lf 10671579283) (lf 10671579283)) (node (lf 9076626847213796245654) (lf 1004403883113906214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217476) (lf 7674584206371291693076) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3211535) (lf 8781713129760258621496) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 954873083440201768) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672799) (lf 9445480638052814864392) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214564909264) (lf 7674692301558441803812) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9887797121270128132100) (lf 6715299469142098378768) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 14228570166) (lf 59926672416781) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 846766893925957644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726093) (lf 936842186350526506) (lf 15906726093) (lf 15906726093))) (node (node (lf 7748434236364146507923) (lf 8265069165716397735952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 116007603929096) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644899552838074382) (lf 1062963868517138444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1056829) (lf 1071984262045827120) (lf 1056829) (lf 1056829))) (node (node (lf 105014032031887) (lf 8264916051025648255006) (lf 105014032031887) (lf 105014032031887)) (node (lf 864792845495894168) (lf 116012436029488) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023635) (lf 7010564470111323176980) (lf 2023635) (lf 2023635)) (node (lf 3309863) (lf 9445777904215524180028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 878288798419763216) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 100067101294636) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866543) (lf 9445534681248343408648) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638241477) (lf 765703199339659302) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938927759) (lf 86871082516496) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189349391) (lf 113262180548666) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 1071947978161569804) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 7231970447087142141994) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282175639) (lf 954849992621932568) (lf 12282175639) (lf 12282175639)) (node (lf 3825508373) (lf 116010825220108) (lf 3825508373) (lf 3825508373)) (node (lf 44535523123217) (lf 9445480641351349747726) (lf 44535523123217) (lf 44535523123217)) (node (lf 140204310388927) (lf 8707709977384637136946) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6510092305) (lf 7600896314765679738910) (lf 6510092305) (lf 6510092305)) (node (lf 105016045559979) (lf 1062972119954849848) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272217) (lf 747687701318516772) (lf 15101272217) (lf 15101272217)) (node (lf 3227961) (lf 8781695128555888640080) (lf 3227961) (lf 3227961)))) (node (node (node (lf 110511187370119) (lf 13087604776) (lf 110511187370119) (lf 110511187370119)) (node (lf 90067113590792198824411146) (lf 7527091332868290822190) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362592313) (lf 8560145008904202862600) (lf 4362592313) (lf 4362592313)) (node (lf 16040911015) (lf 6936777503711955402790) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 954876383585747008) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 107756703318028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17248936145) (lf 828760191729549360) (lf 17248936145) (lf 17248936145))) (node (node (lf 101715094446217) (lf 95667712540696) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 950357388916310052) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448465) (lf 7231970431693979353102) (lf 14027448465) (lf 14027448465)) (node (lf 3195139) (lf 8781496956978144444472) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284316102818) (lf 8265060166213724373022) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1548349) (lf 74770012012552) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 8707628904894762926116) (lf 2056403) (lf 2056403)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p34190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8c50f40078e82317480e874118ba42ac00382c91039001e828826b190e097461d866f069608cc62290890f8a1e043dd8211000e42bc8468c88a15f42ac3a08c5d059e2072856c119017542ae3a08c5d215641441358c8704ba30ec337834b03d2081433286671912320c252908d111231123dec7d1041e1e0e3c187bc911307a41028667190619946448c51180e14bc28e88892089423684686a1214f1f2c40fc6430f0a207a828cc51214e414462250a7853e09ac643825d187619bc1a5874118ba08cc62881e92116429c64590ad040a191c33286670536322464182bd0d3e1294638864307be206c63e878106e61eec10750ad8e823174855c04306b6306a853d08b053e097461d834b0e82317411981e90d620a641838305182631f40288373041a1ee43be882104d6321c12e8c3b0cde08cc345508b853e31440f4800f040a41366038665057e32221a5c74118ba0d2c814825d203b0d3c633434b85b231440f4834b18fa0d3c633825d18760b9c1728c8b18261ac4055829d07be20761aa8c7086970b6462881e905d60b8c1748c8b1876304c358825d0156319c14c834b059231c23a0cc5103d2413460d8043027220747f882050c9219947f683471912422c853874105b2429414c901d015631f41748c12a14f0a9c15e8a15942a31123a0c233065a1f343be87c3211a31141f1874118e142363508280a117413460d81e90086207410286491fda0db409c834718a2422c63883e307ba311463e908d08fa319a845c35d08f2319c1be8c7c903b08cc628829f213631148458c6704ba09ac61d9029190e422433787c30f8a1f1c3be87810f061f343dd881d0422001c32186a119120b3c63884870659422e845835d214d42a635386a90c11429e2098c70a113422462850a5988a4294628508ba136311414f904d183604e462881e906820db48458c6706ba31c41678c071912029435082850f861f143be87810f9a1eec85190a5a0520b741c68c7ca147319c09c81e9068e1c5432c8341008608cc62890a3071a421463e50a386da2d1c5a48c3b041a012c02880291826428605680a9213f06ac304508ba116311284dc2cb0592426a84ec7b910861f3284dcc710e82322284cc65b0052089c32d80290e4a42460b483a0a09b4134622908f05924242849c01f051a0d1a847c1e9211e191c324836918e20f8c1a3801f0535423e0f48205001e004484783470ca60a6a847c3e3212141d6603800f18a207a415d82bf18e232241f19074a09b31448269051854a301a826d08f06da424c1b18c6704d6321c13d825d205230ec11990510cca199c8268c891906147460350978f9a0cba828c66f03d20814008802b008e0d146038c830ca64144289851d0d923222849c27b04660a7c1b18c6704ba09ac61d9029190e19bc8498c890d420a0484ac7c30efa20843455093859e42461b48c70a11f42341b18c66a11b09ec845c23318a209741358c3b2052321c337820f0f761e043e29089980e421e05282a504fd421623e832ca1071eec840c8450f8941fe0f4800f040941f60ce83f6a0f707a4102504983d2412283cc4a7008e199c2605077894e011c33384c2a0eb1aac14d507383d219840ff507190861f0a837c017053114d62dd83a08a5f14d42f8852ea0db129c26280290c3a41ae2848530a0d340540da5067817e41964178799901a1e62831c5d920c3186c2d1504fa09e1f0a82fc7970ff320fc3fc504f8efa413a82ec0a5056602fa82dc1e903f941660f480470cce080282bc82d20ab20fc3d94a598d6a02c414d4a1587c631c2444c0ab0d0e222410286470cca0a64183870a910f296461d86870482285433782d9110e2224008802b03f6301c8229051188a0c1c38590538d561b22828c0a5209e1df43dc87c3041e09fc1b6833907960d0462e504f8f2602fa52ccc3b1112296481482e505ce304c64580ab0d620a62826c66519121a84140904b8d7a1f0c421882aa0930f74823c341068600443248204a08b301c609812b020a23ea821c6130bae18e2820c51d15f540fe0f2805105e208423d3c8510f4d03ee302852c81f303e400b80faa07b07bc0cc819d068d40ee027866f042140e60f79015005204e40d750378b6a16cc81ac19b206702c430450318b6a16cc054902f815a1822816c0ab0d560a72815c6a50de540a661d8c5105b631122c6c6270bba163431c502781b24082812c241046a30ba811c6270ae214142a65021832e070a80fc629201940760f783eb068e194c14b501b8e721cdc32d5001a002072c27fc1a1005113e627f85b709f140660f486670409254616c80c512a1405e35786ad0c1125464a880c912b940560cc819b0051404e2f0818ca0230684059481190962042807c50d0aa540362648550a0171cd43b2452b8a0a14aa804c7350e2a0d1a803cc351896091462950058d620a72801c72308e1063e14a8299033a1acc35a8608830f063c2dd8186900b0f9c057829a87eb1fdc422880487e70fd430383f2a00305840cf81ca9fff0c341184ffd834607127fdcffb1ffa283c0e989469ffb075c0ef88de9ff727cc58581d512553fce7f989f3161607444cb4ff39fe6283c7fcc1cf134d3fde0cb81c49feb3fd41d883ab15693fd64cb83a7130d3fce0ee81d712c53fc632b86471fdf010c1024fed82720d127f5c1e103e9) (ReplayFast.packedGroup 6 0x13f2424c84b109142d619c83d8a16711640b38ffca16321244258852a15f056c0c550ab8ce61d82408c81110911eb640b87aca14b056c7fe50438c4e410a0fac1a1038900ee01d81f4a12b176430d85a0a11b186425a85a08f7301cc3dc88430f0d422e34186810b99422639a90758e461d8a609c1eb0d06423232bc1eb07820e2c2e68683182504f63298657027a0d1a3d2c8170f491f163e288450f9e0cc2837c7b1108a1f3c19750298012422c62e434b86961ec2616c6791859322e0578608990f19fc358906f046130b602e823080130024633800706c230b2628c6a305ee029c1414c4580b6173261dc139068307bc1a04c1b814e0bc414145a38c26168a609c0630459301e0a88b498c3606ca5a3c6410d79285683887ae8ff720343fd481981fe02da3e1d04d0f5d1ece0f78649068912c632486530d910a063a386d284ff19d432d4037894a12c2004cc51000e30b40048235187608cc1bf81ef049a321c33c822f00c2018c00c8b4716920d1432487130b9a0f142f0869a801331440f78007185a078450a837f20520f2c14082d90f663114150827f006e08bc1328c87180e1ebc42187c31032429400480a719160c346094c07800e30b40f08c06806f193c33f8037191509fe1e5805d04fe304a3d9d07520510a061e5837f03de425485582310cfe322c844803783de001c61681e105420b8435182810f8e20fc3d981f5006e3fb460d50ab86fe426e0f78019068942561e5837f03de193c118805d182609fc844cc4520eb0f8c844427f800e30b40f082df0542029c13f87c7107e1ecc60340098d4619b40045029942a0dfc0f78007185a426c1a04a1598a207bc61d8a1505b20b9481482e705c6304c6458c7d01561ac41f5829c942b31440038c2d03c2285442187af20ea301e0fa8033180d285661d8c51212a2852851c0a3020a02da84ac7c30f7207bc0038c2d03c20db484a837d041a19043388c7d000200140288c8b182641d40fa82830f62311442286b1060e02ac3e7829d07c631c423c832ca0eb001c61682b7180d285661d8c5103de001c61690a3068228540038c2d079607848558c4507c641d2855c7c30f720a0413f8641000a084250ac2b505422852852c1e1054209fa851c007185a426e09c836b183542560038c2d03c20db41bf8c3b046a083a847c5d90b994236031822ea117001c1ac8c2ca113001c616907586ce31c2004c2830012190a833c68b104b1f440d3c83f104906960d381a50051414620080b68f2b21143ca504f8f8e1e0c81f504785fe017414c864d04614116175832c8eff1ee442187cd0655002e3bf800aa03b1acc3044fefa13a0cca259c4a5096532260f48fee990714a42918608840707a4330820291131994418c1e90405207602f85cc898b129c26247bd80c617320fec6a103ca029428e81fc8e83017411644018f2a0d2e42287ce840b08a411580170c9a0a720ffc1e903fd07f68258282800f08140f4834b0406010c60d8c0700560044200829f143e320c0fe800707960d6c1b48c5d18e20d0416482cf214a31146448741014a147482782828697301c200829f040a19941a58c4519121d0450f8c830efb00d4052851d20ce1af2200c20518a207a40ff86651912422440e420583fa001c1e581e908020814633834f18ba0d8c418420584d6321c20081fd000e07a41028c5d0f7a31c43be8369188a222460d420584d6321c12e8c3b0cde100411981fd000e07a419c835b1836010c10286650cce322464184a51112311481486a1041e190c3dd8845103522267f8804303fa001c1e581e90536422c44447bd880207f400383cb0f7a1e02418cc1b008604e41028649068d1ef620081fd000e0f2c1db84168f0307a48234401846607f400381e9053e426c622883118ba1004633825d04d630ec8148c870cde1df463882cf180e322405286a1212a0a0a3bec3cb079e31f41be87bd068110062008c89059e4112200c3a51062317484d8c45053e07f400383cb03d21a842008c71180e02941b18c1b02720d0485282830f861f143be87810f9a1eec8514831a136311414f81fd000e0ce41e88c71059e301c64480a50d424074622823304ba09ac61d9029190e19bc107908305051e163c28830880310043dec13920a110060fe8007080208cc1e58c5103d20d041b6835d18ce0974135837d1876321c63e866f05c61ef4196504d90861ee20fec1e303ca30ec62281fd04ba319c82682c9208941360f18c3b03fa097463381e718ba079462281e9211e306c0218139040a19241a383e3208b0d7463841fd83ca31140f481fd0696199416581fe83fb079c62e81e5188a07a414f907503f90d2e1a5881c800f31440f48007208a0a7c82681fea1130afc6035045800e07a4822866503fe080c167804318e241461b48c1aa08b001c40e834b188a1d046448a1f1906301c052851d20960a1250fc1e9008e199c1014887894a00d428e84b2903b322462881e920b207fc0fe8c830c8a19840068043190e301c2978c1b0a3a41141ad8363110e1c2c62e8c6706fe3ffa3a0cc8918a207a434e869f0d42322c622834b20b207f4641800f0532301c29783070a3a41121a5cc8918a207a41648c71180e0d741aa836918ce317460d80430272080c32486610cce3fb41a38c87190614bc1bf837d050e147461d8c7d0482)) (q (ReplayFast.packedGroup 6 0x464e07280eb005118ce02e8632a32318748ac452b8ae614aa8c7c08d030d46360ad90c7204e42e28c5c33d0e2d462638d9154a30f1a642c784f904f201148c2c6670989460e0ad9020a30317bc0d8517f8b96063289fc15d227d45f602b8272a2f7171c2a9517988ce07128bbc155075605da3a4c53b107a1d228bac617036545ce2e581c4a2e3180c299516f843e1c94342516d8e46119c3b4516b80a6025a8b4c46122cf1cd43b145e78bce1d227ffc5d71ffd459632d850b0dba152a8b1c03d012d405e87987608a93405c2a48510a2c3131c29e515f8d16190c411515d808212fa2c6c6170b19306e0b48c1aa2b720f429d5159832e06ba8abc161005145563958622a2a7070c0d1846ca2a316ec810514f8a0a152a8a6c6170c710d2e7f5834b0669452e0cb91498c3606ba88cc161027d438633f8230a1bb1c8c3b150938cbe1302848c21d212140660239018a10f140c29d506d808a1302823c217073140ee2908608a04b1ed43cc80c0a00301642e64fff8c2618da643c0430b49306e0b1802890a30114836484b8c5a40020c7c1ed031d0dee38d837a850319b414041fd856607f2422c3692231210e2bc90dc907f18a4870420583da081241dc1ed208d20e60f18c1a906707b46434829847e409240dc0212125205e123903a8e970794843420d83c60832319c1eb1ffd08460f18210842b078c10a420f83c6083a141c1e505050a160f28284895f1294257453d8c4214f230fc61f0c65188e311874a837b18940de474d8c461d323a4c6230e911d4631187508a7f188429f453b8c4214ea2f5c8170bd51e2e41f878a8fbf20fc3ef4643908a190a005c84500151fde42287f68f6321143d84809909620223f1c8510fc51fae3f5883a901b1fac41447fd8fd61ff2403c80d100d1e8640687a08f1f20343c747e190721f82405c84310651e76421879c8c87206c32145eb901617aa404c8090bd5451e337821383c6084a8a2c3eb052e194c14a9143803e0d1a8a0c197222b056c0e2474f8c461d3a855c62b2155444e2f09114a12b15e488941f58c5a07d2816c595212912ce01c84b2985b07ac6164c5183ca31423a0c1eb0e81409e3169026a04318b4810500f83da40b2805c62b20154026314900ea00b07bc8044c5d83da401225ec4a70979130e25384c28e2f166438b480583da201209fc59b027d08060f48200845f07ac117423183d608c214ac1ed052918f6313863c8c73189c31c46378c4e18da116c1eb045908ae0f5822a845307ac11445a78b2a169a2d0c5950b4116962ca85a48a2312ac28844bf894e12fa260c4a709811536314854c8c7f189c31f44d58952135214ec1ed05390a5e0f68296853707b414d429983da0a622a7c6290a9d152e314854a8aa318a42a845538c52154a3b4c62b0ed11d8631587608ecb18ac3b24009801231721a3c1ef068d0d260f78348868b07bc1a2434383de0d0a7f6c1ef1fd9072631681c8838718b40e141c58c5a07123b1c62b0ec51d9e31587668b0317742c050d58e3a435252cc1ed14b144fe01490b902b2062289ec61721dd44ee30b87f2a273185c31385dd0b1618e289bc0410a5944d60cb913382ce118c0e5c62d03953fde3168ff6a26317cc0d8512f8c3a06ba896c03d013644ae00c8150a253141429841c78c5a071a892c62b2249449e23390caa24b059c2338ff6a1571c8485551238e0e04c2890c61b029e06ba88fc5cb0315447631484c90b99446e6018cd7048e34b288cc36306d638aa863c62d218d160631385808fff213440b87fea22f034c06c80288b0318542c08638a14b189c852511582b6023c0c451138dd64032537c55714dd213e4288623109e1d2a888c72f0c4610cc38d874aa1df189c87750758c5a119c83a500d8c5a03c4806463b8c4e18ea844c62b2111437626490dca21f17240c4510d8c4e177c31d510b80be03da400c851100143160f690c486f710f41bd508d8b2a4232884c62d21493ff63168ffca00f39dc12d900686f708241bd439b8a0a18221ccc3990b960e6a883c14b02be176c0c551058be617d41fb50b38c5a42ca844c45b2111440e2a280f8a19717d42f690caa203023c80950ff8c4e1de487750fd8aaa04c287dc08300f200a287cc431032643da831c59520c543de1bc87d987b21f643f2c84b0fc942f639590bc8faf21443eb50f58eea127a85fc61b217d1bb637690f38e3a1c8432d50618b2a41823f9c6270b16177431b47f18fe61fc2878c5df0c4e185c2c88638907b215c401c83d100543be2c8863ca1db18b42308ffc88af406c22b50eb888643a6208849aa1cf065c86650bb8b32182222bc45707ee0fe419e90baa1cb00f403c90150365438e0728028a1c315fc2a850df8c5a111c7fe45a38b2a168a420c3671c51204e1bc87db90821f6a3d1c81310821e8a86ec6e70a95436e31584550ec6181c0e250d98c5611547fb50d78e661cc432d50d58b321cc438b42f785ee3ca2869c62b0e6a11843b4459f8b2a167a40ac8171029027e31584690dd21d9a04ec09d001a027a377c6ed0dde196a868c6db0dc2196a867c3ab06f14336316844d2197059c0e250c9832e06ca813c165204d431e0d080d3038543163558298a187214442750c18c461c6c213874aa17f052c0d850bd8c461c6c21f874aa1770a4c32d50b98292050c01450b78992) (ReplayFast.packedGroup 6 0x4a0e13e92829cb7385c66682bf1cb54a1e3588296a50b091c6ef5283863237ba91ed23d13ad3c0e572833915813a0674082dd05de39ba740cf0305b63a02940c1d513c936ee6dd836106c6365a6ddcdbb06d6386293fd27f19760a8467b527f85560a94702527d99ca3ad415b8df0a4f719940ff46338cfe18ca93cc3f71fd549de30985d70c7549d63b287670e42435a939c1972242409c88b849324a549c6306861ea4df115488b40e781da039c014526d8e221514384526b8086169a934c2310e4219fc3b452678c36167a8f0c5d923c1499630d8f6aa1c706740d94165a482452c7fb8197038e053c0b290e2a4c717cc2fa83f8a4c3163c83c525fa11608c292ec5c902ca153492dc50d005149662a8854f0b9218140e5508d8bb24232354c6a90a21495e14c86b10d561c320dbc61b029e06da8adc6d1098e140c8ad8750a4ab186c8645117a482445a929d0151691445e88b84ffa48207240e3816509fd49468798766a49f035406d8028a49b066c0cc924b810a01ec01441ad835a17d40db46ed8ec61bb43b252498af21b9c3875247812248e2922c6490685490e2bf923b81c204b291ac68d101a1eda8f5c61d036147a6223849e92ab068c0e348c192aa07544604c5ba4820d021bcc3b7077a0de455f89a5115a22c491d83a523d6065c91a8ae30672076c4a2902723d2115492081c70682037c0698aa1005210bc0428dbf02e2316a8f4cb330eda47a28f5c3bd23d61f72920c19f02c2071291fc76d135548f619c89e4a47747ac59852398b1e04c291bc449093d48d60cb9234a233067c88c5235882206b2919c197036148c68338332a45f0adc1628db6a45b1a34039922b8f1e209a914c05d0461489e0cf8608a44b07e487952238c061d928abc16522ad4886223840f093d487e06f81c6a1b71ddc86d521d88a2037c0e450dba43218ec2dc85bb21b5486e16b900f05a148662fa85f308aa45cc90bc4550ec548563748708a2ef18548bb521381e2071a908c1990a221822902c339086210147ab51eb86f247ac1de85d5240948260cc81b0a3d7185c0cb81b1093247aa7b5c19d082206c23f3c41505ad18967b583591ca90fde82a879686f30edc55f83f706f22b8a2eac61721fd0de619c83788b5f1aec3a143798e5a17541de83a52422482420289a5141a064c21881d107b22cc43f387e90eee1f6c1bc85af0c2e2834312863d240a161c2be902d16422cac28185eaa42317541de83f708aa065c86c81c70b9605840a880432422105416882d70366403c2f983070ed1484653a8405077a175486c816102a2010c22a920f076e0fdc61d9213052a48445505213a426343478082b71c35484e86c85cb0932027a908c42f04fa3b222eac3f7077a0edc0a083a5166626948f485d50eda185c5984df59bea484c9088eb90582338a909c2a1056e0ad4674521185520aac67d4df59bea382465c82af1bdd37d69088cb7057637d2908c2a5054632fa895c00d2255483e007801f02a1483602284c4a4171c6c4c3520982ae05544b146758cee19d42e65207934a174c5985205934a47cc4a25203942607444d5520183a2261a8ffc9c103a225c28fec2a9056a3b12420d1fd10823d828fec35506b2391a427c84f0c3d47de4f18989039a24728fad1f723e947ee09c8150a05b184459043f7877a067420881b30c2e40b41fb849ea05b111c3eec9a51662074450643f7833a10440d98497220a0edc7f686590c9e19240f7902d0fba0fda816c411076e112439a902d1fda1c4c3ba8762a3ef47dc8fcc96303aa269a8fbc1db039a283a8fac8cd11be07444a351f18e263fb23eec7dd0ed6104424f51ed801e0a623eec3bd088e11243ee861723da26ac50981d1166947b63b68b30902715ec31e47dd833a182e20881b287ef0ef41db91ed082206741fb860b03650fde1de83b70fba47b459983bd134a1cac1de8411076e0e9455f81550e3647c41fb83370272054402182d1050e2a8421e88130c450fde208819d07ee111c50681b30c2e074459851f3839a28328f8ca75081a1cac208819d23e647c43a151f38e361cac42390c3217a188c5068419087a071c55081b301be185c4a281db166147c635d8b2123df18740d947dd877a0edc80d90d723c605043ee91ed874a47a23eec5f30fb945de2c2863c8fbb0ef44d283b7074a17563b58ae3157e2ccc19c81550eda10cc38d837916621f743f990ff0f4a2c5c4a285d500d645da898c607226147ae31d84930b7607128f4cae3134a2afc59991110866055419c91e78e36204e4098854a3cb42043e751e38c0e17cc0d751e1899215e427e502d833a46d225bc4b7029e40b28efc7850d7947763748766a3b71ba43b2484f909e203a8ecc6790461475e2c4812aa3ab003c04b51d3815600a241dc0ab10754746221849ca39f1ac41808298a39b17c431b51cb8ace15a453251c9895618228e3c76d14f14716374900aa3871b9c2a551c18b6e152a8dfc4530de21d9a8dec5cb039546ee86b8760a373085c13951b78d4a196a8dac73507ed46ce82f84aea363113c86b8762a35f092c78e51ad8bbe469a8d5c663098106860d080e7038546a626a85cca34f185c31d51a58e6a1da28d1c4c90a9546860af818ca33f1624298519d8b72466e2e58188a33318142985087898e421a8cbc0dd0051465626186630a61))) (q (q (ReplayFast.packedGroup 6 0x3af679882b31d794e96323864d0d3504fe0ac813ea23f16e488f53a38336143405953a19962329c15c8caaa73f07bc0f5839ea6ef057c9bb818ca51b0a94946510f8b6e443a9ced39d090a1224795539d9e3a121c7c04f1fa73a121423f84891e3d4e769ce8f11090e3dd29cec48108f63c3a4ecc41f13b10f662f081890316024c1e0407790a61f941ec407580ea000403b539b8dd6468a9ccc15d00fe06229cbc14b20c14e5622e8ffca7271c8c38e8344a72317742bb8638a71f16dc31c494f82ce118c7fb48bd917a074c4a7538d8afa18e42db85bb0a9a18140e149d9883610844ec496192c2074c0eb88ca92c325840ef88b8a61b036c03d8128a0af0b1482b52c784824b1a2a4c5f10a914c2e213930ca52b4a5498552bf854a4afa996c1610385467e30e919e87af1cac1eb529585b24cb28bcc67f2529210e0b3917883c318ac421403b83c200ea419c3011065437e0ad90dea4b715442a784d124b51c86390871d21ae43443b2508f8b2a423a29dc55d098e14ea9c5c5950c364e263048549815a15229c3c4a724cd4e1628192b8a7071dc445253819efa346c28e8f76a43f065c90f537f832e4af29bec41505a94dee1a78f7ca6f317cc0d953778b720e7a9bad12304ed4dce25384ab0c3a16242965371894e4dac458536f8e0a04c29b6c411033a11248da536b8c364a129b0c4a70c27175c309859e9ec71cec3044c218b1e4d82414cc211ec620a46f4824b18794da61f68608a6cf4d9476c82b91d6d4d9615082ad1e314d8e1e2844b093d392e3918e4aa50b176c9425361894e12a404785e109ed4d7e2bf91c2a6bb33e469182a719cd470e25584a9238543062c780949ec730846298e11047239da725c15f0b9930be0e8887694b73e24725834d1ec523ce222849e8bd3308461743d78ede43021eac3d70bd20f52063c0c714b6031447e40c78196031c47952cb81561ac4965535b8c56189c98bd31714a94d662b28af0a6af075446146df8dca1b7c32d5355860601929a9c1d113214d4602181b4a69f003400780fca69b07444b3534b8e2e196a9a4c6b70cb54b1602892c4902f078c40b534780ae02525a0c5c50b6a062259dcb3b16814d163268298a68707b414d865500512f7e0eb8984977b2ef415f8bdea6830e14239533f870a4cf633c822aa67718ac313877aa6731984136803f04014cce133933293bb10b421089dca5ab1e3c3da4b8f854a4b525a6c51d14c92cee59d8b4d04962e3a59dc24d16754cde33f822e9783112c24d4b4196fa2d041298bc0a66b19e4117530780ae014c189492191c2107c4904b9fa60e27d25cec43915512dd65ba8bbd16fa08dc5ce4b75a66a2dd41248b9ea66b08f411a8b84a66719e4998c057045d4cbe3508282a65b18b4981932d088210dc4ed532d8c5618b44fa843515a12cee12c8b3aa65719fc115532580ba08a2981d30326494ca62208ad0952f2a5c0638902a64f1a7c35e53258c5618b49928a95085a2712992c62b0c5a107c21089cea6471dc43b78aa4a6432a6c3b68a9ea63f00f404c531d80ae08b298dc05704514c6633c822ca62f1db4529531582320cd2989c101009a01c2988c42d084e10844e8530f8f3202da51ec439147926f621089bca61b10fc21989daa61718ac3168a89138e10e454f5309809e4bba983c43115a14c1633f822c86e30dc410753038c5618b42158429083a279a980c04f04254bfe26f868ca5fb18a431692fb80a603f297cd04d041d4bde3518282a5eb19b434652f380a20bec97752f1885a28c2961c00525854bbe3388210a5db029c96752eb81563172974d0c30e994b9e34692e5901a1f02971c05301e925a645d89b9129a076c46748bb92d207440ea88ba92d325a40e688eca5c3029c16f92cda59a0caa96fc67f0e814b7608c92d497b7017407e437786ee2f6c5de824d17090dde1bb8bc104a22df21bbc24904ae2e3a1bac3770b620dd296dc0ab05fe0a6296cc035095e417c05c52d7805e3faa82bd2d320ae1af291ac66d24694b5605292cea46b48d4969c0331fd54b462749078a59f1a8c170832f259b479414152c780a24b1a965c30705314b26197840101754b1e33792c585ca0cbc961d09d04214b063fe8790a57f029416d8282a57b114490f52bb8da21d3295cc4c70aba14f295bc05502f24a6a95ac6e3099e152a276c4ed0cbe010426141378ba2157430f40a9826e02a401452b38ba24ac6307861ea55f15fc38552ad82ce11340e445a990ae216440188150a7616a430f52ab82964522954ccfb1c120b1479352a78082197c27684c0a54b0b2c93d528582961682617d2851c6637a41218c2ea50b4a1411b824f18794a1663482391d213a060f681eb03de3a047648e6105c63ad261ace1d0376354a610cc35049a090412c8c20986b4a14129823b18694a169428c24a547385c1608d0885530aa47718e4105423c92154c2a905460ad46fe42a99c220aa476052a1a542390469682b71e494a869508d03056a331a950c2c10576384294fc6e70b261c4294ecabf04122a8294dc03d01354a6611d82411c114a5e94b92991c920af471d5299856a0ae47d252979c163cb41618f1ea52b0c0411551f791060ce444248c1a3ee23040ed81d111a54a4e71f8d2b056e3c8a948c37907894a3e19c8a60a51b0afc775528b854a342a944c301250d) (ReplayFast.packedGroup 6 0x4cb60cf932ca8271ad4a09515b8aae456a929c1b724a549760b0925ca3631c8c8d8517ba2f61d9a85ac431216953fe38785250e1153f628386b6a9f71b1c29954f98e0e1c0429754f78d8e53d62c18530a9e7117c8d254f18b360542a77c2d511120b42a76c2bf197d0056013801502a153ae3308c88a9d30f741d04aab867a2aaa6b5c72b0e85327e64f81151ad5539e2cd8599068953963b68b0ea3b71dd48ed54e18d2a5382a71c5bb07452aa621a8aa8a9c31a4432d51c98b2e4722a6fc2af1d8953763078742a9b7405430454278e0a509aa6cc5050a9d51ae0ce946aa9af14142b98530a7b3089418845a18b061c2a1cdc629073512e625c85a08a5718a42828573256a14ac36186bf217503a607493d8a9ab1fdc41154d38cce14ca2b7c5050ade468aa68c629256a42ea95cc801257142ee32d901b2175533e391844f0ecd20fe264883ea99b493c09454c1a982214aa65c605035d532626785cc8e9f18343a754c78296061aa62d0d521a145fe2dc917e8e431c843b154c3842e09c2a60c7e507b552fe33184c4a90b1634a4254bda06602bc14c54858b0e47bc3029194884b1094a4254bb84ee09c434b907aa13b0cbc106d09d041952e63f587c0a5e3107c97854b7943e0b5aa5ac04320b52abe2168aaea96708fc98454b1a766418aa57c1ef03da0fca41fc0e30dd620faa56c6c705ad52ae188831500ba08baa54c6630b3d529e3b187610dd211aa54fc435153d52962c784fca94707444c7549b833a526aa50c4430935527e0468130a93b1aac402549b882247ba89bc61d0c0a44dc80a54998c0a467aa4bc775292b113c25054938c0a06caa48c131291f014c096548d8d724d7415982bf1d6d311602f8c44a91704b409880d500a600a2a44c5890261408e2689022a32b465429654878b0e410a325c64b005152162148a7aa907162409645758a0a15d4298548180ba03caa26d44d0dce15ec2f885f30a96171c3b050878aae421aa3fc5890a5d51f60bf8130a8f718542b8938f229d51e62ef8638a82312dca0893b2a8ef105ca3ac6c70a6151ce37494548a2b14543a154718b1e1c42a37c6f723492e7621f8b9ca8db1dcc8d64d6f9a12315c0808d6ea8d7104c0da54698e46116c8d25467833a06baa32c66309794e662f0814b096e4e649b584a7202a4aaa2d7c611081616baa31c0b7042251863c18796a8bf085c13a45118d6a1442a2ec6172621516e1c085cca38b117c8e245a38bae168aa2cc5dd099215dc27b5457833a45d2a2ac72308ca1da2a29c72308ca4772a28c77323b9513e375870aa89b1dcc409544b8e461d82a24c7730fe5511e2c586990e1551161508e46a88716448214ad18e561cb456854418ee644f2819d033031d4f3e30893ce81bb205c02787b880cb00a460d821d00f603742688064a87f3174a09819b0c112c365868acd085a2b9a586c41f08722c32a1ed03d035d504660d9410a6df4dbc16947278c921c9aa1dc231099e19fc2a953aba11608ba328c6510cb21c9c9d554398cb219542558f62a86f12ac28690b8985b09c46168278a86b1de48d6543382be0e82a18c05301e550be22991dca85b0e841cc871f068d48e60479238a30b011c8c2542b897e01140d654298d560a72a13c6f90ec150962259290a847010c41854218606403aa0fc04327e5507632386490e75506e09c8346a8330adc69754178e261c9aa0ac22904560184845541381620a72a08c4cd211d503e52c8608a81b1aac14d53e580f60874138509983d207b41684aab83de0cec84c417382e610e42188ac282e72b9c21f8aaa82e305cc0b84c6b98d64f92a05c6070365424e27390928447088c1d15409882a1de425153dd8b7616e41cf939f27b9501e3bc9276a80b185ca01c41521c53076029809482e705cc0ba8c1c87230e441c785cca8031c8c3b353ff8e5a1cac57353fd8b6a1822635c6630b4d05c66e6817118d54fee2028988a7f3478c3b4474f8a06156436885a90e9d4fde02980d527654fd63558296a4e3156493851878122461a80bc775202d4fce332907aa7e31dd42515197889e127a06bc0d7232d4fbe071812ca7db1dd42504b49833a2d229f5c64510612a46382812c88834fac21c844115214fae573843515494fa62088775246d4eee30d90632775405e3739016a7cf3ba476282b51c054f9683184c10b4d4f8e30d8608a7c31bac071854ea7bf18a4264908ea1eb113c87a53dd843a00a29edc0ab062d4f660778028a7af158c2b388c4a02f078492486030a161a5480b53d58892402a9e9c3b7237145f68be8278a7a310540d653cf8e5a4f2a9e6c6c10cb514d62dc8534a2fb45f404b529fa53e1c229e4c1d527914f2e20385aea793074445f53c78892459a28fc6bb016a147a9cdc5792735444e8c69112a78b038481053c388aa03840e3520d8cc648329e0c05701314efe30d9310a77b052c0d653bba0f2169a9dcc27d07b54ede1db90ea917720a445d5311833a104c0d94aaf884a107c55749d9a62227644f353b5801a003c07950b78bba15dc85b46438c8620d29d9c147029e00a29d8c6930d2e435a9d7c19b03654eb614d864720f54eae25485970b99484600f859b24214ea69d48f410e063d129d4c7070e0a3cf29cbc5db272d44fe2dd913ea74f0d6468c4f319f263e8428e8d269d7b3af415f82a51ddd)) (q (ReplayFast.packedGroup 6 0x1a8c17993ca90734134838903f0c8220e2972c21125ca1a2a0e5c46901e21da430186070aa617240e555bf92961db44a355bd8126404aaddd19306064902adcc05d05fe08a2adbca590d56322c14d55b58b320d1aad9d397161156c60ad81c2ab5f43eca6655ad88d24502ad5c0ad01ed27464a289c383a62832212c8670847074c43d441b884a106c4e8841d1385106e20d84231389417e82f80beab5304240818bfeab4f137496c4e4b8c56392aad2c15d2001109620f8424ab470acc6f755a189c6016426a559f981e044c64a4a7d9512271c2188a7cab3b566c810846aab37057c0ad846aab3306741f79032a55b4224a8e92870ec1371e07092ac908b21146e3559786ce38627a4cf49069e0d8470d4f499c560d647a4559582723fb422183468f8700bc98087c31fd554460ce83e92065195ea0a83890cad4ee616292d2a24f0b9c36a510b877243aa3d5c77922751ea63bc917680ef0ce403b91108b5b1cb420393b88b531b4428185a9257514fe3d487ab1012200c2d6853e815302a4a8841f58bbe059c313872308ce210c893951103ea180431c85cd0a86442aac9c063045902a605481c4ab23177c8a6558f861e1c3aac6c409074e1242ac5c459228156260b38ff680ff057403f9012ab0f483c89580f6a37b46f43b455858d86196aac1c16703894246a5787350e460fe484881a4ab031cd420b557f865a1f443c192f2aafb0a64222829aa09f413c41c557b85fe19e43a053498b2e16642fe85ff269155e632f84c2aaef139c25e463f8bbe18faab9c5bb071255ca142c0a50d420a12abac6c70a5d55ce609822f00c217329c1d383116955c655187711539454e8a98472a58b19c411a92c4a6b34d64494556f802e003c04c4dbd85964ce26cbc17f03590da61b483671b790da66cb836906b6386a6cbcd9706aa366a6dec36b06b236f2ab6c017001e0252ab5c631125155a67908e3d046a3a62279c18509e6027296ac03125aa01caa42c7c10f964f2e108800505054e360b3951b24b3181c0e5521388d21bc4078925894ab1dbc6b54a4d8dce43cc8dd4a438cbe1a6a43ec415219120f63bc88128b0f1144909453d8a7a23bc9c6896b03b228ec43e8a53280e294229ec87d14a64e344b593cb1476163452181cf137615f452685871496155c28184c70c2e44f42c887730ed618e452a85bb0e5640847fb80c301be106429e883d1445161e43e8a53271a25ac9e58a3b039e26ec2c69027032e161c897929b026120f641e92baa79721f42ea8a52945f161c51791ef035a1814022852c945f521ca42487d8c1e55a49c6896b03b623bc0e889bb03ba28ec9bf8a2321ce28a443f887d2ad60ffc20a8411142e28bc3968339085e09f41ea87e3108e4f2c5289011149555ae9c6896b03a226ec0ed88ef204e21fc43e925314a155a69c6896b03ba28ec0e889bb21ce1db452a8455078a4fb2097c0e10afe04baab3c127033e070a9c6d39714a115f62be938caacb052c8a55265829649929abc493078522f61be834086bf22f40ec81cf11a10d5e9ab835f06ae3d529abcdcf069a37121b2c239049639ea1a9c96112ae4d5c4ca4351aaca0d446d183531c510d461b283511b8955967238dd306ae3d82ab1cc7909ba3ecaab0c4cb09f5557e00c801f01ed556e007955aaabb05249e8555b815653baaacc76d1425555e0f481eb077a09c296ad2d500752ceea0a822b0cf22ceaaaac0ab0539554e13c827300ae08c2960c4dd00ea4b0425740218046008400b9252aaa3222416a905a9fa3056c86c40a9831a062c029803d0151192e0f4864b10613a967978ea5048208fc11a8fd119023934aa7c03f040555360558294825f056c86381c3025e067c87d554b8326055c21881bcaa931874282857328e94046a4d861b0b2a18b40cb902721924dfc89793b3082a034c28490112a3a1822aa3c04d005a04040395545aa8a0b5ca1082d0aa8b010c444883105aa191c0558303053953b60298097001e03da954d2a929d9550e9c491bcaa8301b42b28006a7b70a5c9ed829a86e308f41b8553f8d660a6aa6dc187031a05242e085c502ba536a8e4c62d032e4722a9ec3a904120ce473e54e7a9ce2f52a9dc149035954e63bb9276aa6f0ee488355358c2e182aa99d1412466124c85755318a96153c26880f2aa5f005c116552d85920f8ca868347003e4eb2a95c24d25a502ee05180baaa5301441728210aa4f015c12f809aaa4b381c71982411bc536661ad8d98a833065c0e352a9aa4a4aa415a9418a553549468282c12551549616182c5057233eaa76d52529da32e416392a8a9db0af4a7655259c26332415d8e42aa47422c8d45521803a006c00c800d01de493c2c9551f88ee3fd2a8ec6b3052d182e0cb860aaa371c8c3b45519a1121c8c14e86b30ec14e36070938d0be217d42a695178b92070aa8ac65d0d35544e1dc9100aa23056c0e4550f8e6a1d82a80c3852a015436008800f07c60b2414d8653068d542e0ce8c06aa1300b428e950789ba12baa82c3eb18b9540e16593f2aa030c2412e8228a9cb016c02f85cd03060f0a981c3410686006432782309b8f371c1b38d9895c31ad414c4ac9959210e420f8b0495932b242168ae095eb1db43b88af4a5231dc4a724aafa5220f0a4eccaaf13b115263028548a3b7114c8ed518b8e3e462a94ad3032529) (q (ReplayFast.packedGroup 6 0x1092453c1d910cd218643381cd10f52176a2085910c4e0f2c2cb86172b2250e40cb8877039e21ea2f3c15b0bcd174645388b510ba22ac9c185d124e2203c40093850186229483a918310bf077443b485d916a229491d885d03be218242ec8b524764974011801d01ee22941e581dd03be217ca0c885d032e566c0e1525d914a22d491d925d03ba077c42f95ad10b949761e586550c3a196439d91c910bf075c0ef885ea4b33ba479582a71f8548ee9b988a8a13f1624aba507583ae21ea31fc5910c7d3aee233938c9b77187425384ab29f536660b381c8951f119c83a816724b12a366dd834f06b23662545cff72c1a40824bbc9771c1637dc1528cc0950f2a0cacb8f4895070d747a44a818352427a53fc255048639ea53dc1df1289295e07b9020930309b4aa7497d8bfe17e42e6497b810e04c24bbc977056e0aac75d497799fa0a8467546d98d564b6a36bc6d70c821b624b7d2911669242e36293cc8073137401c4901823a0cd244bc6a1257d225630b883c91273134408c10f182105560aa8779235a2042437ccf9197a0a84673481182aa1de493b881108a2065c30b91a7107a16ec8109587035d055622384511526585c228889312fe2044228845510de204422684510832076c0aa890091271144551486f83b6242a0aac76d02a9204622888110baa2a8a436d25306f12046b0b844708a2115420c88110c1e224c4bb898110de21b43968339080a1db48c488530fca21241ea874304f625f435c901126fa25ec4b7489388aa114455388110eda10648c48859102a1c6c39585d30c1e213c2aa8451088e05545478897112a404491d8a8b24e22a32448c76d154d2046226845108aa2a1c3b69617089a11444ba85d3088e29ec44988910c1e2a0c0cb902724a64484808841514fe295c5408811279d2a0644988910c3e49c42aa925d1501585e2289223154149169228830ac2b065c8f753c5892a1c224bdc71b22aa214c42493cf02aa25ea92ed3c501c24972b09c41123d1584601f809aa3b309c48ec8278ac1f10cc0aac71b02a91d3e21e874ea10f215c4019086a89b08dc78b50cf8ee651320aad11110aa1f6c0aa8339219d424e0229092ac1b037c236539582b64e52b05c469243d456e38d843d22b5031e063876b2c1349dc53a5523839a25c2886c615221935e67488d7905e23b5a3dec7bd2a45472e2468f0e91f3472c47d856311f1489e2cd92269cfb378c1ac8e7c86bf055c1af56078be61adab02d6051e2a3a3c11a8e30ac0b5814707823d1bcd581611b82491ce9471e99c8006818f031c8e34c29989630dc11a8c28ac03028c9e555ff8c9e1c941a3839caa0f1c741a14a6b8062541a4dfc6db0d6d031eb008a6b14c6031c3b595ff2bf226faaffd28f037257fab01c44f28021b848d85601a51e25c453595fb14c6031c3b595f988aa1282ae6ce91049a39c2947d39714e9485e7398d6705e23ae287bc3852655222e01e8150897f011425f472988a205921afc3390326101487b40c786be471cae680c71116485c3948a5d13824fa41d280c714be222c50b8209087629840c98a610e5a4a3c20287d98fb20dd2ae6c0c711160f0290bc19708aa44541e250f9830605ec2e6472986be471c22980c714be0e943b591db23ba471424f87290c0e172c38c83ff038a27040ab8a61251e43e2877c1c9038e172c303921694df15e48d1488d8c9e1a6a1afc76b018e222c8d683c483eb07344a240c7818e298c1dc8971018e298c44681f506bd223647f81cd21ce27021afc0c714c6471c53b876b0e46113c3b1860710860ee48ff40c794d61dac53780c708ce07d48d6835e83eb1dac89e40c79116285c3b58a6f28a6297418f872328021d8c37385f303ea270421490ef01f2031c6b441f58e461d8c2f9945308ee43bc0fa83c89117222c1db83bb14c657e44b8488b911a573444555f991161dac89e95f8911b222c3b59277155d222e53b877114c60ef44b88379111a222cb0095fea38f471c53b5601a4e6076c47f55ffa3fe29daafec6170c7929be3b78a7894d71dc453b4a6594ca15745374a6594d6156453255fb83a22702afcc1d911fd57de0e78970abeb49dc1bc55f3809a1374039922b0d1d53561ee83428d13136425794d50d1154c6a9880f8abe3153437955ef8cde091402882f125c957b6336868d104241341798816a86745fca1955eb848e4b9e33784dd25ce205a01cc039006d084e027866f048e084aaf4c61924d5579e02a817d0129579633792e4abc705fc1e4543da83650f2af0c0412355577e28c8117125d5776a0f93baabb7146449751cd87ca1c541a345778bba15dc8e691a2abb306b48f184990ec5575e8b181aea4d7011c93555d59086181c8b65533811a04a29f6c45327d942c6858874c8a3f140c28f453b8e3614ea911c61b0296176ca9950a5a72e25122f3d0210c5a00740118651129e03da22ec45d214914ee09b86d1101e200486185e70a7545ee911917aaba700fc0c3556782b6431cab390faaba30afc63a45a98c1a15642d4487d8c3a21f2ae7d13f031957363b591acab9718740cb918d035d1d4621b86d10e5e1d42ae4c61d2621571e30e94930a65571693190e289cb1734272818c935b4e4c9e348e391c628840ea81db135a45044b255c383de07ac1cc55c183461cd423083f8a797044c05b503f8ce2) (ReplayFast.packedGroup 6 0x2eca2cbcb3d03e22ec4017824b279e1edc406859728722eca2cbcb3d03e22ec4091802f04964f3c3da878f0b2a19cca28859703d6004c5cd804f00e6135c26d9579175d07c659e81f127c62ecc37e8b3d03e24f8c5d98bb7289a042c5dc8b6683e32cf412591b703e20b4ca4b870317652ee65d98b3d176e31a43838bb8a92f46dc14f81f116aa0b4c37c9235176d4f8e8db81f127c60b4aa46c07328db001405b4c69805e092c9e787b10f9e1ebc82691b7053e0d845d5944118d22e6c5d683091ad951468db81f105a55136017824b279e1ec43e787af209a46dc14f8361175651045cd82650cf20cbc16c82ed0e822d9aa20c2e7296550fe16c832ea873092c9fec4df0d1d4f8e2ca84d709ba2ebc2929464a7af19b497f53cfa36e0a7c7f553cd8b2a166c948c17f111525be4b79291161546de5d291b7056e2d528dbc59514e9165e2cc85970cba46da9c6c6010bde06ba9c2c4610ef54dce026810b00e54da65a3868aa6bf18042f781b28ad716cc9fe43f5895e0fd42b5535d8f2a02e29a1c6190a611e86a5c86d4819f14e497987bf0f42033a99fc4db0a3223ac34c892ea6270a8c69742b1a6264cfc67182b119f54cfe16382b31d714c4e6828ec3055e3c9a975d48d26ba0a9476c52dfa91a3c626ffd2df056e0afc1528dfea5bf4b7c66482a119e54b7e15382b9196d2e4615b82bf17214b0626f9234a57f2084411904d0f2a451c00080bea55b16549f14023803a008c07952718aca158c4a3525d8ee22c6291dc61d23291d7e2e3875f0a953f5e2f8854a8a2f145c69d8fd70a363f6a90ec4db2bbd151e31485bd0a8e18224b7c76f12dd145e28b8fe30a32352228bc5170a3a35027a4c0ab01e5366e3b7894a908b11aca25847086bb21141ae836306c2366a543cf4906aa2a1a1aec35d10891f0e33887c2a38f135c8d55003a00611aa841c6a305e64c248418282a3870fbc9b451bd805a045c039427f8e3e09fa8dac38d06124c0a437c86f236a381c1528df2a36b0adc1558eb6a317068c8da50f789ba00da877c5cb2ae529f620d8a7ca1d300c496050db805a4c4a869c2c902e122ae09088aa8a3f184428f49bf8e6626fa83ac45521dd411639192aca00f0adca9540a7854e029a748c4972be9379e18590f69bc70df4a6a44f384de13ca6ebc03f2a4d35b6132933e9a8f0c14a8245498bfa152268fc2cd29391446058851095c302c45704d07a386108a66fd35f0845332e191831d14c532d617f87410c9a4b6a657c6b1287d2e762168b9c8e6f1cdc8c54ca39b520aac6554c6989064112262c61d0c361312629c30d25bd029e16f80a7265d30a611f823d185112e630c84b8987b30f46298e0f04823942629c23b046a3cd261ecea91cea09346f34c379c6a0afc65e4c2f985e30dc803825704aa30f261bcc2f186e39c412c8e90985f30bc629823f048231a2629cc2f1896091c78b4c2f847a09141218c5284a309446179525047a091470842519946573412482511ced328e6f18ddf04ae37a2617c2350476513245bc1ed24820d5c9a18295003a03ac27f41c58c5a18242e081c49143368c6ca8ca71b420afc063435783da003c01180ab09fd05c60ff905b0c8e003c14d408b882a29640f6862d06ae4904450954d015603c407580df2a7e0a6c21193430ca61aac04588b7068e065c7fb8729228217041bc8609151a1874023803f04ee32bc34c8a8d0b2630bc65681711946145c28d83631a3d30be6178944995f02acaa681ed01e2108c394953f14b2065c3168ff70b82182430e8b20995b4f5c46585651335328e649851b0a3a375a649ccaf069e32b2617c8ab238d22de31681971fee185c2e086088a3f156c28f408b882a2284055829b0d5619343238357248255340759343259607b404584990ca6191c873834903fe2a32045c0f108461284384808b21ce1ca4557408b82b61a6c2f0808b031122ae08f81131a012286a0c8357882a0554228844d092612549fa82972a9a0a5494386470ca6003c00f834906ae41ec45048a7914e0b9c1728ca2914f337c1768c9286af0d5c45382b9058a334468382fb1929229e4538e791e860bec6b648a7856e33741738d4686af031c1ab48a1914222a445380c71bda0b9c72e48a99bbe385417d8d50914f0afc65a82e7199522867098deb05ca3562195c8f10eda23b2106c20d0655227618392ea8de3059ca1641cb8de2072a3a9c4690de203c48bd81cb0ea646f2433c86721a522668b488678b9643b231fc44521d1179e3bc863e88474dc42f388b510ee108c45081d103ba21ec45284471fee16ec9c388b090c3074443d45e7a6c222c2211c4231156179c45a886710f64dc443b886121ce2274396937326fe22a444c842f114e22dc3b685a890cf179c45a9371185d21860ed88668bcf108ca1a887708461de42f3913d10c13a4e0ad921c98430ee4a4b4a5788a65142453d0e721b211543ba85bb09424e1c557485d9e360b6c749462384d6508a2f3c423032e18b41e585970c2e436ca1c45d18bb2499a212c5e11c95108e4528423116a109442f88b51842077c4334423914a10942f388770b1a51b443385d10845179e45284250b1a229a2d5c5ab0c4517462ef85e6884b22942e8885d084a295ca36886110ed295e3b98023003a469c2dc85bb013e295a212c6170796195432c873b2392))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca412c825066558d66218ee7288b510473253e7980634c4a208cd6a35f46bc77482bb19e946be15282a31a651b7e36f8310849f093c71c8e1704aa30ca127c24f18da092462b424f849e46ba8fed3e723fa511479551fda3fa0a8c70b5633895212ac2a584229a4758ccb1a8cf9057a348ab1ac2c705763c62b19cf0f1a360afc7be563182e627544f184331421588613484a2a6cf152c989d2cb0dd62b842a64a73815604b2536c1ed0dbe3172533c70d0ce61c42532ca6514e629b42b18a66a54712a49b384229813302495182b505763332604cd331c8e0adc79546df8dd6108c36f4441ac4211044e5843714212fee5fd8241047e30225fdcbfb04b2336a772cbff19a2091c68142b1856258c477282a526253b96b188ee5057633cab18c2bd057e0a9c674562f85ca3992b16c6610cca49b2b15d05b2c5300fc094562783e64a0a9b3c57f0a99447e9b3911eac4b00fc9f956239dfe386415c8f52ac4311044f15365a32613fa6e3d5c31b8e108c88b511fa6ca381a6ffd42d074204e488f42ad9bfe0ab2aa6c2952a9a587e05781c2ac3b0a946d9834f1b69586e15f8eb49b5736ac6d6835b1d8d36ae1b1834f1b5558666d78da9057e32a2658ccb1054a0acc6db4cb199560a9c658561799121924a0d507f852e0a54323907eab474fcc96f52ebab0e543483d52dfa5d64b7a671c2a1056e33d2402ce171d8a0aac68442ad900a0ab416295a2855b32e41568ce2a6cf4d9c6f982a71c692e4e5c982bf16f9583633a869aabbf422c33a8250946328c467e4b7f869e2dfaae6cccd1c2e0a947014bbb857e2eea61bcc371c0d56d615f8e34ab2f565c1b083631b45565e6e7836b1c71561e323864922860a6aabcc26120e555de01f905aaaeb0d0c1a08653003e0a6aab9c3591ea54d969b28eb6aa9f0a946594bf9aa9e0ae415f8bf8aa9f30c415b8c0aa817048c0858c9e946334d415c8cc09457396c15c82b71a9126ce03589b2944f422c98e4a25a4ee46b40a84a1b8086506c32488308de349040b381c90de257fc3a04a198be6502a21ec43d1432286c2198a24887b10f421b842f145510f6513843d146154960418186a81f180c3ae8552a6871b1c84f8589295a0b5483b94132685448688b9115832e4482554c15b031129f60aa9114900b37fc7098ec3055634121a9c3532a4a20140ed81cd13e120161a981d92a4910ee402940e8837106c53e8aa9085e10ec4ed4aa99552274aaa1c5bf2a85549ea938361069e3812a95c34f19ed549e70383591dfd168e309906d0b4554961a9952503ba073c46e55259252074446a518b88c2462aa89c30700a61514093935caa1300d4257535d815603da3c4d35d0f11541635182f3050553ee12382f301b9420e05282390556420a9a5c76f1649037601680dc9a8f07b46a3934aa253186489454f584c2314aa74c665059e3222a6ac2a702160b7c05391e5a3ca0cba8e0d1c10c711bbe39887330dde49429bdd37b1ebd337e7d48cdf1ec152ce0f581ed06214346398873321a249423ecc3a906721f6266fc3d31dd11f6621782090fb1008e254842319be008c3738552a93b52a4384865f0b3d525e1db8c52a8a3004404c544d82be544aa1cc2d11bea031a972c0510cde0b9497253e3a1f606229ebc5db20c14f3e3198ea2a797010c101538d989a091c79252f78b3656d22b8c571225142b6181954c9bcf0bfcaa64b4d85ce2d32634c65f2aed2ed608282ed065d2ece1b683c6975f1004197436f85ce0dba5d5c799023203025c6c69f0a3a1af25a5cb8d049a092c5a54b8d967209645c64ba984822eda5d2c25d1bcd2e6e18282c917350dc6171837097370f7c9434b778cda095c3454b6b870a0c249924b5584be4c721b7c23d06de2d36338820e967b1a8c51f866d0f9629c63f586d294971f243cc93ca94934c3c3e44a3f85c24bda259c2e10d460a0c3e48799215907c60f88b77096626040f88b77096600fc5d285fd0b3216542cd85ef176628fc5d78b5514964f341348b6b11122ed4299851d149209041ad8b9b17520dfc1a24a4b967a07c45bb8bb317562e9412b8b55147e2ebc2fe85ef0cca2ed429982bf0a3a292c0fc8a70967b07c45bb935f09662eac01f883104be4e341a78ba8947f16540f88b7720ee12cc274918526be17f42f78531059e4062259c1f116ee4d7c6348bab167a2e9451f866104d646048398a1f284600ac5aa829f059e2ebc5b58115176a14742598a698ffa1e6c0604a3f83e22ddc9af8b3d174a2ecc12c8b55147e0a7c1678bb514d22ebc26e95090a3a1fec4178827168e1a32534c1f116ee17f42ca85ef230a53d483b4a3f976607c45bb8b3d0b7a16cc80c8baf09f61374534941f147e2daa534cbaf16aa2e942fe85ef176a14cc15f8b4c947f2cf40f88b7718d22eac80c8baf09ba2e9412c8595007228fc53487f506f209748268aef17360c6c40b4c6983e22ddc1d28c6906c62daa9c6c5990b3616fc2e0834729d20d128dbd04d28811dfea2082e7047e1dfa8c0c26b040531a62ca859b0b8216cc021818d02a12ee61319346976f19bca944bb1808252fa5d6c23b16cf19bc34645978c0246020f8c361175607c49e6938c83e32e9459e802f236e0a7c1b08bab04964f3c3d787b70f62413440687cf03e22ec40918597176e51041978b9b05b20bac5d68d6d27ae) (ReplayFast.packedGroup 6 0x7d60fa945711e5253632f906d036908265598a9b041228e2479c8f303ea42cc47981f52c262c2c0fa819d129a2facb5948f383ea23cc5734beb8762598a573c19d129a3fca552c3bb1fe5295ea5a81ac91e707d4552849f08863cac25188f317da2fc452b83790c364c44acc8ee9279e2a8a52bca570a792b0e16590c4954b465c7954967821e36220fac1f5032e45d44b34a97a09a425a4d9d2c71d4526362c7812c92cf07d40cb81b312b3186c59849518c8e508a4a6d0bf1661244e1738ea29187558c7df48138d665552404c0df025917aeb0789128a032b9c561842f154907d60fa85008baf230c4c6806d12cd0326064895900da2532064c069136503160648a97018a032c49340c991aa27b406489c68a2b073449545018a0244f4b529277235a5ad44a281d912bd1406b5b8ff283eb140430b91ad227a469c40985d70a2a07d42519425093d07d607c8d8903ea254228ad1a70bae2832280c5150bd6283c5728f2b17d62fbc24f844b232e140459287bd157514060c98b3515821cbc888861110a62024280850327c22cb28cbc947023234ca2f5c4411f5211d479584a3070a0edc75185eb14a5295e79585eb2c7e3a8a2f5c241046a08fc7df96931c8d14562f5851492a323344a8897e8bd7433c89e91a72a7216e452b80f91b123cac08789448a2b2fac5f78a0f15ca064c8cb849f1e5610642298aa316464f3c308872d07b61fa43f185eb108e145469956b7a72e2cc2b5ac1cf2d4d5ace1e18f80ad63269c59a8ae52d5f583c56053cf85b60b7c17093ce99171aaca098c8b05395ab69d7829cad5704f430456a9931e073449256a7a4ee2692b52d2771611234e21088d295b718446b5441fad4a2bf420f8adaad4b10b421c8ac6a03b504c80e56a386063ea2b50c6b30e7551d61ab940c9ec7427c2c086c728ea520c83b82d30a0e037caaa4a6d94da1ac40578f62ad3f04c438292a8ad3b08fc6f655b5856e56d2b4dd57720b6010c0c34cc999920d6468a48558afe2cb23edc7db11d201bc49147db80d601a4519437b90aa1f6c1bd54a1881e5282b37c00d03ee59bab4cc44709355a5e395872d15d15a5621b86d0ad27260463c56919a3638ae78782b71c555a3e1628f44ad1b306c9ef568ba63a04aa9e7cfc5279e3622a52c08f29495a2621180e12545168636385a0ad0f1a8c027867105e65a1610894b90da55a0e8d582d6a32b003c8ca43298652241c191831f11d95a0637f812aa32b14248ca496d80d601b44b64901857e24021afc43106bd449e338912680ef1cbc03b525bac66496aafcc7752bf12a0e1d28a82a1df170487756658e6a5992a84c51d2a11540602e95008973176c25c45498bee1522b3fc6e10db61b9c211865a89cb1784272509188b64242af6c2472bd90d7e396835eaa23104ca88557f85ca55fa03bc43300ed3a961198ea4ac071dd4b0155bb83da56ea8b2c7250b8e1c7c8b248039006458260ac1051829594680c8612a99311a43764d9b8b22366a6c5cf2f020a362a9f1d1190ddd41ae2c4906a8a171b74147850a8c5318a439294c8a2c3140c8b046ef82b6431c9f144aba1e6509a254c4a909565942376c6ef0dd959f625a852eabff49dc4a25023abfe4c72731d023034a398a7a5ce2d06b23d2ab3dc3dd187559e63818130a577108c2bf9632a2c3155c8b044b9829a12e2843c3010de51b4636890872575321e80c8c86ac9f427c2c0964ea8eb1854a3a56778846493a7bac48b1ee959d61048e8a86530ca41918a20ace71a3c9158074ace3005c1185593ab260e7ab37c08523b105760ae80790319408e0779022ab2717348459592ab07118cac14a5d8d3251c2511c6450d2e554a23ecfa908fa3e02193c32706460ca4511432792120c7c477431b86360c8c1938a5c8637242418d88fe8ae318542b8566d8532003c100535d80a64d720e5c469039649042119364839711a40e580f10b960722b35c2cd27e959a68d78f2a85ef359c17b8eb8accf11a418a566588c2068c1fe561f98ba2274b0f51a9803205648d446898cda1a22b31c3a71309008e2558022834336e461d8f0c81db06840768028a8eb1614a3a5661a09a205a35bc2351c7d142e28586b6a7c315fc9f0565f9a1232940888d40acbb1b1434a8710acb715948145659807e0b42b2bc37909391d3e38d874ea1a304c438282d68e43434439056558b121b1c84f84ed0e21561635f9584aca7427c50f94acaca3154c211564fa0ee52b2aa1c77116111ef621c81930e5e1ef22d7c7350b5d1ffe89e89448f7b101403b45af834618b423091692a86402a28fc51f0ffe16ba1cbc51123850e561ca83970f791bc685986f0ac9b0e2c1c487bc9553177c5544e638c2a0e6a6bcc03f2aa135961288c2f1ab700fc44442f19af20bc46b08e63258e3ada178cd5b1aca0bc47384db59b6a0d6c77f4d5b85b60b7c6ad496b87620ebc4b555178c0a545ab25c34f06c2591a93fd27f1eaa0d847145649887a25dab23ccbb1c0a0afc712488d8c922232b22c3bd231d49fe1a783591c7149f693f927cac870d3c437563fa64a4c6c0944cb1996258fcb2082a717fe334467f8d031dca4b9ab20c35b1a2958fe15282b32c7b0d6c784561999625862b1dc241176f0b947f78bb6a45b013c337922cac733b9c1768d62abe700c4af952a389564a8ab1bc5f10bea)) (q (ReplayFast.packedGroup 6 0xb7c16d8d891d46097c6294549800a3ecc5b386631a66391c2a4829f0556414c7744549800a3ecc3fe92a71f7e34cc01981f509d23ee45b38bb10c36010433184a709ae2fc4795811d049a401c91a87b50f6e1ec47e28799101a1f3c35290a3016e2eb4346832f1b1202840528ea30cd60b6402985491dd207ac62e901521751ff60028fb316ce1ff40238f2b2a0646bc69981f516ce00147d987fd008e540c77480a518f23cac08a802d09ae2b0c7dc84e71f7e02dc9e7879695872d9c63c87fd000a3ecc0238f2b20d234cc08a81f509ae2b9c56188270d1e3efa834c23311112b0e63c8d331e5604540028fb30ffa011c0168b6703ea135c57387d315861e5c3c591bd009e22241308ea2958702dc05080a5065e3ba416c8ac28ffb34cc63c802d03ea135c7238f2b1812045412587fd1fd6391a573c02d0f321e3c57380b696cf00147d981f516ce13a4953871096cf3f0c0028fb3094e07d426b8d3318f200b45b381e9008e199c8c284c51e56045415f90a71b124b0c7dc84e71f7e09649168ea300ba41a49d980ab05aa4062961cc791a6607d40028fb31f862d9c79582bf214e362408a8667008e13148c281e9005a129c26b851b01821e5c3c58831203208cc16a91bd0156012c9d99068a3670a7c80c50a7800a3ecc33380471a6600b40fa84d72c021e5c3c59547046620c25b3cc79005a135c72382c51e56045412592d70ffb1ed43cc878f291900160fa8d33000a1ff401f8f2b0ff63f0c62881f5000a135c3fe8d331e561fec7e18b6709e23efc25291971dd2079405286f91f8a1a8c33690a7147d465e33286ab20bf0b2c3644b679e5634cc7dc811d14d20a7cb3493391f7e1c3c96c92cb014636223fdc4d7232e542415f8a650ff629a44898105105e3ee405284ad9b1212b477447fd800a34cc0fa84d71c8e1ff47e18f2b181229a47dc84f11f7e401c12687b7101a4c3a534c035023a2d9a489c03520be12ba3fece47006a135c8cb9509058a1fec3fe882f0f36030405f80a501463ba46c484ad02363ee2256d513264e3f12002c4ad03ea135c6998c791e5604544898a651f860014b34956314d213e2002cd3303ea135c7958c79022a29947e18913006a46cc9618fbf04b24f3c3cb90a3016e362400280a500e63ba43c882cb2596203497a8fc4a79f09640d3930fa5ea4b5637c8fc4a58734cc0fa8f2b09ae31e48d9811514ca1c0c7e151b389ae31e408a80351f722d9e28c91b3018129a634c92a494cb00d415f851d14d25422489cd331e56045401a8e471812092c01d92d50f6a001498748fb848e2d9a47cc043035907d66998f2b11f207d47d9907922ba01049538e4718124e5c7df8033200e1ed43cc90a314ca36247dc812722d507d647c8f2b1a6623ec0fa803f1226314614f93f2922700fc9e78fb90e061be47df8fc525861e4c3cc90710fa604646288d8900a6244ca1fc1270131244e119825f12260cba628c66518a20bb4774832f059608cc10052c38cda00fc01a90a31b12014c09380990466097c75182e7023202dc961832ea79f00d49e78a650f2e1e4c3fc9071287e3efc26c84aea87f1bd46de8fc5249f3ba40528a3e83eb23ec699803511f23cac0fa862f17da2fc47238c0923561ed43d887990f9e428c5328d891f72049c38186f90b263efc7e28541049a04641978b8f05b20bac7748945201e3ea430d91c2a357391c01d9007046608d47df8ea30cba19e434d4a65823a4f3c06048fb9a6600d447c8f2b1f860afc28e8a651f7223ec8d58fc31e560afc01a81f50c5e164c9278d89020a428c3cd8785171a3f1437e86e30dd63efc5aa89b2a49f00fc029926d04da026247dcd331f86147479582bf006a0b5c47d91ab81fe030487ec7970ff2221a47dcfc30a3a3cac15f811911f529966998fc30a3a3cac15f803511f207d4317811d2b3203047e2879720aa1fe4a8484d91f7e19cc4c08d331e563f0c15f8e4705ae00ec5328233046a1bac98e8ea291f343f47d991ab18f23cac87e8fb320f2391c1258c09094e23e4699802d022a2fb45f882d725ae1ed43cc90a3016e362405080a51dd206b4a1581ed008a186c0a3924f031d43f687e8fb918f23cac699943f1f86558e38186f91f7e31a47e252799a6600b479581151c8e30241259279018150fe7dc802d022a0afc28e80c10f2e1e6c3fc878514d62e347df86fd1f8943f687e88f895cf00148de48f99e5634cc63c811517da2fc447c8ae71f721c0c37c8fbf1f8a09645c78ee918d23ecc83c94650cc6391c604861b20da401c89881b50f6206743e7943f191531a612c8115171e3ba4355802d09ba4bd49168823104e3a8c3d8878f200e551c7238d8905964b6a573cf2b1a6604545738fb320f2198c723906d06d6374a573c4db2bb523e66998c79005a3cac08a81f50c5e2fb45f88fc3057e23e47dc859315ce3ecc83c8e4705ae092c96b87b50f621e643e790a3016e0cbc6c480a1014a0b649368ee918d2186c0c74ae798f20afc0168115095a147449780c12ac61e6c7df87850dfa2e347e248f99a663cac7e182bf022a146c47c892f05ae136c57355a78be2524a96cc4d925b156660609065264d4b6628c92d8a84b1474ad351aba8ca06dc8d553cf8a3614647e195e11f65465e28d851d1f72425e2748fb297df198434d4ae7a0f23eca479d5f50945) (q (ReplayFast.packedGroup 6 0x2725f8c259047e3a725f6c05b01e922464488aa2975f1c743b04bab8ee2294a5b3cc4318ee30e416d832d15871f443e68783149b41c481f4a17a47e269a4d9c771128d24066a6835b1ae120be4178c7304aa3dea417c25904ae3182408c11f1021202eb1c82e105be361a3fec42700091fee17e849e8f431e8461582591c811e86126824b18e51d2e17e8d6c8a9304947db453984c6128a294c2e725dd148e26b84c08a4313742a444af85fe520223ec12302163602213d2a905ae031a1d6c72112dd0d4633887a1261108460f6901b2a7d03462c9896f2706293205fc4df2bd90016002851317da2fc479583ad017e0d447dc80d1084e00fc33282111f7e148414f82010466097c1348ea3095e3ecc29485231a6646bc08e92cb1b122ea4172904d0f9a0ccc23e830523864fd2257c66f09b21a344108823209a1fdc5d484af1b12000496591fc8a433cac1a88fb904223efc21380d1017e0eb400285131a6604742908ee91586029405e87930f3241c43e9874b065e08cc12082571d463e0402b9337174a0dfc66f45218cca00fc16592cb0402362412f89b2884f30247238f2b04223efc1a88fb9000a144c480421181a21bd405f40d1817e0eb4068829f2c4a3022068c3511f723cac7e280050a2603447748d33023a02941088a3e81a3034405f83ad007e540a108c4270f9103461a88fb91e5600142898e47142e391c1a88fb91e563f141088d89022203449628ea281a30d447dc8f2b1c8e08446c481111f8a0eb433c933304ce4c7406887fd062a09241c28f8081a33f147958d8905da0d447dc85390222001428982fd1f5234cc05180bd0f261e643ce880b0fa6034436b842d066108461a88fb91e563f14002851304223a8c11a82e71a6600cc08e8baf018108467e283ad1e56001428982111dd234cc01984b286a30eb41a880bf007e314405f92d5017e0d4433283ad007e001469985251f6600d429385211e56144c5f68bf109663ba435582cb040208cc12f82691d4641a417391c3053642b40508d89020a4b22259c0a509650d4605f80051812391c69985251f6600d479585130ff63efc1a890068ff702fc0028c091a6614947d98035075a3cac28984f123560d465d587b48423099cabd40bf875a3cac00285131f8602fc0f4803f16ce3efc1088fb91a6614bc15f811d094e1fec7e283511d46090433792c711fa36247748053113a06948f747fba64e56644178003084f1e6405e43519f863cac12f8c530cfe362498e83011dd249641a842119f862d9c7df8f2b017e0eb400285131a660afc3fd82111f8a109c75182410cde23f477495131b1220ae08292c6884f00fc02b825f0b120262108cfc3000a0eb405f8b671a661fec79582bf1f7e144c34f866d264e20ac4178785209a41c440587990faa31a4751824105ce2ea481f9127169a1b4c196832f042236247748537084e03fc02580ab2d4603da634c03f000a144c02b825f095a02646c480ff014602f23fdc3ad1e561fec84b4bb1853e416a5b3c0bf13020eb2256c053287d02fe7e18f2b000a144c72382b9017e3ee42568a179f7e2406699811d0066409480348fd8d420b6c8ef9484895b3f0c79580bf1f72391c15c83ad000a144c69982d70a5e047401984ed0182566430c87970f363f1429890550f0a14249dc86bd046a1a8475191cf1dd10d46350904b014d02fe7e18f2b1c8e0ae400285131a660b5c01984ad1d460d447df824d200e415c3da869f0d421e647e28ee9017e02848e744ad80663cac15c83ad000a144c11a8feb0f5e1ed43db90710f321e1444b84ac86a30eb42788e471e560ae402b933304ce285c1248f8106fe1e241a844ada14612b23c4c17f25350eb679580050a2631e41d688fd053e24047dc81231a6646bc3558b671f7e096426f87891b124b2c96d8fc51d460b9c06e4789805a028c3c4954696cf31e47958bb1075a23f414f89011f7246bcabc8ea316ce08fc02780051a6600b4091851328820b9c3dd87bf209a1e543c787cd017246f419980a10146136c8628d891f660c0c82c826b08f9240696a80051a6614947d98c69120123f61d68c791e56001428990bb1f72048c699802d01821e5c0d388fd1f7e09649fe522b85b6084247ec3ad000a2ec47958c79217634cc01685131f72048c06087970f061e4c83886f51a6631e47958fc528823a8c9278fc51e5631e47dc812305961b646c4812b29b214e447e51fd84220b6c77450bb800a144c2928fb31a6600c408a80c10f2e1fe453589018e063efa1d6cbb118f23cac00285131f8634cc01682bf022a03043cb879b034e1e1485d8fb90a5e2d1c1d68fbf04b24bfa1d6cd33057e00b40028513022a03043cd87850f2e069c3c1878b0f321f4c85d8fb9168e011c8fe8ea3009e08fc980890100e20eb48c08f80a3fb098450f50bb8a260afc9938fc50dfa3efc12c9368a14f19fc3588545113a18cc84486f2a0d33cac23e849d14c52ec663c80050a2649e25b3c6f51f892b9e27390788ffb3cac77491fd25d9190612682db0cde2eb44108823209a1ec410880011fd51526018937324564bd2141c2db0cde1a34406948483eb5104a5c9126800b34cc0fa84d7000a3ecc5b387fd09d201049538fb91f7e1524a818ee9014a3cac08e90692cd24b3c7e28ac3065e1f443e681a720e20a0c320868c9587) (ReplayFast.packedGroup 6 0x20c21cbc6db0dd235b41cb864903f20a648228297003e0d149b643978dce108c37086db0dd207a487991b1278e317400f83412989025e06884830db61ba43fe8005012e16bc89e9571120a031c16a839728e22fb418f89b3007e06b4ad9809b002e0064a85829c936704a489e889d21120f044178bec8e4f1b9c21186e10db643cc6a38720872f16bc00280d10ffa120c04b913d0dd255c448280c705aa03fc37081e90cc22fbc1cb84d70c364614393808f263a26cc7ba8bed047a335c74f8a651d311c9e39380d0920b0c645f645af800a03443fe8483012e1ba44798617235a512483c8bef013a1c446b685af10220f2448245afa20616bc44e48f3975655c204bc6e708461b8436d86e903d2025c89e8a5d1ada23cc01f808d00f6493426a81ad24a606cc2f185ef168607e4907829896871b9c21186db0c5607a487985cd026a301a479c6db0dce1ba4393871111e604a24d9c6e7084607a439086e708460f0c1be94c491e7108c31581e9113a4b2c05590a7035a4224871889903f209dc2f780fd21e65392393c6fd0261025e36d86e70dd207a439387111ada23cc4d9803f25a2097c5a18617235a1fcc1cb809703f2005c14c4b438dca55c419182e51b0a326c8208d7e93671ba437386db1ada23cc0f4881113661b9430b91ad072e07e482283c2872f1b9c21186e10dd218ac1cb49b38dd21b9c36d8d6d11e6204439384230dc218ac0f482770dca185c48081f9072f59fc86b87210b320e5a480d04510650e5e1cb8cae91e7108c0f492cb244a19ca393c6e708461b6c374862b03d21bf4330826d276259fc87985991ada19cc23e86e50c2e515c65746e5936624aa339c0f922d22272241c7fd01a2001424188f30ce6127c63087110afe35b475186b1060a2f8a339c8f309061ff406880050ce61bac3728b631b361c445a1803f18d23efcad095bf0b2613bc06880050946127c5d2844b1ed64d6c5b489010b9a1c9ca114f6b821e360c1208d5c920300149ad8b69021e1734a0b890096872d0c8d6936309452d0e5a180049b372d8c06880050ffa23cc37e8bef227656fc4c0847c96c7001406887fd090623cc91a86738ce61c445b18d6d1ac656fc4488321102200fc7df84a3204206b40bf89689ac7189c30b91a70b66438c0d98607195d2d0e40895be8ce719cc37e8bef227656fc4488b4308fa4c741728c9b023a36025f2cd9b1ac60b6c6ae4b438dfa35b4536889d0156584ca188b4291e7120c3fe81e901a246f438888f30afe128c24f842306f20edc929861b24e64c3423a8f6b262232247f88be38c8a1bca479c00501a21ff42418be511e648d45f195bea46b0c3c24f4b278eda2c9a172c10505ca335a5f2c00501a21ff45f284829b370b7cb174be5a37a1c4447995bf16c62f8eb10881096c7440cb09889d1ad92d0e638811d180529b609181151a55120e3fe80d1000a25bc89e8617235a1fcc91a809d17de1c4453684831022366a241c30f079220bc2418a3a94db00144b780d10ffa185c3f9923517de1c442bd91ad227a027483c86271ada1ac428886f30c8a193cb369279113a0a74536881101422d8c5f38be517c650945a1527992de185ca11946a97df19cc5f752358ffa00140688d6d12de185c3f991ad227a48d444e92790e22366c408803f012e006451281ac9b3725bc6cd892aa4f3227437e826d1ffe49664088944a49f227435894132be148d6a2b896e98230c1424f447d88fa31c40888c10a3fb09cc33f9552974337946ab92e51c810d261f8871506912da65f28ba125ca2da2843c6b10cfe421a5d5d1fd063e2eaa8fec92b06422fb28efc03f268d3ba660d839e9d133ba474451bd84d6128a068c0d12357001439e8f2697db2eac51d40c18ce25a1205ec0470a65000e05e80030181207607a8bed1039449e2df85ff0ec10eb639a873321ae494410f821b08d503463fe87090cc203441358ea281a300146b6870d01a215cc21185850e121ff425183aca1771a6c85595be875b42ec13683aca177287cae343ad8cc218740f4800504c20eb44b7862b27621d84a2585cb0b7e171c87985070a6618248e18047032e40549aa846aa12f44ac04a5069805a01ca82bcd3105ce335a825c25d094503460688708a07f1194a0050258b6e16e47e2c685237512be05584ae9f7f579c25140d18ffa26040684fa995ea2bc2774c77126953a2657e876d15f103463fe80d118c34f2c0d640d18d321ff413584a301a203fc3fe826104d641e47748e8918c13ba638680d10b224aec3fe9079000a07a4245896f27621d842dc926716113a2668d8d231efe4e04744802d2882518406043ad875a0012068c7fd0cc20344751d423035924164828c0318ea3184637848b0a3a2492482cee90916120c9c08ea305fa23ac18f89049eeb346c7be8a651eed3ba6474892504aa4e02751ce89270208fc4754d899806047400340d18ffa03440024d6d85aa0ac406340d184d6098433086990d26128c0684ccb822a34ba068d0790e1a07a466581f7018e0ac4691848b01a2184c5844ccb83d235b2068c0d1270625bc2c9892b0d661ad439087611996171cab883030aa535b638694bb05aa35b46c3c617235a06b40d992771ae306640a8448389063dd26b6c0d1270625bc359828f05161ad43158721108a065c9568d4d891e2c22634d1ad2276)))) (q (q (ReplayFast.packedGroup 6 0x335c11a8cbe8ebf025c38184f3026256fa279c4f30ebe3c8c5368c708ebf045c08e8c4c8a87046480044f399f629b460140c198e6030473942f99e42146479140c198e613ca011c097287219948de8023094609a47514023a87207a440880970cca008c95d91bd0e8a0be438785890a8608cc13b8379025203043608fc500be494a2a1d2c3287113ce5f88c3885f3025c38181310047025ca1c91bd1022008c17c96210e1e00fc33281e904021b1c36084f3095a150c924842289e712a439090f31f8a1d842718f6a85f300fc893862b0cca07a4381826d267258cc36090f30ec2435c27984a2804746f440892890e8a11dc3af8d7919d24a64011811518860a945b3402390221d148de9289012e50e43af8d792532205c387847712123a5c17c80c708aa008c2a14d7998e6446c7508e651ce60b84484481797ca0424484475fa37a20449448097287219940f487032c662d8c39092ed121211545f280f9202e1d7c30190ba902346f423b94391af203fc96291690e1e049c2c7858920f24b0c11991ab10223a5c19a8b670fa21e0c8208ea11dce3ef416d8816902339cc75c8f29189a3c9440894faa587025c8bcc6651d4545a66bc809728721994b3c826d1d4541065c794449d2f45a419987d10f064f9c15296349af346f4a1c8d792c4235e48de95bf200245e44489041022a3a5a6bcd43925864c5cadf8d79223731cc88d8c39022a39ca961c09728721c0cadf898116c72d8c6268cfb022e3c8a8dec097287219940f4896f0e8a4b5411992c3237a4aec976870f024e162496480c199d24a6406386c922d20a9434e80c0a5db08cc3a2866503d209b444992990d3a1b04063916919d20a94060ce651dce03046214ce99a62335c674968718054a6694c8e72a37b4b0c96a896f0e8a025ca1c93830dca46f438792ed0a8719940f486c70d8243cc7e287610a86435c2658592a5db025ca1c896f270619940f480c722d255c4a648ffaa37b08cc136870316c64a648de52d592de025ca1c866503d24e0c96492d4a5b718c457852d5a87249ec04b52c98d8228668798a190ec145a68b49041054a4b228d5ccfb2356335a8ddc11f18051d7e2a5875f099e46ea964ce6505ce3b9a962cbe506262242578caf10aae2c02961cbe5062655c27e2d0f31f894a6675c8f292d0e3132944c4530621241e4818771120d224e8798892a2f30c4422884a3077a47d284bc03d212d45a67398eb905e63ca235bcf230d6e3a6a5a1cb431ce64a64792482f870a127a0bec05702fa0ee40c293aa901745e47df47a1862a3a62102c7a127aa533c10247a1860245a217bc80b05ed096e4178f251e1e096c62642538f42382462682531e4920ce419844325114a7e13284a2a4f331346b38f212be63c92408cf2109ba3c9223ec47d10223132939c26109e200fc9e0525982121b9291ad57b095219e40f590d70e42512c17e933c94bb297431951cf8cfe54bc8e752258e22544c3844fef85ce3fbca20521784de128a8f6d57d093d224e9d887608213042444951aba0ae3fbc60194411a6140068f68c4c8183013c0604c6192de1ba4ab8481198c23c8a084c8110212359a33ac2fb2bc9123624691aa80ab015480044f389e6579c33a4be597ca485a8f6c11319f531ce9c68241047e31ca834c04f20d1470e0ff905b0c8e47b28b8c5f322e146662fa9198a37b335c61c81171d3546ae090956a9f53438c7d445758c3a15d28bcc6812ce20a528b4c67f22f208b400b908918b944a688290e29f534ebc62e4af595ea3ea27d6c6ed12dd3a5e6218e9718ed31be8948fad09be31ba489c0a5122544a626c84db18e50f1e0bf83c6a2070df423650a792d60ecc4cb5087845608a4322800d040141066988cd705e633a2805c2290456005c9a24fbf8ec2543ca8e4d9ba01654743b243499b361d9400f834895eb2bd43b78b1a9f4f50ec11886030d021d827bad19d07853dae2c9809900b2503a76ed32326413a5e1798c3885f33a5c17c8ea105de3b9a74bcedd1f4e0bcc74b4e99a24e18aca0087670b72505217cc2f905ea39926cdd1c52a7e1d926c4c2f32ae12c4eadf8b130ad22c8a6bfc1a70f2d35b6337868a9ac70144af24d479e1e127418595ef1ce531860868d66812f025c8d54bef99f6040e0818d669757005c007809a974b41e4894907694cb13745324b69851a455a5b1ca6d1b112d0e5a18235048239025a1cde5049a3a72564cee105b63a6a52ed089113926ce224889c920b0a7c14b47fda032571a393d1c3195d16be7d68d7f258e3a62213cd29020a35fa1cbcac913d90b968ab902081a31c541a1409781a2001404b82e5084e35b439383970db61ba430e849f08925ab21cbc5850b121ba42d78397018d1c9e0f4861d0e2214c433086030a121c9a2d7c1e90dce108c37086e90c5618742c288f303f259fc86b85992b9232ba1cbc6e5063a55c2172c09701a200141cb82e489070c74adf43979ada30441cb42e58c3a535c6b690870d620e5c3d486f31122299c2c489052b7e0b9408c8c9a872f45dc4b7409781a2001424186e9012e0e5c25193e91ada06b444e8c5d025200840bf920e872f025c06884830dd21ff400283971ada358c2d786610cce1c4494f85d1120a128c87a81ad155e05fc92c4905a206584c44e45af8dd21b9c21186db03d243cc9e38c5d001e) (ReplayFast.packedGroup 6 0x1d7c69448f38b5e4a8c01181eb012e1b1436084a3143225ba40bcf7f1a362e3c768475f9f622e3c76f4673806243da2d7c727012d0c1e82580228183412c6fa40bb84c604a2011c3070176008c37386e9018216bca1c935d012e008c2d79439060e02ec37c86e90d4a040c3398297246e1b92339c023012e1bd42d78b4328721be40818ac903da0c1c05d8d070d4a1b1487986e5287207b4683872104e61ba49e38c5d003e22f4a6245af860e02ec04b80230df2341c37386e903d21994390875f01f211542d786e511e633ec08d8f228b5f02ec0f4809700461be468386650e421d7c37483070dce03e40df86a51742025c01180bb0dce0c1c37481e90df2341c33287210ebe03041348a6d0d4a43cc07c84550ce61b1c4d98c6115f616bc2ad856716011d7e05d8023012e199437c80c1007e0c1c37481030ebe08041658be512111d7e04b80230df2040c05d8665018200fc18386e904d2128c40b907a8183025c01186f90dea13cc060875f04ea2b2618388ee8ebf025c01186f901760c1c3af84f3136707a437c8d070cca1c8437486e701f211543724907980e06b23afc0bb0046025c37c84f3060e1ba43af8817120e30e45f2481785962f94483475f8046025c0f480bb0d4a1be4683866521e60c1c37493c7102e0b2c9434307936602ec01186e70dd21d7c0298307159250e2183c9b3060e2c4e6ad8096860f02ec01186e70dd2025c37a875f060e09d4a1c807b15932274055889901f90c1e183809713660244042826927e6025c0118a6d01761b9c37c86c70596318457d92db0b5d26ce04b802310231be409843078176025c01186f9060d1d7e04b80230e4f1be409644f1820613c408445af95923c8a2b9c03f02610c1e1839439093e26cc096456f8c561d7439343ef83da13fc8a98b6908d90cae09d8340864b3ed463884dd1f5503ce62182ab185502ee195809712de008c37c80f301760c1e2518269026102ee04b802312de0c9419580bb0d8e1bd413a82d104e60c1c44e80ab06f2127c97e83ed07de4e2a17cccbf007634a2079c097004625bc19586f92b7e13ccb1080bb012e008c37c896f064a56fc279805305a20c1c44e80ab01e502ee1958233012e0c94363829f12de11dc01186f90dea040cadf856f02560244af082f9059609a45f288910ae60cd42d787d10f9a1f3c0d387950176360c6ae8d810cde136434640bb806a02ec28c8ee110723a6a2b9cd671e4a351c75c42f985f20cd42d787d120aa00ec6f28e41176e355a081c103162615ca079d61301e51ade01f88308657025c19286c500461bd498b8ea316850c9604b832b2c4a0c922b7ccfb19ae15bc6964325818e025c01186f91bea4b2c096896f0ebe025c01186f504e60de41de80c71bea4b2c19586f90d4a0c9430c86b715c20a6429684b506d11ade01180c7182237d2192c0c70d92198c19285d10d6d1d7e04b80230dea1d7a195c96f012e008c37a86a510221994364832b04ee0de4af4907a98e70a94695487f9dc60a94696432b812e008c35288110cca1b2437c86f516c60304a44832a9023008c04b86f504ea030498b4325968631cc95041a385423b7a081c1a31935008e01180970d56040c19293d51a620b2c3628d791022403c211963308a646fc38185b9168621fc9c396569af3025c01186ab02060c949ea8d310d8a07b42548a189a634f6c2298296864b008c04b83250596040c61cc675093b003ca8143258206008c04b8325015621b43628674864b0c9411980970046040c35581ed0952224c24e86c51431127624e80c6974347bc36448938cba224a192c097064a1b14081802310da12a40f686ab143121b69c188118d5607b487992752a1e5082192c0970046040c33a80ab064a2fb45a18703025919d686291c528190c96063809717da1b945a1832510221c0c2b9cd67020e3c8a24ed2a118e612747398f291ace014433a449d856e2e820d1ccfb022234aa081c0970046127408181a30e1e16248cb41a3893a1c3c011809702060b2c33286ab0d9215cc29382cb0cca540c644800d001e4314a06886d01ea068c0da486d862e0fb40da4543a002150c8dd4103893a025c01186ab02061b1c38785890b0630e413a827312de0ef48f68369802e4752081c49d004607b461c827504e6040c95d807b10da25ba081c369053e127461c810304e92d9e0088340820756fc4b78023012e127c5b3810301560c0c80784472861040e08c810296cf25bc23b8b6719f6415c181889086d30da461c4ce99fda4412639ccfb19ae4b9464d4369893a008c04b86ab0d921924139896f077a0edc24f957d001e007c0578345180e0da261cc49d0ebf2d0c98b456f976e326a2a0c5410a211276011856f0ebe025c6de82cb0d561c0c279896f2b7e475c055957d093a09ac952475f812e008c2b786ab0cba417a2b7c96f0ebe485c2b742f99c120be46b38f21006600ec1fb80ba8d6f56fc35b8b13823a04146c046b785f22c4c791456f812e1c0c3af856f0d8e4a9c98b88110d6e55a428c863116452d9e67d8d3119ae2044abf8c9a8adf25bc3af9217012e1c0c4b780230ade29cc5b34bf18886112c14b4b678d5647b22b7c09716ce25bc3af80230c3a43242b781ad02fe128a2b7c6ab2ada0274abe90c50ade4b8c18b4b67812e1974829802294db123c8e5481199f6)) (q (ReplayFast.packedGroup 6 0x104c567960f156a253cac48a9d08321b4223eca632ca21aec5fc8c5488b31de40b2845888bb161422cd0431611109e0b28779084e56cc4cb442782ca1de458490430b221452133c439122d05963b9816504ce56442c8894b03a6284c0cb92ab1665099e3b9816504ce0c244a541658ed61cac89c81652b2216142c8857b08460c940cb914123062aa495584190292050c4568b21162e2cac8c986d115410c6e8a0841907fe105c22e958b063612443f690c307ae2afa192d397138642920b2c30902c906564ce89a312fe1b444d04165864a44e43bc876b032a109c2c2857b0e0a0764211872b127624d44a0894502ca104c48f84212c1e1b4448a894f121105962ca88630c2e189c47f9651082e0594156442783b2025a0cad1390e560ffc43a8871119a267421385550b0a15ec4d089a30a3e131c28189710826262c21086d112fe253c4c3920b07ae0ce403b874910a6065436786cd0fca212440f83d515b61f2c9974427a0862692192c30901e50c36625811319f10596a8883df02c90c262c88130860f044408e8bf485f3045c64a42f78c7217247eb426783b226aa12dc4592a3d081630b8ff70b7618e20dfc1cd132d05ae30b91510c7103ce07981d903a6258a079c8cd039e237a060c5510a9e16dc037c5f10c7101a6037806900da2672037c93500de233205dc96d1489025e8218944800b0014011c0230176025c060816b01e6356c0df416b804602ec0608c5300ba081498c932502d6099c74c838504b62fb2133c16b12dd081601180bb0182025c17f875e82d7008c05d80c101e7128c5b5849e8183008c05d80970182097c13184a3037d030601180bb012e03cc0df816b01e6030401180bb012e50e480791e9095d05ae07980c10176008c04b816b037f50e436c86c512de2974436416ba872017436c900f0156488407e857f02d609941db86330e1d05ae8e88c2c81e703cc18385430dc903ce0118261012e199406080bb00ba0c1c4b7938301e61c3c2c4816b0d921934353944b046105ae0f586650e421b0425590f3037e4de4a13410398de0c92079c811012d030605d802305fe040c01180bb06120c3417f81eb012e03040b5826504ba25bc9c187670dda16e42e386630d8a13ec06380f324ba2bca0b5c0bb00460c3418480c103d6025c0b582790cba1c0cb198fac82d7008c0f580970cca25bc9c187208183008c06080ba8207097ca1c40c18612127a05dc0c109e202ec0118103263a4c6c33f868302d655c44b782f7224e5464ab684252add05ae01180c109e2040c98e867f263602eca678891262e56fc1908bee8207030427880bb0046025c133810309521c3c0b586e52ae225bc17b8205208a3aec2554205812e099c387826304be08cc02b95531f4e19ac3408fbf053e1b1c2c984d709d22fbc41284270d1a208c3d882f9007620ba081c0bb012e1be40b581030dc905ae06085390045030608480bb09e205ac3d080c100461b94484820505ed094e322887e82d7030427880bb004607ac04b867f265608b400e86f502d61be423e88ef0dca094c332960282d756fc37c847c818313c405d802303d6025c08480c109521b94adf8909299e4f5431582f70ff6504c355880b053a1c3c36286c70596005c00f872121e609e4a1d823108aa0ef41bc85930d0605ac84740c1821202ec372810909e202ec01180972b7e23cc0638901018123ce373842303d61b14390960308924c0ca6247fb8cf209841189439002e50a233acff706a513c601181eb017613c4372867505b2042402b938312de31843159453224e08bc32286810e421d8417e86030c0e50e405991df007e00a49e081590bc24eaa278c02309e219d43fd482f820a355a412cd2d020a360a278c67509e202ec01181eb012e0424adf88ef0dd2114c12984a90cca1c823fdcb130ff512ae36286c1095519d601184f1042e19d416c8c6112de2094131825f0e1e4e0c05d81eb012e50e435582fd24a245ec36286c30b26031c0498ff52d21209605d9258895707ac1d684aa8ceb008c29c8023017607ac33a87a1821256fa33ac6e923b6114c254876724ea17ccb2b82a98b7252720d1c03d035903ce07982a909ba068a278c0bb0046025c37a870309e21b9423e9333207e25ba278c0970dea19d432e80230cf202ec34d87a109e256fa3d0d23508a61e8233ac0bb0046025c13386750e0611f43724817926a49c449d4675a53e008a1a4c1dd146502ee1a480bb0046025c33a88250e1e162440b882f11e650e4822900a91e7199484386c90d4e512a33ac349095202ec01181eb012e205ca29882f0cea1c8417e94390402003401f822f23ae21fe32686c88ceb1914332822f2872005c33a482f8692008c04b86c5095207ac964881792de008c05d8817094620bcb1f48258cf21c0cb454817902e02ec011809724f61fea40bc0bb0046025c40b87fb8ff650e240bc2cb287258a4aa8475fa2f250e21a4c0bb0046025c33f86f902564c741808d5b287103ce0798c0281770d2405d80228b5f2bc42b1855915d9068e71e81a31e410d2647980c70b5e008c04b84a30ebe097c1338df50e1e1aac2c486c912de0d248228a228693085c17e8349150d1d7e04b85af11e6031c11980ff0256475c381858f04f241e4332905324f20bdc43f875f102e122c412868f0d1613743368c768ebf) (q (ReplayFast.packedGroup 6 0xce420289ad092e48147ab887b085e492ca6689cc96cf247c0e689e4968730ec9048340965b4a0448f4b2383a2262a589cb67248926b64698f611876374a1e8cf6507a23bb2328c1db13150d9638d835e86770114257416d867605b41b2969c802b501400a433b82da30cc11a8c3e82db315c1b28e1681af5964a77401586762c4c2078b69033a103c0b693d12622005422183b9220a127c09c8b9d180d0056589801502da103c0ce91ef27d24c442f693d121320f14a9d9239028605ec0bf81830252194406b8aa3166a1cac5608b231632456c596416d82da125c2218449002a2c4c2078b9e86f70dec59a416d935a0ee400a816d134d26b6589853d002a500c2079105066e26b424f861b074a1dac5d089cb168628425d0cb3502ae2b024d6cb130eea26b41e24b9f8a7a283c59a83a5000a2a8c39f837b86f62b020b6c16d23e92e3611582290c9e426a5a1cb4313a900562078b13002a2da6143844524c651aca77804305a1005600a833ba1ce437c5c64015881e2da422194af077200541dc91f4802b4f44988849f2b8a186c882828d002a44ac19d8029173b00f402190d0971b2c4c1e24b6b83a255624d6c40f26da26b40a181ac96d34c4430d8b13074a4fa455f853d166628343b6837b15412d660ea88ee96870e941bd8a0c887f0754506415782ae10fc8f390bc86f7055c1bd90bc96774c6c59d4b3d8c36182a589d3bf06f12bb6ae88c4c95d30afc7914adf80325142556c25117d9142e485850b15d91bbe2b192b2833f067c377453b955a14ec5494ad58eda2ba2562c76d158912ae22884aa8a772b54574853b15bd28b601f864a833f056c316819f2232070c1a180e10c9e1c4c5164af1aa8a04a24d9d4130c1120be22692410772570c0ad8e93105e26cc3788187008609e489184a095db07e432d4ac9a13e12d49a144afa0f25a0a22cc46110ce12bcae0426788b2099a0bec3bd02f915be182856e920308cc853464185421902259c2a509651ce618089008a430964290450b8e72142a55bc5e1294928660358a1895530afc5c64a9da07e5462536c301239d297612f91de948b17148774a3d80d606b208bc117267d28b62cd91a89447091c9164a19a90e593a4eccbfb1dc9270e1198d64936711346e340dd848e03724bdc2e1167925b612092e48f8708e43e14207840e30a2491c0f10846464a479cdf5281a4aa2011c0231e55234e3b580229117158c491487f8d8e5262054c15b015121d62c7884b291521c60e789fe90070afc401486d853e20149fa88639456396cb478d08900b201467195cc8d9f10843674857856e32a2425c58f12f520be863968921f520960f691d3109510d60c984348f47119c8a0417782ee1e8c30f45698ad2159c57545ad80d60d4a04fc46922e6027a11bc27d06324a0c75b82371cbd10d621a85ac85531ba422994b30eea1ba48ed845323ba1bb42f982a8903f0a9477e480b9a4e3c7415f8fa08fff20ec04547fb87863fd488f430d9a120c347a247a5a50e366a3afc6f9250e0ab218ecc1518190c3628e8f3282d749dc3ff406b80d644f403595ff00d649dc03591ad0ebe05ac20a8b2114ea02d44d291f300d6469c2dd913b0c2e03fc873801b1fee2abc0aa831d061a05d45ff47a18af657f23afc06b235a01ac93b8b0903b201acb53447d93b211f22becd371f9e0474797416ba2ee01ae03593970af901ae035816b0ef2265a035c06b0b22410c2bec16b0ef22c22035c16d02d61de4035857d0ebe24aa2c6c1971016408218dc64d2421065689781950c0a003491d416b8ee605ac18d939716650c6e3b9816b06361fea2bec6170f410c6e2c89043166505ae18d816b040b1644ac89043040a283212dc057013508160e789a4832b44bc3029137002648ea0b5c31b00d605acac88127230505ae3a2806b0636081420c857d204e065c2c686170ef2019c3b583ff04b6104c0d785912886050401e91fb02a24a6c8a6816b1ec605842dc85cf01be2a2c571872f032a40b43d28d6b0d72207c1698511102615aa40fc2691bae0e7a3d2c847109a430c3d291550b620ec40bb425b863601ac10281970c2e1de420b94432166096c1ef83c3035e00f400e8a7487b71cbc1ed481185124e8a401c2c51c150c965ac82ab16f50c6e18d83250ff50c6e3fd9183018656443b591390b0a15ec9cb831b15c620444a78abf07ae215c58b8b2b10062c82408caa1162e2cac3a48b2086371fec9cb87790ed6104c859831b074e2afa3fdc7fb01e5202e0d7816111151fee30b806b0f4344e400d401dab4621ba00dc19700360074aeb401b832e575c1b4800d0036014c1724205a832049c1024767807a47ea3afc1cd13e51d2639796948db3455c7fb46d18da256a4acf46d1823e043c08c8bf48d9f10e421b89c68d9b2efc59f811716b11a9e05582ff17b514e629c8119023e30122a1c9b1147a28b229cccfd0226313a28fc30d0232047c60045158e5e5302278d6a913d511f623e8b9f156d131e496826784ce235223ecb9d08f9117622e8962895f4b2c4aa44aba4824d9223ed30b13a511764d584391315116621688d2884f059c9cf80ed03850596429884915b501ae0b28779084e27cc0cb806b132e4aac584406b82ca1de43b58773084e27cc22e8afb22722bcc587872b08b216442bd870512562c0c0358b0908fa) (ReplayFast.packedGroup 6 0x4f4484c84a30eea1dac06b80670c1e05dc022924326fe439c43e90270846494c8c38065134a230429d4065802a058c02284152132490c211902724a6128c3ba8b32808b05dc20a8163002a126c20c909909461dd43b593d101ae019c1bd804517820424395833b139a21ec50681b70042051c5648065140216a4503433b82121cac00a841502c60dec03380d727a2126c251876b0eea05dc0228bc1083242640e889a5036e00840a38ac910ee25fc4d080650b52268a084c415002a035c2518775021207445094109882a005425187751355011620c95a7213211d498693e10846494c9038045021105de20a8163002a126c20c93d109461dd43b580d700ce0deca4d93b72622103c30d92070213461c5998a0d0e56183c0e8920b1642213c2b1899881af019c0b180152c8a0234aab841509464dc4a4f95330e0e1c1413b937d00ba02ac85c406786f6058c00a80d700ce10549e8863f26fe2f0424d86512a8a2bc401e8ae5086e283c0c9810880cf0dec06b8163002a105425193d10c7e4dfc5cf8bc1093619443b5954502822bc401e8419025a019c2aa858f067610dc04d912b24ce173cb4b92030c1e213c2d8920b0e360d940bb4437a7a210540a184368c97057c6ff839886f70054a0440d782c60054325841527a22e7c24d837b29425514578812d007a163c25780d726d62cc21bdc015082a194441e84a30ed60dea207c40f130d192e0b180150e32192c20a93d1093620f43a894a12a8a2634408483d82c6105484c801509364f4422387e7ad1220f23a8c015082a126c23a93110c361f645064719882a058c00a865109361c649e89371029642648c6898908e91c660b180150936128c3b586512ca648e4221815f27a24dc40a590992a8a2bc409690e5030215fc38285ed0bde0e543f38a1b073e1c645998ae315422cac4c287509313058c00a84a327a254ec9b88143213258fca77828d21f604c43838c2f14a1261e00a96988c33186494245d38ba64ac241ed18d204e494c9078af12536551404382e49023035c57844b796760942013c011004e04e4774443782c6005424d9533086e04a2254c0e32ced035e5d580d7053a1aac32386b705ad10de84c94ef05120c0c18284a921f50d961d98a28863b27344f284371425058e00a940906ca0c7487391f521ce54dc50640e9a7be058c25b883d01d2204241ec4b72d190d9641e81cd06ca0c744d39537166120f64a3836583a2075418e88cd2a6e251218ec01528120d92085cd6f063a042c08a8ca486cb10541b2861b219220f2328c01527e10d963258365082a005424d84a30ed620f422396b1128a2ccc32889a51183583c55f483d86ca47d2022d1ef0d8e36ec0d690992b8e44ac022901486cb0d9441e864b1662005420a955d107a2304251876b0936106421f815b2b7a2ccc4c29189157d261642c881516421bbc58b48c1a3de1b1c6dd9099202a571c16b807f20ed20f620a93bc8c97005420a93f086cb20f420a8015093623042298451130a14f45728b350c96283c1b28ac0930b128c3b58ba11659230620a8015093620f4aae93f108ea460caad842f1062191c14e9550907b499486f87bd966210fe21f894486f714f43258a0f06f62a8a325c3a91581175603584a28a03407414e442f950e30ec1ae42238b0659f20c6c501086610dc54241578b6e17240c640698c1a2c8200ac41500d2005492a8378802b105403490e7002a0f14a1a91412446125c3258ae280d3055c11193d1082a426400a883d00d20de430d81b303220edc61d8147004206dc0a085d50f7a042421789d68213101446988c102125abc59a48c1880a07444d58077130d1ef63de89e480d301a429e4223882a42649e88015077a54ec0a1817f044653bc0948131093e2274aad8705257656bc14e89510fcd20f60ab84150baa00543ba883d077a001420289e5080a1ef241ec4150eea127c87a83c504474f4420a801502fe2bc20abc06902ae0edc29e415782ae0de41de822317b6501c50742238446055c1bc83bd082a00545ed9407021207344a3422382ae0de4a9c87750c360ef420a80151686088c4a381cd134d088e460840511a62e749e4415780d20f14a1a89bb16b2294a034c0690466055c1dc8223141a175459887d983a22692111c41526be42649e880150c3606dc0108147036653bc2fd86050c0e088c3f38c8b08964f8424f84230e0a522a3decb2315c9055e0348233078a105484c93d104660054a9d814302fe53bc094813115e2556cadc889d093e4aec38395af1052254414e4109931226a44c293fb11a61ef2034cb670466105400a80690ed6127c0ab83c521ea112c11987ab080a1dac4698617107a31a407c81088f571dac1afd5ff2b7d055ea1a89ac80d3055c1dc8405046647d43d5877918d201a463c4157977e1cb411983a5078a50d45608a0f1e06064c0ab840506be1f6459a871915461dd4a174bbf8c5e26b45df83b917b718bc8fa4bbf84660f145d0cba1177e07544eb8a13080a01dc0c890bf14192efe31787750c952e869de894496cf2e8400a8b66974300545d0943513152ede39f88d2974300545968ae4973f1b1ca5b95c682ef183c2e98176973b0ce42028f608c9710140024223828e0edc50f94230c96286c933864702d216e414e844b04452da6b268828935b1014469442f878a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cf40068017003256ba4d1c4a7002a08ccb4d8251134617849d285db0e3600844d582ad0cba065436449ab84665a6c12885e1274a55d414d80ab025226960c08a8c93470054119969b04a22dd438d80212472268c4d28703055a55d443b49a5894e4e9400a8021025a04c406a80832b5e0a6c2cd8159055a1974b0649a3802a08ccb4d871b274a0a5c227865d0d364e5c31f444f802a0ab401042379342179c00a80210886112ca9b886d0896113c22180150042224418c9527228a0e3411b8ae29343125400a80211bea4aa4355870514e655f24ccc829148a314c4c6c2530e110ea61d48ab48b8b194c32480150d91170625385c50b82016c0d2902f005126263678a9f13e9261e9a689b0896f08cc25b496b92d628ea4b8c97117c1261608e8b8e92ff25cc5c18359178d25ce1b08b7e92e30d845cc495986c2395247ace1706c23c7242bc8571b51218647a8b5290ab36ac4308854916701ac598471d90de217c1b183611fda1c744598d9491ff23dc65d834f197923de1b083591a151b6625386d891eb0a945be486186c60d6c4304855ac3a324a3d6d2f72d551c767f683451b5a00441b093f31b2510d61b083591d8d05be21184171be9032e00a8021092a2014249886f055a234406584a70926005401082ad092a1c6c227844902de4ec437a87610e3a0d0c42f416faaa647f412985890e1d032e0358419002a008444888f5134e0eac0b78ac1088611345078ae5032610d43f487ad037a030c0658855025923d691f83ab03a22b14226955891a30234a4f870304f123065ab8b79056e2e9a45acd9311670a9465348b1995a267a456d2df05de0a9c159952a85df586c67240dd9d7a0a947968e7918aa3cf4177811301b9227e7618eef1dd639ac6238ef7113e33ca06ec4dd01b9229645292de9137226c456835b1ea522b61b1889a914b0d3c451cf091a2a0a9476645bf8b7e2a0240fc015004205c440f489f8232137417180dc903f207c6a4489b9b860d3c6e647ff9c9228c415b8f2c838b104400a81972832439c1ab81c503561ffa447d22f274122165de8b60910717b42fd81ae91032a045c98b5290fb2e245c5860890f7368415f93a090f32dec5c88b50858b21e415b82c506b23c2243cccc906b20ae467b4877aa4e592cb1195b506b232f2439ce21069e38c2435cd0f1a3a0d346604869a9d2574c9f94861a5163bfa42fd64324f9213e72f82bf199d20f675e8cec90233b6c7d082b31a4d071652c90ad2a7e07123a8c4a7204e431c9d9473b85a6108a38dc01311461d4438d873b03ba21ca3a8c71b03ba22b49eb88728e77052c456471b8e3622ca394c35b06b2368a38dc06b03df07b40f490991bea108a009c01303d21c6c00a802103da07bc208927d0672227a009c71b0e52124c00a802103da07a400981ef24fa0d3c00e472991361c6c03595c30772439c459887303a221e238dc1ed03d21c6600a8df50041022e2538231002e01741724061802a0a5c045954d0c9a018411841e394b254740f182948cb3129c0f691d28cab02ac4374651a4f60ac2209c413084518fe2538015032a094a219c27729d609c213ec4a72c8a02340a181492999064688888530fca10cc00a802108060ce431f83d5032209f453e463f880601da253c8b126c222d4253936b10ee18fc452886111624e1c2dd861b0caa196459e90d90e76472231fc8b1094e4d8445a936b10bd182e7628f4705ea3cba16ac2d52cd116c620c90dd083516a61868b20890b121424384891ef9121679384851e3111d626c8c7e85ab46bca6f8d0885630ac416a8422885738141ad8d94885310a44e28a95085a2a22214c42b08524ca2215c9e70856276a211c4750846008453181df11fd00860108a790b5211d47e885b103b625c22d8c8ff084729d49cb85b114ea186c01091150c7e298c3058a790846439c0cb92bd08aa49bc8fb8e811101108e0cb802108464f0c447463f94ea008423a847703ba49544b9886b10d2105c23091208b6347fc23a4587895204a20f1d2ad241d06c60f181e706e9031e0cb858708461ca2010c1b10b6218fc53180c70b52065c8668021082219422d4c4752bf616c20d8c4750b62076c0e8863f14c629d430d80c711a2065c866860b0b5223d2010ca750c7e298c01085b10c36031c0cb90cd204e06c4b4493b30c162214b0788828c7f11d40ee85b1a51e25c20cac61d0b1252248ca80792172065223aca7514ee16c4531847514f2031c20a89710c7e27040cb90cd2a6a194652f960f14c118fe31f8a77082a548a31fca770b62298c30b90ff11fd16c653b85b10c7e23fc2c895912bed18fe0e985b19382103c53b45a9ac1e23da29dc61700d6438a23aca770ee611d2275c06b22e911d6b048a76886f409c929441580d64ef2207c61700d643221bdc61700d628ba1b2c4e109d61732122c2451ad90cee0a5923282ef42cc1a341638e4a193c1d0839f07ba506a084c15f2046192a06bc2c71e89019e80c947e80cb0acc7624045a032167a00ac37b02c60054022841509464f443b587752132019492190e7081e108c8c696b080cb10540b180152132128c9e8804500ce0dec0328b310042051c45a9253249608749ba4065882a058c00a849b2132128c3ba804500ce0dec03288b508ea4c349298b3080cb01141bd89592621011620a8163002a) (ReplayFast.packedGroup 6 0x10ea5c8c29f2b6d2e2e14f90ac97130a7c6f348b7853e22da5c1c29f2819242e485842296ff0a7ca5a4b79853e41ca5bad09f08452d9e14f95dc96c30a7c8224b59853e55f25abc29f2b012d4e14f953e96870a7ca8e4b3daa92108a59dc29f27b52cceaa2842295c30a7c5704b2da95a108a593d46b08452c8ea2e842295e34dbc2114ad5853e40ca564c29f283d2b1614f93f495834c442114ab7853e4eb2555c29f26712a8e14f92ca953f0a7c93d4a95853e495a544c29f228920ee14f883a94fb0a7c6444a79853e416240dc81b0845296614f8a5894ef0a7c8244781853e1e0253ac29f1fe10b3e167842283ef07dc2114a73853e41ea166c2cd08450b2e165842285930b24211428b8516108a147c28f08450a26144842283ff0a7c0ff4201853e080214ac29f05291b0636084228d8f1b1c21146c9853e1b2214dc29f05350a6614f829885af0b5c21141f983f2108a362c6c508450b461688422831f0a7c0c74417853e105a143c28708450a3614684229463234c7c046ed88a61bb213ec01504f90b4e1df812904d20b4a401c46521b91ffe51888030ffd1726135826904ba0a7c1de8379076e40643c085c9092e1034539861b21920a7cb288f0314ea480491e4a7586722c8c91e4a739e023d5c7ac8c591cfe3d74536c67305c659843fa45c9853e5944002c40d0009171e2db85c90b8e564a21ac4351be20d3c6f94a63802a51d4228966a949b41345264907803e241a450c8d31f8519468e1865080430054010888f114122a638d88a8894f129c89040e9894e03a221bc4a7086d142e253850a94c3129c9f140e7894e039a255c4a70955067e253819e90eb129c43a4825894e2092054c4a701510aa625382a8884f129c2134893894e224a52fc4a71f890fbe25383ee875b129c1d64a57894e4092108c4a704210b9625382e494a7129c8b24a51894e5322517c4a72b5d284e2538e6281db129c0764a07894e5312500c4a72b091c8625387208ddb129c376427f894e09fa485c4a7121504be253812e93eb129c92549e7894e580a4f2c4a72b9d275e2539566939b129cae549c5894e455a4e0c4a72b7526b625394b09357129c84849a3894e444a4d0c4a729b5263625394e09153129c808452b894e14aa448c4a729a121b6253924c90a7129c89b482f894e504240fc4a727ed1ff62538aaa8fd3129c89f47e5894e4ec23d2c4a727651c9e2538c1a834b129c0d2471d894e494a38cc4a7222d13fe25384fe8cb7129c8c6464b894e46c231fc4a721f5187e25390b888af129c22b45e7894e43ca2d5c4a721ad10ce253903887b7129c80a4319894e406a18bc4a70cb500a62538028852f06b4a0f87fc84fb1034010406987b60ef40344195802a1c74010406980d206542d5406984fa01e42d58069002a04a402e84330a7909f6034801504fa21a4468853c84fb129c2d5871b2172052418c8015004209f414b953301560ab418b8c88852f16ac0a18319002a0084a5a82ad052e194c1a3887684fb1c6c034827d0a7916aeb2283db80d214f218cc411035a10440cad53b0936128c00a89a127e63fc4b4d82b1032a54ca18bc4a70c921914046918f0286506c18b8c2123424f74a0e9533056206ac8184317894e463c0a1808d002a10cca9994cd245108de00a8a56832b02acabe41719e7a3c941638d02827f0bf41164069894e005409f83b904665a6c11b90eb00420c5c25081710e0a0ab413d85550ed60ffca9b944d0e360654610882f141a22cc0348ae31666064c397843907b61fa43f2881510a616ac30f4171827e0ee411980152d3608dc875864b2a6e30844178021025a32d44bb8a0d15c610e4599413f86320054010813f02e237d2224cac5158110c612995148807094424c870e827f0c6409f8233002a10443284319846600540b883192a76416a18cc171062e04fc2f3801500420c6424f8d972d3d0c661198015092e1114224900b002a00849548c09218a2244055831903e604b437c88a8862f08cc00a969b134505c6208813f8e36179c1198015004218fc2018493093245040b887192aea1d7c218886d094e126400a8493046600843d2816d02fe01e40419015027e218c32c8727062d1e9617f8a6d29061e9433c898c8f4b4cc4094475f894e1c843d286450c8e1ba49ed829b002e08ba218c9b103e610c4560963106723872218d559158a0ce42188e1c8e3305c431f8403092600548a0871b0bce008438c89770ebe26c4b18881f2ab11d7e253801500420ab424c849304661c84322865d0cc64dac45986310ebe1ba4a55475f84660054010963f105230f40bf875f23c61d9244fc9b12c4e224240fc43115891c660b8863f0806126400a8805004105c631f8403092600548a084990466008480c905b02e249ec0ff9073162652d4b15957726d60034a3f86452c5a4674aec822f269e276416c87190b520afc40f47199d7a32c444f88b30a3a2c9a201c233002a100c0b886508807179c00a80210e32127c4d6840308a626aa201c8d3080626c656a8ae4935b005460480208e33005401092a9002a1c1438c8a73281926ae4d593f51be926ae00a92a90041268e25189a1093518fe4d182332c7e1c6c31f8187025205240a184a88c7f08cc00a89a3182626ac55b969b0e36008499893970c9e18fc1a188769357129c119871b266a)) (q (ReplayFast.packedGroup 6 0x6f40a98b0115ba2cbc30893ff0ede124621090b114a906f62aa806b07fe26647448b2515b22be4404872b084224e43a6857d10b6563c23187f12cbe460c5f5811d0921054e03586e908261b2c2aa80150ab6140c4f185af159a24a45688611101227c40c98b0d025a030c29f81bd02a648e44ca453f8c4214fa4f1c4130d7219ec508872b13c528460358a11101225224f1c67b00d60ffc3b78adb108e430c3a684190842247490f89e2940b01ac4dc867b147127560358b28936701ac502867b1601266603589ff0cf62be246ec06b11ba19ec494443f887e22ca4a9c3e3172504866138e1f1c42388c09090e8915336441ad8de09147528c57c484b93aa07744a9481186b23b3a3cec06b1fe51d4610b83128d5f1c6c2cd85fd0c0202cc30f8a2d15191ab61c283128d4b42a433186c88cf7075c328806b1ff1194603596b6828b0514014458d9bda0d647434573a4fa0d6c1ac8d948a671c6c16693d9121514468d985328a1f16340944507a72e10fa276d397141905963b681652221129e2308757136510f6a058c9f02023402201d4cb0a650f8675a88a3056633da06cc58901b204b2070c6610e15036630e80e101b2287c5ba40d981c2036400883e10b1229e429743e18cca080436340d981c2034c06c858903d200a40238b75153e14ba070c4030b120384385826d291103862c4840300ce038453386e1002a28643bd40e18806162403381f701c21c444c0948881c307a42c483e101be038437980d3138a1d6c7fb43e181a6036435786ad07c1100e36385890ae631421f7c77b12de0b521f0c62d244e07a401480470a590b4e26e8a2283f734641ad8cb283c736e41ad8f0c832b01ac7fa896f1021018606380cb032e490c316801500d2104495e90e700c206ac0f181fb05a60f8415681950e06197409886c9007a53c485441958822065c95e90e72486032c034862d002a01840f180c703f60b4c1f09027055a094c11883ef09621c3c2c7819506f2124c94d8ff7038e25dc4cc843c832b00540ca82ac87df005415684990e021c14139840287c3005438d8ac900862ef49e2871885a70b4c1568a7517c629f2169c253205507ee0348aaf2bf1018692180cb032e4af400a81af03f6094c03086f70d4a486437940618196005420890e7032e4af403082d32232409c38d81af05e200a442580c703f65194129823107c2012404285ef00d60fbc20181270e0a4084a0c9075100a16ec24984b7262d100e00a870f080612543ba964887df032c00a841121ce065c95e806105a64464813871b035e0bc4014884b018e07eca32825304620f8402480852a290f8600a8a9f007e0de4098870304ed07ee00a841121ce065c95e806101960b4c88c90270e3606bc17881fb00510bc6069963683f7005420890e7032e4af403082ad007e0bc40fd90270c8a08c43308069018e2abc1b2cc2f0a790bc600a841121ce065c95e806101960ab416980c703fe0de442a42d38f020d0c25882ac818f1c6c25381972556186c0659027248618b40dc81af0ea21e942dd85cb02ce070427682d3255a0f841788365018e105a178c71b094e186c0cb81af0ea2070481387a50372490c0659115255616ec2e5816709da0b4c059862d255a163c00a828907de0b3409487570eba4a6c3f2870885a7163c38d87a50142186c07f86030a22143c2838651002a04a494d82330cf60b4c39d92d104da375c7fa82f117b61e7475b8cf91e3207f4789479d865e1f343e7879d0f2a22a25edcd771af632640fe8d60915303340008051214633523fdc76b12de4854ab8467b8466005403586f90e0a509c236831304c63fd44b78fa31db64b3c78e4651808a108c15645078c3610442098423008a1fea276c71b094e186c0cb81af0ea207040964423a9521b221b2d2ad01660f845a140cb832e409c38d862d0b12187489780cb11521e94069850901664ab41f494768197065c897871b139a1624921862d241e520c09880df007a1c640a889c50b36032c297919f09da141c38587110eb61bcc322867b06ca130a065c197225e1c6c4e68589026200f438c91fb2906037c907806b0d8e31445f786510196105cb328a9512de108a54ac06b0ef5227e6fd8cc5054a383a328c6c7032e44bc2c48131007a1c6c4e6920f2906037c5f787190ca2125420b90b3077e3fd400e4651832e44bc38d89cd0b1204c4363948301be483c03584230ca2105c44c896e8ca31c6c0cb912f0b1204c401e86c718a22734907948301be2fbc4e2806b21b2104444f853c884716245ed8a95100a2b2403342d385a6108a14fc29f0ca1305614f92ea93330a7c4cc475f853e1d7a22cc29f08b1078e14f81e289630a7c2584297853e0a5a0b7c29f02dd10c614f843090d30a7c43440e981d2108a3f3c7e7084523ce14f88f2982759bc2114067853e019a022c29f00893046a7b8422980b486c211450b8a16108a00ac015084512be257842284a70a7c129487f90fe108a00ec29f00392fc614f8bf090670a7c41943ef87de108a39cc29f0e71084614f821097f30a7cb2845a18b42108a5fac29f190d286650c842297df0a7c8624be5acba108a5f0c29f2aed2f6eb2a8422978f0a7c9894bc1853e4d9a5dfc29f2b0d2ef614f94ea974f0a7cb0b4ba1853e41fa5cfc29f29792e7614f957897270a7caba443b853e) (ReplayFast.packedGroup 6 0x10963568314869b0d3402482cf0e3610940a581430292138c0bf9526884b104c0b287050df21b143608049059a1c6c0358015084a4c1c2a88353024e0c541898751075a11ba2a8c03d21824a6a212c165009201ac00a842506a50e56035896f0aa10d3600a82cf059a012436086c502ca104c1a6871b072a052c0a1814909c7161c21f43958e3601ac1a9812901aa036c1ca44258e3601ac2c781292a42035430f83958f4a15821a6c1a90e0a1c0c37c871b260e0d342be84250b1e15fc093929b256e0c5418986af0302187c05985f7072a4eaa212c57d007a1c14381806b012a4c7c0bc818109c649fc4bf8bed12de10941bb82512bbe08ba2bec03d0f1205fc860434d80d60d340bf82630626049c1a9434d84661c6c13991b9075a11f42378a5b10d604645c78ed31bee0d3476443ad8bce0eb43b0456782322e3a112c7010dea1c6c0358225112625ba112c06b17d90596167808702ca01ac00a877b00d625bc3124165859e021c36082d9059a1c6c00a87450dd2435448585670afa18440b28233187a08941e04611998a37ec7078e511ca602944bd41658c1a17ac0b2460d86b234422f5c03302320cbc3e890551fd515f6a93843510e623dc2be80a500660464828832e8afb09241268f948acf1ba438d806b0e02224c33c862528a60f04b028bec8ac315844f7895f03ba159a2b4c9b70cf628da2b3c06b14151586035867b13260744583455f940a26dc33d934c8ab71c8c1d14557882615421ebc72907ae38a22a8c47d08de39342a7c3591ec914fe1b5835b1c39118e6df83591b390226726836b1ba9012602482cf0e3601ac00a86c501121c0c3828a510826253c1a08c3b065649049968a8b236a03c42c983d900d614fc1df84628a7f0f0c13940898d8a0124043871b002a02245288413032e253c4048c3b229201ac4b78d411e76062608c89448113012403580150dee1dec23495d510ce316a024c087059e0054044804882a7054c710835b1b3d0226035877b0dd2575438295ad07863fd47a783591c61012629f82cf002a153c0248089129e0f0c93f408981ca03ac38d815b129e187c88c818b03120224491404981ca03ac38d894f24fe0f0c0c2861f0bb6178488c94650092248a2a7c71b00d600543628a5112dd14fe00a913523060f0c00a941908d201ac3bd8015283211a4167806b092325bc93f446392de565a1ebc36b1b8906f670783611e29022604483c082cb0d64782415386b20dac6e040e98c1221f41ac8bcc810f0b3403580150aaa054c04380e902ca06f41eb86c71332104c56c8491163a157c3608b110842118c07580e516421c6c4d6446380d60c54b33918308c62c944cf960f157512464cc806b0aaa4034078918303b222c21ebc165037a021c03586c7127106f60b280e90cf6021c0ef81bd0d8e23620dec1bd02ca03a404381530aaa1ae41ff8015083e1b1c36084210826246439694dd108e430c0ee88c72b5a253c49e83d7121d107e36389370aba24ba0dec1530aaa06f4078854f2a2e15420dec16501d219ec04386c703be23620b2c0e90cf6021c0a985550e36107c248856702ca407c8d1900d01de17c430281dd117250dc0d74165892215642b380e90cf6021c2aa86b907fe236c209853f03ba2324ad6894f037a05944884491892201ac0438946892300540a9806b083e156c074867b059a155c248871b1366599c07580e5135a27522abc01500d6156c07486b907fe155c4d98b2f0c22065c52a884721860f5cac18abc8aaf107c074867b00d6124684a8a0e883f03a433d808702a61554166806b002a107c24885650ab627ec58a8413242603c45698af516360c548c184631336583c55c4491810e03a4035841f0cf6054c2aa82cd002a237449985570826065c49f891d0ea603c4508831523061dbc23185eb1195107e33d85670ab2158c49888d701e2460c0ee88c481d3021c0358015083e03a49ac8567111503a620f801500d6054c04386c50d82155435c8421161600542aa85670ab2249c80f80c3002a425446a871b07fe104c48b872d29ba211c3d3954b121a251452980e8883f005403580870d8e2be449285690ac22bdc84a81d513d5021e0358015083e021c24886c715f1124620f80870aaa01ac33d88090d8e27fa043c491083e054c2aa82cd0afa04c438d88090cf601ac983808707b6282c096881f229115f62aa8015083e124433d880900d627ec2ab93ef1365124620f801500d62c2a210c71b00d61dac387898d12de1cc45d7441f883e158c2ac8555101201ac00a842109224fbc2d781d124722642248c9ed107e27a2210c8090cf60774096813101c627e4047895c883f155440480150d8e107c4f581dd12b648e409689f701c615744fe441f8d8e005433d8afa872f179ca7941538dd61ba436585550d720ffc00a86c70826054c210841f0ace15644938b0515a21db456d8809108e0e5c974441f8842155403583ff1d122bdc5638afd0ac21cbc49294dd1012211c4f590c3083e1d32210c55500d619ec24885590ac23a24210893d1012280a210c3ff0e56537442390c30e9a277421088091231124603583ff0afa3a2458f8ad70c1e12422bec67b0aaa0ffc2b3860d0ee206f429f84918e56124229fc9df1012246a0dec943101228220a9c4130dd21b1c36586b900d60ffc00a86f50dee))) (q (q (ReplayFast.packedGroup 6 0x18a60b4824d01fe1d342d78009059a0b3c38d806b002a00cc969834b0f6a1e6405b80a1014a07c424788110e0a2bc4096803d02fe014c01481350f4a1dec1e483c321aa491c892890b0bc618a497d474d82d20b34167952711ee10d4126803325a602943da879910320b3c38d806b002a1d34335890b21aa1d4e3bd84908e9b16bc16781690d0e1d3413c803d04e6549c47b824d25a61edc406806b002a1a3426b917d02f206043a9927f02321b923a9c2cf12fe1c6c035801526761dec84590d512151d36167800902d2549c47b82cd086a029412692d30f5e41c451f87b7101a1b1c38d806b002a2fb4194927f0e0a1bdc3bd90d5121619ac346874d1ed20d3c7cb474d823a158c4754737942a28fa05fc03b0b1a2eb439b8f8d1f22319405f8ed48e6f137426c8c668b1b3a3c7388e8d010e335201dc821104641343d8803b25a63fac1248cd919da0004337922a849300ec9698cfe82d316bc0048015049205a42c6823306c20d647a88bd1179e195a2c6c359049205a436282cd0e3601ac00a8d131e0e3b2c01980a51fd61ebc8388a3f1eda1bdc503896f1edd08ae78b8f8f1a423b5c01d80a5010e1ebc7ca90710df228fc7cd41698e3619e448585af0d8a1b0400480150e9a08cc115822d0e8209fc031816921aa1cdc38b897d204211c42c6839c8e9b1c6c33c890b0b321c042d786c100120b3c00a822524fe06f413286578cae16360c183c8849316bc3608009059a0b3c00a874d0ea61bd4380876f049208942c647899f26021c693458d80d649fc2c686210c2205fc13782e7144228740ee896484931dbc38086f50aaa16bc36082cf002a08cc11a82491cfa19dc2c6476f8ede1dc611987010dea15542d786c1059e0054a9386750cef1084035896f2a2a0f041e491270cee060c725476f8e021b041678015044a19d23a9c75306b23c1a3b6c0150ed91d4e3a983591d051db611995e310511d4e3a682cd046a1d4c08e876d05b60cbc3e8905525a51db61ac8eca810f047428c808700751d4e1ac8d128e9b0b343b687531a0634f466d87050e9a1d446a2476d80120b3403580150e061bd4380876f0ee2399c755876d1d591dc638087030d820b3c00a8235044a18923b7c06b1cea3afc79c8d891e751d4e00482cd0d7201ac00a87531e6a39dc76086f92752029479f82f30ce21a8ca828edd0f961d14538476d85c255c23a9c2cd0ea63aa473486f90e0a3abc75882e10ea11d4e16682350e9a1d443a98fe11df61be40528119259e3f9a3a9c7050dee3bcc96e8fde8ea3002403580152ae11d3616d82e71de61be477c472989b229a221eccb91bde02947068e111972046c96c4329865228e2088c115016d041e088810717fd0436086843c85f3327c09182f88bef17dc46745af88261c6c00a82cf0e56435448586c50d82179c5038a8d08561b1c004806b23c61da4a13876102a61c04394872f070a1a142db84cf09964184552855980d616bc33d855913720c7c4e545af80d616bc59045598cf615644da831f139115662b1855913f11ca6167842b002a1cac38d86c50d82179c8f1942702a604945038761151a1b1c166806b223257541e183c102b61ca41ec8816883f107c2b1855912611cbe235841b08c51cae035896f0ef60f5a394c70515e204b406989f48a7f10a44c486cf083a19ec4e7442b88560dac1ac8db288c714fc23146dfa52a2fca0bbcde3248205dc1a246af86fe2e32356c05d24bd14ce29994e68ceb385c1ac8f0c8c4318441ac8ecf1a32317c8418e868c230d647b945f78cf623a22f5cb0914f622ca2d6c11318ad15a697b856887130e141c486748ad32f54299c359172d149e00a85ac88df4a542388bf287ef09cc1288568869b4bdc4bf43158292187cad289e486231c4ca0d424b9e363adc1798e70843704c41a940098d8e00220decbd706b22e620b2c5272075021e1fb8002809301ac4b7400980121be437b86e90dea021c16c82cf00d600544b78fe11caa350479d824d0bd500260048165059a06f40248413187506f61bf837d062101260b281bd0e261c540048049002a0f041e1824b07ba086ca1384e3293e10fa125c01502ca06f4389871500920b3c035876912de1dec044841308f9086e1ee846e837b00240b286c5059a1c6c00a890b1bc61b7c299821b078100260b28087059e092c38286f7062604e400483471fda0f74299400980120b3412586f7059e021c382831302ca005499d841303790c4e1898d9f06c638c2189c36b06c2372a0ded3070e3604e401e81bd0051092e00481650d8a1b0404382cd059e1c6c035801501a225bcacb897108ca04e401e86f9260e00a4209941b037b1c542cc8c3b150202b418a838d0625034638d80d08013059419b86c1010e0b3c00a834d0e061c0400481bd08ca089412a824b1c6111964ac8f98869b059419b8087059e01ac00a8279069a1c14004877b0dee1c140b286c50d82012404382cd059e1c6c00a8745072e18440de824b0ad2138ca3984650e2a14ca271c61b068230ec0088c6a869b059436286c10e360d34068c6e90bce0e5ca2980d10ec10d36167827900d600540b2896f049e0d34024871b2b2e04e49cb814f0b0e0d4a1a6c015009215a20b2c165069a1c1416783d7069a059438286f90d8a1b0438d857d0bce138a2bec06b002a25ba271d1e30ec1) (ReplayFast.packedGroup 6 0x1c6c2cc81f1279a2ce45a8890b022a19fc33c8b9516962e3a0b6c0ed0b5e002438d806b002a195c0bd877b21aa242c0b6821f078505ee0768015001216bc32b826304660b3c36086c70d8a03a40af8183059a1c6c035817b12de1c8486a8385121605b41e141838e3601ac37a86f70df219fc503896f0de63334312811d0306098c98e41838a6e3964619802d09be060c727920d23c241b20c1c51907e905ee7018ccd186639740528115259d057e07482cf00d600540af8e170ef60b3c2d780e92a4e2df45bd80ed0e36005486a890b02da0f0c10f83c882db05ec0c1908a82bf057c035801512de058e362871b140d057e07482cf19720b346f780a501da16bc00480151c2a057c0b1823304ca098c7088c250cda00b408980b71afe1a2a0b1cb7d16f6195a0afc2cf2a4d03b607486c1059a0b3c00a80ed0e0608940b696050ee2005400480ed0dea0b3c16680e90b5e1c04360822502da057c114870308425814119841300d60c7c190863112522b34098953d256e058c559422980d655c2112c7010dea08946668e031c2e159c72e416d81da1c0c07482cf02da1dc4707416d846603b438086f50b5e03a436386c1059a0b3c00a822902da3332114c7010dea1c0c33b416d9c0639740b68119014a28fc95387c91c9e1e6401a80b681db0b3c076822904a103b607480ed059e331c70881191bd20b346fe82db0ea22e3c72c86f71cad08a6167876d0b5d089e2f3950e82bf38e46f68ccd1c06385c72e8119047a2e3a076c0ed06da1a1c07485af0d8a1b0400482cd059e1c6c035801502be08a40bd817f077620a45f682270e0a1bdc306877b0bce156caea8757044243540d481ab0286052492d85470d0a242a114c01502be0f2411980ed06da03a416682cf00d608a4892877b12de089a124c35304772a040d581a90e3601ac048807b025a02b43d292fb0bc6151c2e64229802a1e72113cded199a380c70b866f05b6046454b820e82bf03b434380e9059a0b3c035801504a209cc5f6816902c6057c4b541638b5e1c6c1cf81630e3e242a0b4c0151be638e47038cbd0dee1dec0528e370e8a25ea076c06b002a0b3c2d7868701da03f41398bed01d21b1436386c10e36549c93f87050dee1dec43985e721aa242c34284d3099e132c83681691fea38bc3948cbc82d316dc0ab803d01321b1c362906d00121c6c00a92670cb6156207ec3c1078605fc13a40ed846609441e3882881d30b3c00a81690d0e1d3412480e904ea0f0416781690d0e09240748275002a1d341e480e904760b3c0b48687049209d441480fd0b5e1c6c035801517da03b448590d50ef64e9c0a5818881db0b3c0b48687049203a413a806b002a20a43a68bed0b5e060c00480fd04760ca4166872501da19f426786210ef64494110c5f701f21b42076c6850dee1be437193a70c4a13f408c841e81d303f43a681690b5e002416682cf00d600541c4817b030603a40768229260a08b41c583850d0625f4a8d877b12de19d44088611049a0b8447140ed81d21d342d78389030605ec38d806301da0e2c113897d0e2e242a076c015078103a63a685af071205ec12480fd00120b3c38d806b002a0eec074800d00ba0884368890b0dca43543bd915309fe155a074c74d0b5e0e240bd83bb001208c434081830d0625f433f8233049203f40b486870d8e0b3c38d806b002a104c0d481ab0296050c0a4861f241a558407687050ef618ac934925f2b3a11ac2fe80e701d20e5426f83ad02461b321d6c41f12650e5659b8b45010e2cfa076c149028605ec0c1897d07761c6c035870f0ec2164c1ca80ed20110e2607e874d00d600541c483c2849303f43a685af007a05fc5dc874d0b5e05fc01e80fd02d20b3411d824d06b20eb4124866f0c52345c67286a30c82413c26b916b192d18a6337824d002a401c41587af0f6e413440683c30d1a0db426b8b4d22d635ca124ce851cc2092466943ad8d8a1c6c03580150dee281c1d6896f1d0d0eb6362871b140e1bdc11d82cd075a33949d382db0ea10eb60b4866f049a1d34166806b002a401c3d7904d078625bc1b6881105b6083a124c0a50e6e401a11dc169059a09241ac8e6f1e1633dc75a823b149a1ebc96940fd8e9a16bc1d6824901fa08cc314860d859a0b3c00a860c8c530eb412480fd0e9a05a434385af059e005433a870f0afe163c2be862b224e08cc1e483c102fe060c5b442498d8a0b3c38d806b002a1bdc503896f0ce903f61d682cf00d6005407e87050cea25bc0b483ad0d8e1b142d780fd0b1e41b412487b7101a1c14360871b0bce1d842d5866b0d1503f60b4868701fa1c3a306d5e315e10eb63148169049a1d3434385af0d8a1b0416682cf0e3601ac00a841301fa183409886f90afe163c310876f274e25bc39083ad08ce196c0638aae8edf01ac5f683c907822d942b481832c991886035862104ea2fb2306c76f01fa16bc3148169049a1d3434386c50d8e0b3438d806b002a05fc09383c90e1e18349238263140e41b401d896f19c234ec26c8bac8edf03f42d7862902d2093407f874d059a0054094812d02fe1be41e48263114e1d441978ce110222b0c30840fd80d600543bd82cf0b5e0b345788705025a014c3a6817f0dee05a434386c50d8e002438d801521aa242c1e483c322de491c89285b7099e41b4933920f01f9)) (q (ReplayFast.packedGroup 6 0x217c0d5814302320f7ca889141052218fc30f88d500a630d20aacaa3025902a61d29527014203a40bd8069150601ac1d28a8d0152125493f812108aa120c0aa40a98e3602a20bdc0e901420e94546803d0e3605ec250818309fe4904029865924f9060e541806b074a47d443b841110be2e0c0558a9082f703a4541806b074a2a344b9849524fe05ec8fa81ab10ee104442f8ac5170602ac5c893ed290612c4b50417b88aa113450b83ab089102a60348181015204869cb843e820324044b540a1820204c41d28361020221cc6139527024609540748a8300d62a344b981a9035621dc0af885f02ea1224016817b0a2602845c88c830822048424687011c5102861f48b831686028416c80b908020cca0bdc1ab0352309c1d2817b0d4a387a0bdc519022e09e4475410186c2309c07483a502f6354c0af81010252309c1d295272c8e0954381827911dd05ee1d280e9023a02ac54689731506592c68f8b8307d205942a08a80823b0e9442f40e9874a057c54180e90e760d8454180e91c4a0e94a93811d1c4e05ec711818304421e143ea81190315088634f8a8d0d7a2aa4289851b1c3e424c439418b866a0cc4119823d05da3784abd8d5283070e94244952682f72ddc40687d50912095c98a411d874a2a0ca93836101d238940c18e2304ae05ec08e86ff10e5047628d811d00061e5c3cd81a70f0a4da20bdc3a5150603a40bd8e2483070e94541836101d2389437d817b8e7a49fa0b4c361069e2e020afc8f704c502fe1ac8b8480772a1c004897f151a549c0af80b1017e2e1401d8a870012549c0af80bf197a19546aa8105016225fc5c2806b151a10445408a6316864fb4b5084b1290625149cb91f482bf2a1c4378008807700ec20b40bf856e23da01dc3e91501002601d80e90d8a1b0400482cf002a02fc0b4841302be4e5c0c18c3b0776234421f415f882605a405f803b02be03a436286c70d82002416682cf0e3600540bd823300d60c44a0d87150442062c37c8705284e14fc4b78f2f1dda3f542b38d368443506c38a8c3b03560c4497b823300d609cc13c8393007a1d9c11085d10b3e45f42da80ff04761be438294270a7e25bc7978eed1faa2e3c69b418ba8361c5461d831125ee01ac1c0837f04ea1d9c0c59267044308a4836418b80d616d412441838e3605ee0bd87210dee179c9fc417b80d614fc4b7877b011105a601d80e9082605ea05fc413017d03b62f3946f0e4102fe01d80e90d8a1b0438d80bf0dee05a42f380ed0ed105ee7fb816d82ce0caa0b4c0bf00d600543bd40bf802a00ec07486c500120b3c38d8721017e01ac4b7816d044a0f24113853c817f01ac61d896f0782565a01dc0e9002a00ec1be83c101d200ec1be82cf0d8e0f7400a84e30012026c0af827526ae0234584894503be194201dc00901d20f7404d815f059e09cc01d409b871a4c0a01dc0e902f61c6c36286c10bce18ac1ee92f7002a057c3638009059e01ac04d825100762fb4acb88f5027206ac0d48c3b200a210ca13944b08ca4e24092812d0bed026e1c68b8c807705ec3ab86f7002a00ec51d83a7013645b4514409b8cf626ea01dc183002a057c16783f700d60b3c166876b02be05ec0b480e907ba0054004809b2b36060c3ab86f70e0a1b1c8b681972cf60c4c0d7818b030e0f642f885b722ba152c115858d149e00ec5d6855d0ac6291a04dc18302f61d5c37b87050ed603a41ee815f0d8e0b34167806b002a25ac0b4855f22da0d0400c8011297e08ac2c6803b017e2eb426b809a830705ec38280e907ba1b1c38d93970c36138c23381830bb20884af08bab013a169ca4787a484434e5c16682cf15e2149a0c1c17b01d21b1c1ee801509c6119c1c7871b0d8a1b042f3862b25ee00241c8906124ce41b42708131223a08820bdc15f059e03a400a800907ba11b41be838d02c709cc128853c82bf03a4004801502be060c0b183dd2205058e0c1871b02f6242c0af87010dea1c0c0748009059a0054024824d064209941e182cd0dea1c0400a800901d2057c38d817b1216060c0248703049a0c84209816284cb0e0419e826486433cbc7e78fd51a6e2614776424d846609341df838106fe0cf475282659fee14fa126c2330782089e1bf833d02c63a920c1c0e90e3605ec48587150e2616640af87010e061b1c00482cf00d600544b7959711ea11944b88139082606a45408c3b024a060c238838f038602b435484272486053c4a2418381d20b3c3809597002a00242098c3b02be060c112c6f10a7e39341b08f8a83070b3c3809597002a0b34363870308ca23d436286c104661a64112906d06c21e220bdc15f0e0203a400482cf002a193c349841302db01ac4b7941b0686565c1e4837d0112058e8a0853e82bf1c0437a80e90d8a1b0438d85e7044e1d84076c5f30e2a50f2074c6c50d821c6c07681830bce03a437a87010cf216ac3b040e980d60b3c16680e902da0054004815f0306058c0bd876b02d21d1438d843521aa0934335890a82d305a4719424d849a0b8435186d3106a420451f80a504c70d3c65d424d869e389a0bdc06b086a49fcab882e102f6389a0b1c163030508a604883528307005403582cf02da1d4a0bdc34f1c6d05b607680e900120b34167801502f605b4316862b0bf217ec9a083fd252a2e1a0bdc15f01da03a42d782cd059e) (q (ReplayFast.packedGroup 6 0x1a4208871b00d6005408e83a10c3650f42588853035e117440f844103a20c721d0ca0d0fb222ca1cfc121072b01ac8fa401380260e02073d24101ce13fa03fc07f0c3d0a5630b829509d50c1e57083070a210e467fe835713890e2e30e91ef052b438c0cd8294871323e41004385807a0f6a1c0c61d04850dee332804304010d461638bfe868b1aac19fc6650d910cee5fc8014865312c41a24321976207fc00887b2860f12745f740d78046035c68442f9959206b217bc703037d0b5e97b85cc85a702ac5f742cfa572203a043c2b7010d0b362e185c6804f007c013418d87960632161d55104990ae601882d2855b172400a429190d20022086c71502190a0e5f8801484f3305416442718c360cea132c8330029098e156873a84a32d6400a424d9bea0b42124c38323e1020e041807904870f6c0d9419f9346196c857815b1fee29841be81ad07ba067a11cc71b10a1085615388fc840b090414141bfa5520b5a079c40f040a03cc878840f082a2742060c71b032e56c490782e4812f03041bd8585012d030620785852b221ea40df80c113e5084697c8820837f1614ac887a901fe03cc0df41f585622b246fa418396ea41dc59641578d8e14ba091c7db0bad04361f896a0820f014c32c40e38df618f205dc0bb000e060c071406f80d6185ca49857b00de0326128854a80df189c2bd806f019202ac30b810716462272083cae1031e16f45e040e3820e303a064c0c90b6e15ec8a640c98af615342f880c90c7103860fb82d6819315ec2ef840f025a03ca060c1d912c501b6036965a80df15ec375806f018102ee08682f880df15ec17f80e12b22048c44a806f04660f24b02406f8dd6038c070806f0c2e055c07782790192048c2bd90292b2203c417f8303015601ac0f680bb0d261a5c138821103ea151c2a58a5908ae0f0a0fac6170c0a470205dc6170af607b49d2829b033a02ec8a782490a5502ee05d88ee819301ac3f98701255102ee2bd9591219e01ac06480bb08624a5c2168a3a82af15ec375806f0156055a091c57b0dd601bc055812302ad068e51985651469048e0d1861700de038407180ef01561bac29b806b0c5e09e410a8239056a0ae411a824d18ea3f04091804f288207d401787bf0d3a1e3c403829b00e615b40ce84d709b6144c4a68fae847308540d1857b04c61bac07780e301c201bc13c853700d6090c11c8c5505863132121cf2905863d0a11cc23905b20d4434f840d1e4d085637580ef01c603840378279034615ecac882d90a6e09946128e15009e19c43d087790e02384c34f86d506a220dc11982430f06381c5d9821484cb1bac07780e301c201bc13c81a306060b6429b806b04ca30ac71d8e45047e51041a887c10d3e1fac72186d70e021d1c72342798c2e15ecac880ab00d623cc954819d0e0206d42bb916284cb0af42bd806b049a1c3494b8c310ef211e4091892a849b15ec13141a380de038417f857b00d6068c12682651bca377c15e82631bd509962bd806b04ca39cc16182631cf109962bd806b056a0ae474f82638e0257f2126ce771bd20ad474e41a38af61bac03780ab0d0e055e385853b170501be14380f102ae01bc07082ff06061baca3d8015219e11f4119857b2b223fd41e1827104e63c447168f85254e3e0c0438d1c82af01bc14586eb0af607b40ab824d0e3e15ec128857b0dd603842a585f1034615ec03582d70e0218f20d1c6eb0af6152c30181ed00de055c145824d01c20bfc07782750e2e01ac19f81a30cb1055e2678156849b242c18b86970e15055e349916e80df038417f83030dd607b4037824d02ae15ec3628a53002a0f2429a82f70741093603582d68493133c52141578af65642037c015050e433c078847d01c20bfc18180e30dd615ec1e081570e16270c03782492b223fd47168d1d18c63e1c7c292c11f110926ac8809c80df15ec53785dd00dd055e03582d7002a1b1c38085770d8a15ec7ff83c1097a1a6c95a85f10c6e177c7fa809d0499038605586eb0af601ac0ab822b0e1609442a585f10c0a03849a8820281c31bac2bd90cf01de038c18182ff01e203840ab80ab04561c343858779049209442a585f10ae20a2c0f6944703ee09ac349826d174a196418b8263067e0e62131c47d049a51e47fa424d9a3a318c1268f8484a316dc8a6424da43a3e0a124c57b0dd602ac0ab822b0e1a1de438580e31556185c055822b0ae2092455b422b97060b2a0abc57b0dd603840558287052608ac36482870af61bac070806b03da1c343858779155609342f885f5256a4e6c2a584570d3609ac69181571fe9093614386eb0af61c2c555870d0ef202ac071822b04760926035804724d651644a28b2116c602d411e856508162bba11ecd3f057a3402070c66501c108ee5398c5101c108ae0f6914f0c2a15c428285bd099e19942968211008e284a114c04f0f725102113cc17054a2fda0c1c1832816001a07dc4a1035e1c1407d422599ea0a9c6a442218b72538a0c5cb5f17762f720c1d40b060d05ee153884f107a33ac6788a6d17f9037606e8ec282bf0f849468d0e81d309a45f040a98352059c4a781c32826204c54040a1815202840808ff501d20d8454183a5151a25cc42f96470d56105c1ef83e9208e06ac5cf40a1874a549c1b080a1151a122405480e912e62a0c38d841702be) (ReplayFast.packedGroup 6 0x547f9444f8c3632ba050c361069e0282226d64706b621ea220c363069e36ca21ec36306b6342a21ad63d1b6d10c61358b7886430dfc12e832080730a9415f803885430adc150836b195102d6215927d06b20d6c45a4039807236bc53e864900d62dfc05a92df069e3b34a0d8fed07ba3bac859847f08223fcc8838b08816b46cc77780e9016a311a01cd1b31dde0d8c1ad8ed91d9a03a462380b516f20c8477b836d06fe00e473587f50cde091c8269300816b08cc135825d1dee39ac26e866f016a1a32216c0ab04c50cde43c8880864b04a436883370cf60cca0f8c1f1064a0a841528b508853228c4f5442780d6361a0f7c61700d6189c56081b30c02181c16888f900d6185c0d981ef07b61644a4844238832546c20d42d185a2322c0df441d8852262420e86cf154d105620a80f3161110860868608883f2b340ea89da8817097c998435d86ba34021fed67f0e110e06a9d838087b30f6409a90ec87b31cd423090ed0b8250621e9cc0106c62fda1d7c6470535048e079812284cf099c49084c6872f03cc4954293a26241f20f6c1ed05260e5a1d5c5f10be642ac2d589bf0bce1d821d4c5f12c0d0dce1b983af074e28a21b9c3a914750d7e3d6843a867f3dc41ad8dda86773b3c1ad8db0866f01dc496433380ee238217ac06b00ee2522154c07711e10a065ab876484e31ba45ab9455078108be3e0880d09ba23ea05ac4dd1046209c3fb878f14d602d483441b58baa00540da833b06f22dfc51e41b5836a01ac0df41b5812e00720c8ca25033213aa0c5d12506a505f685288cc826f09c44a240558c0201541ed407780ee10440da40e5a14a0774466407782fa0ffc049818b123e03940c9807703a2429445f40e58316245448f80932c1e039485288b881cb247c04980e5026e247c049960f119904de0c8841681cb024c48f960f119a005448f80932222216440a83ff00ee17940c5817d0e361d140ad9141230611b407880eb01ca187c1ec8941026e24d20c5c18b036b06d40be81dd125506d64a288cd02fa5594283418ba1ce2514a9b817d11be0744466417d80d6251a0a9c6b10e11024e3b5874506bd023e0478595230a46cc2fe85ef1821023e0478093007e054c62880e903160a041178363169d054e04784d70b32166c2f782a900120b240f88b27068e054c0da817d05d7147448942a9811e165a049c5b30b7a13ec049869916f10a060c5836316e108be35c82bf03160d8c5b641b5969e0d6c5ae417d96e20d6c5e9415396de0d6c5e5409383d216cc2de84fb09ee19842f78601011e06d400482c90dfa1a449a4408f83d217fc2fe85950b3616f42f785b30086054404784fb23022682047c59b0b2a010c0a886010bde024c0478b7f036600542ca85ea810f044c15c401d803a1aac00a808700d6104468f825309621b245628b830cca198c5df800f02fa124c24c88b703ca5a8414083d722920de40a983b9078d054e2318b83002e1aac117963102a62cea140c00f0156007c0d5903724ce0544108d29100d21b444a241e583da0054154945306f21d7a0bec01d010e104400a86ab0d922efc3328b8314b22b14258803b12fe2a340b48a8127da5a82043c087003a1aac00a84b10d9219941d5849a810f00743558015010e0de430d85c5084616d48718595002a2b145c882a92d41021e108849f035a005425881e5283605f400e86ab0d92197495086630dee1c140434211802a00740f28b83033605f410841e5802a05f40ce81e50423125c2758bb7181107960d68015096208440ce817d003a1aac364865d03c9084686490e719d1079624f81b3225213ac382861b02723fb4506929122160dfc09888ba82fb0074355833f0029007600e801503ea06b400ec015082212c400e866529d22a7c5398b6700220de41a38854803b0054258801d02fa07941b5885683cb104400a8d9306b60d8c20f8df082fb00740f88015055612c41298411035606a4a0d90a90d4a10d493e86c909260d6432e89771bde32dc6fc8dfd023207946ee817d04220bac1748e011a9e525c31942119bde005423b833324621f4433681a71c021a3c37c84d9113d05f621a849303e208cc12c8a4518463fdc0be8057253617441d041e58cde0b8c1b9824104221a2a00ec01507a60a941fe84b10822079493e941b207a0d1c1a18d950022439c1b1840b0039079600a83fd07a60a945bd81e505560cdc2b99527035606a4249849921521a944bb88050d92383432e84a51c2210f444f86f91c2a1a8c33682f50c860a021e9c3fd002a12c4208806b19721084a0d927d11fe124c24c8977100a0f4c16e89b115260aa45714421802a12c42088ca706b60d8c93e841f90de40f41a1817708170ee48a483a087fb0054258841105420ff4200c36b19450ff6a0d835924f90aae460886105560a845ad43f7972e2e6430443f587ea38ac16082bb1c0d0fd667c8d1b056a32f21aecf230582383a1aac35d02722a1a043c01506aa07cc1b383591eb6343478080871eb10d5600a83551c0a386c15d8cba86ab0d547228e3f1c7a32fc01a85190d11028670c8b8101410fc615a8cc287c33b846398f2282a718c437c8152878f2abc87383a087570eac1ae43ad921224544a5894712821d3c49d43abab2a2a1a1cfc24d063b113c24c87050eea125400a839f10de25dc098812d00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc0da403380fe0284058800900661cf471a4033802a01ac058807f2a4e23fc08c86e5091e002439d896f2ae600cc1a58233046a39f433c957b085a520c32f8afb0a3a0ba2058c07f005649fa03fc13b035606a42098009002a00ac38d806b18760c44a0d92f70e2a02c44b8807f272e1cec23380a90f4a20bc1a993e5111902c60048015005601ac4b7862b10061824a09873a80ff104c09d941b0e2a4bdc1888139187606ac0d4801500561c6c03589710c120534a0980a90162081c12794c3140a223451d81dd10ea01fc4b042078e361d9c0c08314829b002439d4145829a05120aec13907ba4e4c3b1413b8056565c00a813b0c562a34004841301a20d34a29815d28961cec22781edaa8622ca0aec13b00562a3406894530826002439981ed20090346209800900560d0c1a086490ca6007c068815c83db007c0aec29d0e7504ee015857d2b2d00ae09d802b040e1c1c0988981151a07b4015834700d61c1c0988981025a014c3bd820702ba09c409d842d0d221a4c94d442da1aa02fc546871b0b56113418b42eb814a115c10dc03521fa02da103c15d00560d1c1e4826f224505760f6802b0012104c1a3806b02ba1dec3839239293e51f4098812d07824e948f1898128e6555439d415d805604ec103821b02ba06ac8c782031519086e015820702761c1ca4f8131040626920aec02b040e1c6c0f6800902ba0f6c0d7861f0436260421687070259086e891802a840f0524a92418b9fea01ac28f892b119a07744a3402b80564e5c1038944805701ac1a3802b03161dea103c3470919062e035818b078500ae138813b0e36086c22e90d505d600ac24b83170cf21a4c9e5952711fe39f408c90a5013a081c477449783da0bac37d862b0e8a09c4004813b0d3a1ccc9d2844d046609844c082c90a3e53f4836849719aa3004692968719cd125e24b84691e323e7c2b38ed8892f3c4c76a85671f2111a628e83a98d7a4194001402b8276117486a821b04e21c6c01583a9062d00ae09d81ed151a05a41648dab087a002444d86fb0cf21a4c1018a1f0056115c28e81fd096621721d4c1ed02762a3416486fb001211744df83a929950bae09d90d50c5607b4004871b09ae263434c873308d22a3444d82c9143e0baa234c1ed02764f2c226c00912fe1cec35a8a8085d736ac0b482eb08ad086e22e844d068e01ac10d445d868e2a52226c13b068e11344c0818702764e5c1a3844d1302010c101826126ee2afc1d38b08889b549c47f8119091224aa138c271035606a433081ed00120d1c09d806b0e7611344bf88ff017e549c08c845d092e0d4c466807712560ec40ee848112923d2c23484a6892f1174138866103da002439d84130c8e1c1c34a8697026204b494d80db2aa91176138866103da002438d814308ba1c1c098812d085a18fa22ed397027619842269527031223fa226c27103520d1c035877b0d2e0f041e48843090509c6330864703da0d1c09d806b151a1dec34b83c104e2478ca39427180121cec54683c9272e104caaa9183071d07b609d81ed08622ef40b4843d057e1c0444d41ed8e02098c0f6813b058a113421541ed827611741628879035606a41a3806b082e1dec39a862b0df62b540f6869704e1117609d8876868f04ec00a84990e0221dc38084950932005409d8981177a46cc42a823b038a4eec3838131087d04ee09d801509321044380834704f2100e52c83a1a5ee0e84a0d871515020cdc1b08884874311ac61b836310f636521a3c13b0e0212542088499002a098c3308981173a2ef43c08a73030e14d48738bf5074108ee30e840282772a5409d834707c60f7438386fb0e0246949c980110476098a1a3c4170275086e0c58ff48277086c9cb848d08ba086c54a84130df604ec3838009092e0d1c880812d02624e9444689810686506c39d91e328e655521a3c49708ba086c54a84130df604ec97b862b093a0d1c38984e511190d1e97b862b06860d1c39184e515bd12768098187111a506a24bc21b272e1c1ca4f894488bb086c9cb870708ba0f0413781310bd5123658481df1165120e9cb838e88bb1bec2098a9506fa1174398941b23c50e3e276867b1611086e37d8413152a1c6c10d83c907860df43f2845c84372a5420980090e0e1bec10d813b0f3a065c4218ff703860d0c7fa84690ca655548a58263130204c4195c51f1289086e0358c3b03520cac42182631302086a195d2f70c5604e40d481ab200a1824a2a9412827704ec195838f200a546a23fc3db035d11f69468d35054e33aa23cc64d0c9e450c14d446b86d6223a124c2492339119e81a873a88cb11c429f8b8706c22f621c7c38f065511763b4951b2a0d01c6016807088af37241ad8f4c822300b40884441913605a415f843d888236d20b4c43d192502fe0b480bf17910ba61ac8f4c844b28ac04382251a92119415e8d4b1a662a8c5cd8ca51a6e46cc22e845705d234ec53986490cc254b46a28d19069e349c074825d181a57ac6704087857e0aec1528fc31dfa021c021950d067d021e15f82bb1f8646cc7ed82a51dfa29cc5d886490cc254b47f28f71069e3e84074825d191a021c7594465945608946a4869f057a34cc8d98d3b094a1174119845714e61924330952d1a8a346433681e722bd115e021845688bb2ec45bf8457aa1a07ea22ad027227a) (ReplayFast.packedGroup 6 0xde2031c1f50056126c031817d025204c405582510c8e1c1c00a8277071105f60be86d10056005407d822b119a061c5de82308457348c0ba822b04c905f600a81f502fa2b84118802b093602ac5518b8b088e1c1ca98417d8056126c0fa83030da2005407d8d23046219840be822b049e2332115c17504f608ac15d8c0a84f70af41a8417d8056126c00a81f506061b4407d8d2302fa05d4132caed1805093e53e81868463018c015849b083207d413d80150ed609dc617823108a60c0c2258451088a1b4447388cf11e2239420381930a2a4442118c01500560a7a031c1f50056126c17e8015071607d4015849b05fa005414a81f50056126c12786d10252005417e8ae104ca1dac3ba829105420944326823100c6154c1d642a1802a005c00782310c8a29ca148c1f50056126c17e801508862e82127c0151716110c41d4247802a29cc324840d2b2a4dea115cc5502ea3c620fac02b056203ee015801d002a06b48f7861d033a18042fd8607172207d2056cebf055e3402030c61d0366438c0cd822a808346142c09076805702b400a802b0eea12640308069008253a40218a7d0c9210440d581a9287a507413c8a59156e15ac022920e808302b400a802b008206e424c80fb044d018602080ad0eea00ac0dc849900c203ec1138014846b093c44d4227846a1102030c01529d201842088ba704f1018600a8a7d008606e420881ab156e507481b8045087d00ae02081b900d6089c8fa8061015a01040dc831d0932005401581550822162452c83a1048d05560aa870a844f02b40208775044e0754328422780d201de03b894a80c302b402081b9063a007468f806100d218740d7814b087d0186056804103720c7468f801d0d7e1c143ba80150822187452c829b0a5a06bc00b80ab241e12d409695d70da205f40e882f4808302b42088041015a126424a8015035206ac03094e9174e29f413c81c514b21dd4a0e856b008a2832030c0ad0932125400a8061044e071442f422780c2089c123c0ad0932005400e8876844f02b400a8061093221dc056831d00c2126400a8b830eea02aca41952711fe04641994061808206ac0568499002a00ac035941b18764bdc329871521ce0c7452c829b016224141d080ab06ee4f4c00e948312d2141c4dc4041815a126424a8015008201840e2822680c301040568499002a01842208015046b08d4113d2df06c65862030c041015a126400a831d151a0f8c2014041808202b424c8705048e125400a8a8d01f621bc1ab8290808302b424c87750e0a091c24a804100d20c4c105812522820cca020c0ad0082018407dc0ad09321c14123801d073e347c8974041815a12643ba8705048e00740158041062603ec4a2812504170d8c1b08d9481f70c4c846917d041602741e9811b05520ecc4664041815a12643828247092a00540078a8d0522007411380410c3a03ea148c3e31705091e00e801505223144007803f026257a4195822708222e0a113c3630416089c60c420b915605d446641c7a6a627b20e0c03f18a1062e09892fb025905a697b842081a701ac069412f96aa1d0409440ad825e02b43ce40e787c602fc0734161854210020a7c2d70745039e1f483e315c22a344bf8a8081a710a44cc867b03ba256a056c12f015a0f0c03591250ef502b6035877b01a618b438d81970c36031c892914b029e072c1ec81611fee071c36c80e70b7602b49568755082e0024097802b0e16062c12394ec82c31d6c38d80d32296186c0a783d9082e4494063812f005605842d0816882c3034c30d9125018e04bc0b081698036062a0b0c0d322961c6c30d814f07b2105c00485950c5a072c0cb84a704c61d6c015870b224a031c097818b25a21742069c0d308c204bc859895510ce3fd437b841315464b7a069c5eb082e0024316812f005601ac9219027224a3fd416780d302c23fdc3ac875b0e16163c09385e302d24bdc1a185cd0c9e13520b4c02b00123fdc3ad870b0b1e1d643ab960b224a409c06592430c5a1c6c0e081690052166c88c85cd03560c6c26a4169859203fc0048c13143e010c6d5889b05d605a20e0d60b032e18b45788a8d069a06ac253416181a6582c8929027082e1c6c2e58161038205b44e28c1305de04c437f820b0ed10bbe516803d15190b3e81081290a1e05b40d58a8d059200fc810871b138a0304178915884171cd45ab881323c60024021873a836313440d2419f8dd64aba097d5b3005601ac3b5877b090645040ad87a32b5a43b43ad8417272e1944571860f0012450420c83ff025e2afc39683a7067256343f687ef0fae1f8c42481b106ea0f543a1929d0d4222bc550820b05e6457c79f412f8e1615548c180c30e362a841918945033e04bc4e689a30b9e2cac5908b172562140c16742e98d7627fa123c4e90b3d04f609e829c845f0db48d980e906fa0c8417482ef068e0acc75e884f1d823104123822e868f33444ec8d0319fe2ffc117c04f045e451a177c2bf02f50ba68d980dd00722fec23e8cf31a8634e46058cdd05ba4b9a153d619054e10d401c9640854f586417782b3054e0ba2177c35b05dd09e613c88a481bb037468242e999ee0d6c6554279915a0d3c96f4271811a2f82127c43d054e36aa11ac3e304f1081e66e8d390572302a0dac5430cf604ee4de89ae81630f8c52c835e80ff)) (q (ReplayFast.packedGroup 6 0x18ac2324087808a0084004802b059200cc3848c5d015e00ec30d8595002a01ac2fc80d309220084004802b059200cc384803b0c36165402294130ade0084004802b059200cc384889d00760054035939728323fca01dc0210592005401d808701a23534a9340d18076021c0358021002a25bc02282c900121c6c01580bf002e02ac06880eb07820f0c3f291830e121cbc87080fc81d701140358021002a00ec4b780bf015600ac07540d1808a01ac0108015007625bc05f80ab010e00ac06880eb951e0282068c0bf015618aca0980210592005401583c32306529c2df872e817f18aca098021001200540158c5d053a1c2454e91270d660f041e18a810ec209bc8ce408780d6008400a896f0c560114164800900564bdc05880d30be6021c05f801f18ba1c2454e80d0817f00ac9c988bd0ec5021e010804525ee01ac00a896f0c5602c406985f30592002401580330e12317400f834127261d8c1c68273155900ee0228021059200ac05f803b0356021cacb403b816200ac01082c90ad200ec4b880d2816302bc09e4087805617cc0d580870ca61c4c14e801f068222f43b190cb0111021e01082c9002a00ac1a18de302ee0e0c3b18086807700ac01082c90ad2504c00a80b101a617e401d40d3a82605a428086090e62206a058c02b1876506c1be8715016102fe0158021059215a4022801507ae06f40d481ab0a02003c055920f01820e3a058c6df0c11022601082c9002a00ac23880878a7e0222022c087272e011416c80210592002400a802b00d60f241e1821706da514c4b780b1060a22746cc8021002a00ac9cb83c328a60f2405f80210512005438d802b064a115443687a5229102fe0108526816308cc384826f0162385c62b8e7b0f863d1a058c0b1187e37b467092d7022a41ba058c0bf169a41343e6832f016230cc08a8ccc817f352c647804f022a4272058c7c3169a30343dd87b125a5021e0228021002a021c050cb090cf62832043c021002a065c043913323060f0a043c62d00420a2c00480150e3600ac0358303113a03ac17f80f122821c241e483c30d2e1a64349827f02ce178c26a814e808b0084164803300420b24004802b0e120c040b1403b80560fdc1b58b728043008404384168043008400e8d1f082218745c1801f015600ec0d780450422483a022c021082200745318b83015601ac9cb948323e900ee01084112cd6007438d802b0d861bb4022802108222e0c0079503021a028401d4045804210445c1800f2a06007430e86ab00560d3421d80bf12a60a0c2504021882200ac0108493008a112c182895310ee11045de8708808b2a245d088768043104401580210356128405890d3174229d453e8379053601140f2941d206d02c60158021094207142088a5900d61ffc43180b1058a0cdc5a98b430156034c0dd81e501cf556450740d39aa2324415f8d588163104452c871b005601ac4a9941b08f22efc1db864b0e2a4c5c0f98336804300ac2508411004246cc869823b27760de2010c88323c600ac010846b06b621e4b23895301620ee430d83c6810f0f7c38d80e7059246cc04380d300860e441108619071d088607382c901a6021c01594e90c3a0c1c16c871b07be010c1c88b7f177a0f8c0358221208e3fd43fd880a844346cc12e83c30442499c2b040d3810e0f9c897408781ce0b241a28087044e039c1ef871b00d6010c1c88ff30e360f7c07380430722120a043c0e705920d148d983df0e36021c0218391090600ac03583c3211225bc112830d01a5021e07382c901d20d141f183df005601ac11b896f03f6039c16480e907c60f7c01582370092021c0f14237805642247ba916681cf00ac11b80e72112012211bc2372166120c11b90b30f3908de1ef83e3005649fc1e191090905039e11b8413005601ac4b791c501cd08de209829507c60f7c015806b12de0a048e287392ae203f411b4295852a104c1f483e3005614cc1eb81bd05422b8454042a187864e54241429587be1c6c015806b078225bc34b8720846f118c21582e3046d0a4638d802b07f909f600a9397078509ee316846e84cb010c8c0425380d606fc5fc825282a7054c1584253832201ac20a861711f2091e0d68d71036506460c88015002649dc03584a306f207fc24f81bf049a0074355910d05062aba0c8c013048e28f40218190848f094c38d86450c92091a129c01304a6185c035863d05ee19a2129d2770c2e1fcc035942b0976109a128caa32d01035e11280d6849f094c36485ab0db61d82123ca01003908de454836b06b23692118c02b067d08ae015871100d603fc2c9926d0da107d664e81191ad105f6361872081f703ec63e8fc709ba3f3207dc0fb18f6137c7e440fb89b611d2031c77b0027004c01580fb046e06fa009c063005603ec0098269037d004e015849b03ea004c18182d900c605f412f8015155608cc07d802b002a11dc1158171005609f47398d631acd08ae11582bf057a34b466b8187193508ae115811905763a7c7dd963b1b0908ae6508cdd1a86061e087963a802700540fa8013174205f2009c01303ea018c0be803f0056126c1f6801514e6191c48382508027018c0be803f002a00ac24d80fb272e01f400981ad048e1aec590417d805603ec0df4063805603ec0df8063002a2dfc01581ac80c700ac03182ad1692) (q (ReplayFast.packedGroup 6 0x21c3338a1f046609740698cf51a9235146848ce10d42081433784d7042a144c83640d3806e00ac0698141006600dc007802b01fa3b1462b8f451e8239ec05280f1005a02dc3cb878304260db419c81a081fb08cc01b800f005603f46248c3f191a0b6c8f2889681fb08cc007802b005a03f477e8fe51d660294027866f05b6518a07ec02d001e00ac07e8efb021a3ac207ec02d0466003c01580a91cda288c26b84c320da09f4289836d027a000a054c0a50d4202dc3cb879b034e1e1435e85130d1e135c836408781a2004413294e9006e00ac04380fd015232147998fd91fb6044c12c8185171e535412e8fdd18a6363207ec01101a253a41328087006600dc0158c0d1a9235146848259023e53540ca8ca504ba54041e08c531a6e5624a0081b4815300dc01580a901a704642d640a980220344a748265010e029401a80b70f2e1fe401b802b01fa32343398fe4810f00dc007802b1dfa312467a8ef10a3a044c069401181a20e940198037001e00ac0b48009029e065c8a59191230a021c0bb816d0b5219247fb81c3015222f41be950100222c4c8c08233032a3bf46248cf51de2299477d4195801200dc0158185032a303467082b91a89065600480370056029401a80b70f2e1e2c07e8c8d1fca3acc26e9068830b32147538d3b1fb600b4086c897014a2922043c0d102d2053c8a59191230a00ac0fd81e302320024118802b03c607ec007833b021a1474043835b1ecd059e7fb914102ce0f0a0b4c033082d053e03584831fe500ce20980d100660536a748044806700cc209800f005636c4aa78db8806705340a781410826003c0158805006603ac008819d035e42cc30e8328829b05040a684110f39053e0a78141029a10442b08413028205342088163801e00ac44c90b3078606520a7c61b0282519a0a6c4110906104c8a083dd006504f6a30821281e302940168a49050900ce007802b0065028600e95e906f100de0508037001e00ac67a8d2701e200fc4c08d0901d6351412b80091a9204f4670825f0a7904f6350825705b619bca42880d048903c601b80a10056349c1b08ccc8143053401b802b01e204f40a78089143e19240fd83c9030a05dc2d280a0829f00dc0a6802b19660dac66640d1801e00ac068413d801e00ac09e414d801e00ac0bf80f1079204f600a80e9100903c6007802b04d20346402814c817f014cad540a7801e1cea01bc037001e053401b800f0056201201bc00f005600fc4c080eb001203444188a1f0c8a03c4052803701fe04f4350807708d204347ec8517024e363496380a71d4e1224240840b16aa02fc7e5830b084904f607f80a51e8a3f947ed92d9006a3f8c05b81270f261e646c790710fa64b1c16f8a3f1d660cc47f48b5509020c2c7e940fd8a3a043203bc02b04363cca01bc0f1014a00fc0688a1f01d600244c0802b00ee3d147f28fdb01fa00d439480b71fc61e5c3c987f9027a135c01b413da78212b47598d8f048220e203bc0f101a2287c01f80eb001200ac03b830d1e6600d487e905c80ef034401f80eb0232005438d806b00ee24ac7fd81cb064d043635083a881fb04647a240a7814e0b7c3e240f1807e034450f80eb0012003c0158efd01e23bc4069800f0056046476240d3a1fa000a068c03f01d62604007802b046609a412f80bf01a23bec76280d31cd903c6007802b007e03ac0048efd0a26146c28e8ef525a23bc2069c66f02321224833833481a309a405f825f046600fc0758009130200ac0698f411cf63d1433786a101a203c435e882d034e1a2a075cc510089034e07582db054a00240528269017e08cc4c0802b00d603f47f2882b0cde363c0a78a3f1fd2034c289810d0a2e049c2a2859309ae1a34410880d209a1f5409e414f8f8e41c43c187cd027b083c1d3832c81a704f419680d30fa104f61d392bf0489043600489810056144c968871081fb03ac16d82a504d202fc12f8233130200ac06888970f8e1f2c83887830f0a1f3419683a7041e03c45a340eb854a002413480bf04be08cc4c0802b1d661a8406880f10d7a1e143ea80ea81e31a8415985130a3641e496884d71fc23ab41028f3a81d70464244833481a32604015825f01a23ccc7ec8ea7112e1f1c069c1a70489034615986a10ef902fe007802b1e3a3b6c15280090e763e8401f89811f3a02fc4188a1f0c8a3e4c0fe82db05b24c7474a40bf9f421a84119825f1d2a19bc102821509ae144c83c8f30815f00ac65983631a4d02a601581191a4e047c606808984d21ada043c009001e00ac6ed8cb31bb236c4350811908d101961b18f1c808b003c015803b844a3d140328d0880670cec0fd82a503c5008644e81c9060a587a007c021082600841648009002a1c6c01580450076165430d8033010e18ac05f8467001e1d7438487e5272e0f22007c0330076011404380bf015e186c0d7814b010e008400a8033008a01ac01d85950c3618ac0078ff2810f00cc01d861b0b2a01140108015005601ac4b7827b010e003c05481a9011102a601580210592021c035801512de011401d85950c3600cc13d800f0a7e3934069854e801f065c8a085010786005c007801f02ce2092043c02b00420054022806b12de09ec019803b0b2a0b24236847106fa02a439540338076165402280210592002400a802b00661c24043844f0c5a) (ReplayFast.packedGroup 6 0x104c01b89810e221c24373801b02da0d0481081272abd006e01b80390096019401589810e224b4400d871b00d6004400a896f224a00fc0cb809f0e121b84045957108264354503807103f201a45f6401b8c36452c063814b0ba2006a034cabf2a7a2b8a032c06b002200e400a896f009644940cb802b013e104c01b861d167a464406580431876019406090d500d2260405f94d3052101a60358011007200544b780370826012c89291911876019486a80710086065c015809f01962cf4060955f02a2056c372901300d241dc8b8407180d6004401c801512de012c8928037078209ac0fc829080d300dc00a871b005645fc28f876106e607e45034065802200e403580150096032c37291910c3a25bc892822302960f0c7fa801b0a3d012e01c8015029d012601b871b0fca4f2c8f14045806e26040158761289645fc13583c080730124022803902c6105a024c039029d011601c814f007200ac01b804908621c2438d8197228256c4936830f008a010c53e8a750356191437983d9082d011601b8431001e0a9c1178a7680730114024803714fa19245bf83b71fda09741de8379092603a421891b30022003c015841124ce17442dc85bb1fee012c3b19171045600e439e80dc807300dc8d9800f007205ec1038d4280970044007806b142e112407389b116d60ce40b9815e808b012401b8431001e0a9c1178044809300dc1138049005600dc53e8649001e09e4aca84a0809301ac008896f006e01241138b57001e09e401b802b02ba2e9a024c037001e00ac0248a7d0c9209e45d390891fd90126007802b046a525401b804588221e0201bc04900ca003c01b819d04c600240b79489003900de01b80450022003c035912f009501260348049006e464421f4049809201a60228011001e01ac025c06912dd012638d8065006e01248a583948093186c02584b90091012e0cd81ae809316548ce910f1682176c3f485cc806f012c024801d00ca522401b8049001e012c004849312ee10440388045002201ac4d880e7087e56fc21c81d5039a052c4d44071806e01c4249804880e3012c00480450022003c0359589248201c4208834124fa26c419c844880e3059c01b4065809200dc38d8065007a01c42498719002a05fc0228011001e01ac4bb841101ce285c03b89b080e300dc0248493002a019401e817f008a0044007871b00d610444bb8a172b7e26c40ed81cd01ce439c255818c80d30074131406580921044024806500d200dc2498015008a0044007806b00e226c450b80e712ee01de5b58439166901c601b8049092600540078ff702da02d2032c0370092124c0329141024101960358045002256fc01b8049142e01941e2809d21ce418c21f4065806e0114008806b06f2452c0e680e6809300cc022c0490089012e00782628093012420b802b006e42241e1804b08c2120a025c037009200ac20b9089078645042414049801e098c01b84930056007438d817c806f00dc022c009014d00de007803702de003c437836110be0aac0f88263006e004438d802b003a18743618045035230eca0d84a121ce279c2258715073618240b28509113e062c31882f50236049465c4037801e21bc01b8411001e21bc008802b00d604744b783e502b90116007886f006f082c0b08363116900ce024801181a2004400a8071002200540228ac90066004400a802b006e012c1528064806703440088015006601c602280eb01422a7a019c0d1002200540a680ae802300cc20b8010809700ac01b8db9054a02ba01bc033001e00ac76d836306c20d3c6d88e03174e3b3a008c011006600dc007802b00e2312476d8cf506c60d841a78db11c063b3c61d813914360db48e682331d8a05d4244807700961e343f083b480ef00cc1888c3b001e00ac1c68393042e3bb47fb80a880e300440048033006e00ac0388c6d181a32341b18361069e02943508c1f1866317c50d823318ae046424492cd05b20b7416d8c81013630fa038c01100ee0024015808701e202940168113016e1e5c3c9878b20e2034c025c11300664bdc068802b06c629fc0ba807121b6012c0278d5f1746369c02181ab027210cc8e690a081e3021c019802b1a4e02bc6848ce114fe30ec08f8489009e0b6c1b6820c810f00ac0438d27069e3462043c009005602940168113016e1e5c3c9878b20e2021c069cf1d1d2a225c7d04087822600ac53f834f02ea3a1c027807080ef002400880330056021c06986a100ee349c0578d09091209541a781ab023e4b8468c943d194a30ec50d83110e2a46d410b87632b1214fc69b40d3802200cc0158fa106c60d3c6ed8f71187604e450d8311071a473410b95891fa602a63b1853e810f0044019802b2b2e49fc61d838d2b12053a03bc02d014a034403b8a4b265d01de05280110066003c38d802b05b2021c5e28bc31e3a044c1b1834f00ee36e478681a1008e287c09c941b0622026c10e821f239a00a4329860b15021d8c28686f2810f0b6400880330056021c17082df05ba1e5c3ef80a92606026c1b68f8b091209540ba83b4815300ac0548d7d069e35d2054c0870f2e1fe444387990fa60454016802b01523d542448255066902a6015834f06b63e8c7c98dcf29ea314c3338f9d046602a2043c0a502210046068801129d20114068801104ca53a4021800f0056)))) (q (q (ReplayFast.packedGroup 6 0x23c2001c0091e4e0074017800308ee00545558fbb005a36140188a5d030e3a7a018c009002646b4450402d80120074001803f03d2014c1ed84eb00262282001c00905620024793800b003a00b4697804d1d3e19c401880571b0a54a408280a30f761e540014057807e09a401784ad183a13bc274817f0b4a0622026c009003a34bc01f8f27001600bc5f38be904be015c52e93c124e6178426b8fbb25ea20343ea8bb51b0a19640ac8066806300240168d2f1e4e01343dd87950062361408280a3000500c6004802d1a5e013482687cd1e4e0b9c7be800b006242147d2403180123c9c0178030809b002479382e70ce23df4005802f06e24bcc7d28d8500630c0c2428119120500b6004801d1e4e2aac7dd866d005a09a412f8f7d1d3e00c46c28b77104241341b8836f1f4a3d7c1f58b8a80632ea43e0880d16ed00b65f0801c8007002400e80b7000600d428992d11f5d002e0048f27003a002c63a802d1efa095c018402d801200740058c750112002400e80651b0a3c9c6978105001631d40168015056208cc01786450cc23eec9638e9f00ae04fc7d28481125500b61198be0801700240328d851e4e34bc08282b105da08cc00e804d04aa096411f802d1efa3eec74f86610cf21d2c31181ff001237447d28233148a01946c28d2f014600740f486cb005e0054038828705160c5c005837f1625002e0048fa5005e21947af81e70266002c3cf80cd03724354133407180121abc14991310392108c1334065801208cc0388c751e4e01941584071803a00240178233007e307402980990bc22f9c5f48f27056219640ac80671d3e0904018406785fe289a028c02f12560024793848509021d2c7d2404f882a0272025c05105f6033a018c9811f7500be018804f0256013c018802f0096314c033870a809f00240278faf006231d402580ff0b22163c03b88a11f761bfc26e8f271f82096452092f5104e1e3c009834900e9013e004804e80cf0024158957b025500c6004804b037e00fc5d88009005e012c02b81bf007e00c49f5822c8063002401781eb00e2012c2c78057037e58444eb80670062049c6c285911142004c1588f2705fa0a247d28481037627bc2ed81450b4901c600480710e1626040df4071801200bc02b804b260a0c04158402f801200bc7d7804f8096287c0df403180124b440df402f80123a7c01880091f7600bc63a8f2712da36140938d2f056205543948fb6806300240df80091d3e00bc4c08c74805f0024017823f1e4d00be004804b00ce00bc02784d700623ebc83c81be8063002407f82b909b63eec03b8fb6805f0024018802f010d013e004804f009603fc0398791101a01c47dd82b9175a021e7d78a1f1c8501c600480ff010e002437d8fc104523c9a025c009009606fa035c4811f49012e00480ff009601ac63a809b1f7601c412e808b1d3d026e004806b18ea012c1588d2f1e4e08cc03380ff0d32098483c8e9f1f5e01dc7db812b09b62a8c8348fc1236e1e1a03bc0090b221c1c4504071801201ac63a804b05623c9c033868704ee01dc6c2812b0b22163c450907904a201c203bcaa310762e2438590b30afe1a9a035c00900960ac479380ff04be09b41348e9f1f7601acb1d8d851546049c385406b80121212025c009056234bc7938015009631d412f826d04d23a7c7dd882b1b0a4894242806a809700240fc80e11a5e3c9c119806701fe026c19a87d1034e1e2c03b8fbb0d32098402590791d3e22847d790690b22136c7db407780ee1a3a04dc00901c23c9c03380ff01363df4135825d1f763a7c15c8faf248e41e204dc00903f208cc24583b11f86012c7dd80772ce5022e0048fbb057246cc7d74087a27a228203bc00909ae13742608fae80e33ebc2908fc080d7002479380ff04660cd43e881a701c2019c92384af1f5e01ac38386ff024e3eec7e08c7509ba4bd2035c0091a5e3edc098851904da2bac26c8fba80cf002403381be80d30024b0a4067801207a40338b7510fe011c33388310c3a47ac8358069012201ec3d2818280d3002428980ff00ce34bc06c80971e4e000c3cb878b0aea2dd40238667106208cc15885891f6e228463a91d700961a9c7dd8e9f09be41a2032c009047e096474f957b1f75012e00482330df609ac1308fc11efa3a7c3bf82e7009e0e9c84e4049801201fc3ba88a0808b002422c403980124a4c004835d056a0aec66240378e360c5a019c009081a234a015d5b31fe5007600481be803700245434011801223e2007c1ad001300dc00d800918a200fc54f8ac90022003c03580390066105c050801d10aa1e0487394892b7e00dc0048a9f18a2028401f802b09421b4422593b4806710440198039806e006c0048c51007e2a7c3328ac9001e1c6c01587210072105c84483dd10aa281c218825d2a1e295c8cd83c2807300dc00d866500561c6c39080091592003c24989e714ee215200dc03700720054008800f0e3600ac035896f0096065c04f91252ae2019400d87090e1a198402490ab15ce0eac0228761035e0f0c7fa85b90086499c04580690495006e01c804b0036031c00a81ed002101a66a68010803701ac0088039002a25bc373804b003644940cb802b013e104c01b871b0dca1b44aaf834121aa281c03881f906e6147a00dc039002a01ac008896f0096065c015809f224a) (ReplayFast.packedGroup 6 0x16c2032c00500c906fe0028bec818b001406241bd800a08220ddc005083506e60028844836f001480141b5800a25ba0d9c0052b3906c600289ea835f001457d41ad800a2be20d5c005125506a60028b02834f001457f41a5800a2b2a0d1c00516110686002898e832b00144cb4191800a260a0c7c005159d063600283c8831300147f94187800a2a620c2c0051535060e002897882ff00144f94173800a27ba091c005138d0286002895680df0014587404f800a2c2a003c0e3019215ec38586dd02e607a400381f903ee013c2a681b11121013e002939102e6038c064857b0e161b8c0f480070a1607e418c86eb219e025c30280a100de168c584400781c615ec00384c90bba287c27a400781c603242bd870b000e1bac0f74007800a02e42bd8097005e013c003954101e62bea003c005005e15ec04b84150246001c07981a2809f0014027417381c615ec06490cf0e161bac3718051271e493a071c57b01c615ec31c85b702e503ee0028471083a03ea050c005010e028419e8472819315ecafe86f70af604dc064417d800a0f0a0bdc61d02f61814026417b82ee1b1c2984177809a17d430085fb0c0e05d48d98057033a2e420bad1b30039023e2ca808f20ed053608e814c8247001409140b38052069414680b2827f13e405c413b800a3fea06fca910039032e0a68705001102e605c80f3163207744ce9397162d02e60028af280271c043818012816f1374065403f807e007200ac28900ad004e05b801309b6005203ac1110022015a038c011040500d60028071077e001405c807500e2037c4e980351565037e03880750172212c03880b9039e2f7a05cc0f3000a2ad2051c58703dd01d638d902700e2003c051929b00ea037c996887480eb0014038840f027602e45588a29020604fc0ee8075150904fe4ba8075863e01d2081c0051fe902e6002813b08122ac2051c1291452003c06f932501464f2c61740a38bd205740984073800a0f02038c00f02962afa01ac1d11305008e002807101fe0afc163801d0b1e164483c8023016a1c1c01a813f02062bac26e808b024e01cc05190fd0171040e2c7859100461c1c38d810302762c82081c13f003a41e405a8103162227fc26e81cf011609c44cf410383ba075c276895a80e30074289851b02064984035c07100d60002015c005005505ce09b854a82e317cc30380a48207147416382bf016900160c88004801300240814061801201820a9c00902a505be004824682db00240db4169801228c20b3c00905a10596004835482c700241fa416180120f820afc0090485057600482f681c30024070415b8012365a041c00901050566004912882ab002417c414f80120a5a0a6c0091185051600483ee8283002414f413f801205c209ec0090fcd04ee0048436826f0024ad34133801223ca011c00900450496004842e82430024602411d8012234a08dc0091f51046600484f2822f002416a41158012438a088c0090585043e0048cde821b00248c540fd8012571a078c009270103ae00489aa81d30024a8540e780122cca06ec009295d0366004939c81af002478f40d380124a82068c0090e39033e0048840819b002460340cb801234b2063c0091a5102fe0048f76816f00247d940b580123c82057c0091c8d02a60048e3c814f002461540a5801206ca050c00907f1027e0048f7a81370024601409980123de2049c00919f5022e0048c4c810f00241fd407f80120fca03bc009188501d60048f0e80e700246b3401580123ee2009c00918f100160098009000a0052038c00900e22ba46954071858e08f2035cf37057634fa033c00912ce008a032c54325e204ea02bc0090499013600491ee809700241c0404980123022018c6ab0d9100be1cb9407128900b600481ad036617bc87c400b8012035a001c7270739000600580f30012002c001802f000224ac3bc87ab1f850006004802f0016103c0008fc10092433c37480f9018a3612005c0091142004c00480011f822284005802d1f4a1d6c3bd402d80121204793400b800600bc495400380123c9c005800900063c9c0008fc100a2544c6658c748017043c6c24003801234bc08d8fb680030024016800100063edc005801d0d9600bc385870d1556098463a8a791a5e53e408b8fae805b00240058e9f1e4e00b40188c751fde01ac004804b00063a7c793802d001600c463a8fef08ee0004365802f17ce2fa4026805180120ac2026c0ab06062e2c570818f2a621c3430b93848097002474f802d00063edc0058d850096028c69740318006000400e86cb15561c2a016c0091e4e000c2a440018012000c7db8d2f02360024000802d1d3d00060048d2f00163c9c173832f0fa21f3c3c187950a520004a36402d8012005400186cb056201443854003801200b40018c751e4e002c017811f009a00c447488ed03ae07744678137119900c6004800b0006015c63a8f27023e00c202bc00918ea3c9c08f802f1efa05d446694c712890136004800318ea3c9c08f802d005e01347be8175082a2332026c009000631d4793811f005a002c017804d11d2105446681cf081e233a026c009000631d4793811f001600c600e826b04ba3eec74f82e728820ae48268faf0f9a011c3338a73065d00b6004800318ea3c9c005802f0026047c4508fc3093e128c03f80931d22)) (q (ReplayFast.packedGroup 6 0x4c892960b032e029430d920f02fa008402290ed18262712010c19709d6014c052861b00264494007871b0cb6040c0be8083000a491c2f1920f00d212fc05c92432c1617bc813862d024a010c38c80c1138a1ab43ac85cd09aa1a4c13b8061013210240d1400b80920d140054013832e029430d81a30e36003c0098131007a1c64096802100da42cc0cb84eb00a6018c01680d880430014098819709d609a4058401381ca003c0cb84eb0e36196c0308059002642cc0be80b0802701a40cb84eb014a186c00784d7097e1c6c32d80430026014490789c500a6008403180d923021c22009c0530812004a02cc061032e029430d800f00d2135c25f84eb00a60074382805880c3065c052861b001e00f409380c080b3028c1b3801280a71cfc08e40338bc202e2016c073011a05f2011c19d010d007e0f4861d0022057a00bc061022d003602c809f01f5002600f80090002005c016803301720034029811d001651fc0118707016e031a029c00904a500ce00f81310b1e007a016c175001300240aa8056801b04c400f40098066007c004800d0b1e00b42c880b9023a012483c8012801b04ac551870e801300cc00f8705001205dc0064033acf2007e0178033023e007c01740338232022c04d8017056e0a9400080a700ee0d14016c5250e061c1401640318b0602e2016c583012e053405c401f8226024a00bc08b057e026a006c12b0176198c0184005801e1c6c0198005002e03449074005803e01d4016800f001a1c6c002805300e20272002c033001e003401e80050e360b940c4401f800a00cc03c806300ea003c006803d026e0454074861b0032007c09a8139225a425c2a890ed02b207840968303031500ce03a802d001e003401e80050e36060401980630c5602bc06b87590eb6015405285ef062a025422f9469051a05040f28162812b00340078179000a00cc031802d015e035c3ac81810c561c6c01e8055014a17bc2e68315029601d40a18107018202545bf8a1b05120b340d9409581be2742019c00f029600cc016808381b2068a03cc033005a0364002810102d2068c30d8115080a063a02cc0bf133d00d6147828b018900ce0b881370066065c31692ad000a003c006803d0e3601d4060810700a627040a181392482039c04a813d021a06d2019c0050ed600b4007800d007a1c6c01a805307b6029430d8075020e050c896855100662f944188164806b003c00680f5000a04b42c792b70afe03bc3b5802d007a05c438d813700ea0164101888910621c240e28645036a06fc374811b025e568431585ef0c3644b403c8143030202cc2e68e4b038606dc0f296750069016603a80f5000a04b42c780ef0ed600b4007800d007a05c438d8137003a057435586f90d8a016403c80830286060430f80b30bde0a240dc81bf021212da02cc6f90ed600f42a8825b00b2270c52f931681eb001409d40ef800a00ca016c00d02b60632006c00d00e601d40168065001e5624859807080db0074a108056805b003403280050e36003c03681430292052c03a80ab005a28bc3de402d80ca003c0a1814900ea196402f80e701de04540ce85ed005a09240cf815881df04844a8955480db0634006401b80ca1c6c491806c801b0034032800f00ea006c03840e782820b4c00e40719716039a00dc075001a0fac0778071003503be08a861b001a01d40328005034602c422d95b906c902c603181b501b100360068065016201740f29433020102c603280750156003438d800f0c3e0402006c00d0e36027606880d70345003628f802f00ca003c0068019204e027406d80ef01d2044405880cc81df035ca6381a2813b019402e8399013a00bc0f2851e813b019402e839902b2035c00c800d000a1c6c25481bb013a02be9cb81a2813b0e640818c631e223a2c11f81e7037901b62c391f480cb04a4032400589d6001430b81e30e36003c01e83db00a6027403640a3815e121c70b409d83c644e42c8809c80db04b431c85dd01390016275819b081e0014184802f0da2001c07a40658da200ba002c71b09d606ac0cc800d014605bc300819d0c2e181c207819b03c6003c512802f00ae189c0b386d1060614e4077889d003a06b440e87690bba18d4363806501720464036847b000906b62dc87050c71031607f81b701ae0e6406281bb03e905be00888310022078c30b86670c2605ba0d5c19d0336003c099801106f608041d780508343179c031419f870e01ca065c1a1033d02fe43881ac813f18bc0ee81c8813302fc04c84d9013d004e00980ca834306840e781dd05d1068635d80fb133d067e35d81c8801313e400480b881f7256c0eb81a081cb163c05c4041a0860102040c0810171038e2ee80b8805f00bc0d580e5128d0326147828d0ff9001e00380c90039001e30b857b0192038ca27819f000e103c07d90b700a63d2402840fb833e001c207857b0192038ca2793b503c645ac04b90790172103c071857b219e045407d419f83d6038c064819f03dd07ae00380e3019215ec05dc70b15460142003c1eb005e001c07180c90af61c2c36e86eb00a202ec5e382990992078c1b441eb8af604b2003c40f000d001600284f083cf00144c341c7800a071a0f2c00506e5078e00284148397001420f41c9800a10a2080c0050201071600287fa828b00140a241c3800a) (q (ReplayFast.packedGroup 6 0x77c004800b00024e5c0e980071415002e003804f000207549cb8172801300048fc800783c600b400081e300e6103c001817e800b077c000400383b200060038013000206249cb8b3103ae2832000c0010012015c0078005015e000c005805b01aa186c895817d02ca476404281508017002400e86b9000e014c05780030015002600880010012001c05780130006101400b801902fa040c078800c8023035430d81a28013005c008800700a602bc00186b9232e0024005c04f0e5a101400994dd108e21343f18815001602840c881932169002e00b80130ba607442aa81b10dde010a004c171001e008c09c8034800300240038001002e014c0058116800302bc38d801300021c14002803f00f60f6c052861b0fb9000600b80af002600140428083081a032c00087010382007c00b91c68007000c00a8005001e085c1dd80750292050c13b802f01461c0c03040158006001c00a801b28a600e200dc0070006018c0b89472802b003c003805300061c6c002817128e6006c00a8063004201ec01e80290272033a010c02f02ba517a00dc00302e251cc0098007009e003c38d801b00ca028c04f87a50fb205ca00dc00503f2004438d898100361c9438f890b006e018c0a94007814e1c6c002800f09d600bc019838480071c6c00980030246001400780250306009c053800709d600cc01083da804f07440c24025a72e061a001c04700561c8c38d8013006200140138051003a017c0708003015202c40538053009e1bbc4078801003601940619161038e4e5c0d3401b801e01d403d826904be0f6c0124003805e02cc05f82690156006c001402782e2003c00287230e361b043629427004e00bc01980b300ea00f41ed804104d2097c012c025019900c601d8773009e00c435d804880631c140218563006100ee00b87230e3605ac0228b6100a600ec332824e809310340004043818e0012015c043002600aa021c0a7000e185cafe80bb0ed601bc02180d4808f005c0d74043802e06bc3a481a880071c8c001402781ae009a01cc017028a018c0054031802e012c01c919700d5005e018801702f6055a001c0030171008e01180b8804f009c05c40418796048201ac0e90171006e1e58c5c802f005c00d86c701f9005e00b801d00a2187402686050336067405e8ab6802f025c3828053002e0122018c04d0336187408a814f026500869a7803d00e1007e01c802109b2034a00dc01f00ee006c00f8093003e023402080310e0a024400c804300ae02ac05b805d0069010e029810a8063007c048808d0032010c01882ff006900c600c801f0082014c04680310039010e00c80568083007c058403584ea0012018c7050215007e00d86630a4a148c0b6809a8037006400e400381d60a3404e845b000500663338047003e148c50f80870082007c0f480470cce13148c280190a4600c450f803501a2003c04080550146024c00d403580861b04020801f232e461433380470a4601f42628a1f011e07a40688115014a02042fd8197006a019202ac079010208640644041803e461433380470a46010c03e84c500821c1431d4043943e0154028804303d2011c33384c5003e461400c852300b2196403c805d010e02c406440598086019200cc019028e11fa02ac043003e461433380470a4601f40188a1f00aa006403c8087012a01dc049800f0037033403281970035015600f918503d20342021c01f230a199c0238523143e07a404080d0806b014c02e80b9188a06dc0d0805900fd00ce03d802e803f007c018800f2256022c33380470132007c00c803100661b1c0288107167a025c0668069233202b400dc01b016900ce2ce86c7143e014459e8097003e006401880470cce07a407480cd00ca01a405c805504da01ec12f8089062200d406281a129fe0c140334031808e199c0f484c500da1b1c01983db08fe4aac0a18099006208e2019c1e9143e01b40218667008e00cc06093970131030601880870181035e22d80b881ab045405c406780a6019c06a83cd01ad01fe03f810e81af362c69b40d59aea3c340828d1880ff01fc1e883cf079a3b3a02fc1f9003900ce01985db0131016e14380b880b34bdc00c805f00b60d0402c942c8193025409f827500fa4612063c083005d030603c8094817f0b2c136870a8177185c071863880ff01fc05cc0bb031e02e4079818e8177262c05d81e315c902ee4c5862f0176077c0e59565034902ee009939713c2078c57281d70175028e051806481774e5c0d24009881a002205cc1dd15c902de07f80f6816b03fc07c402f826200ba059c12d005d02c6072802e8107020c01740ad8b1200ba054c57f005d029e2c8802e810b0214017407b80f600ba051c0db005d027e06a802e8027004c017409d87d6032202ac5fb00a9019e0298066804f03740764025804a009a04dc4d70979026626b84c2812b13f405c40938af202e2048c4e70171023627480b8811712d405c40878d3202e2041c091017101f62ec80b880f3133405c40778b1602e203ac08d005d01ce0e981cd032901c6095802e80db461483c81e927310186028865900c901661c1945a8097058405682bb054633ba022c05300910086022802107e233fa022c0c701520adc05a404380fa012a016c0f30329008615d82c11c19002e029800a8027003c38d865b000a) (ReplayFast.packedGroup 1 0x200140ed800b0006001600380050329001e00280092aca068a002c005000e269c0049565000e2cc2005c007009d0026004800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34190 : (runProg 6 (evenMask 217) (s34190,get4 s34190 0) p34190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h58 h62 h70 h78 h88 h90 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u122 := (R u58 Z2946 58)
  have u57 := (R u62 (R u58 (R u26 Z2953 26) 58) 62)
  have u60 := (R u62 (R u58 (R u26 Z2959 26) 58) 62)
  have u50 := (R u62 (R u58 (R u26 Z2964 26) 58) 62)
  have u42 := (R u62 (R u58 (R u26 Z2965 26) 58) 62)
  have good : Claims4 f s34190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R (R Z5289 u60 60) u124 124),Z932,Z932⟩,⟨(R u26 Z1520 26),(R Z6721 u70 70),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2324 109),Z7420,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z177,Z4314,Z177,Z177⟩,⟨Z1064,Z5525,Z1064,Z1064⟩,⟨(R u16 Z1633 16),Z6862,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2616 113),Z7514,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z4814,Z354,Z354⟩,⟨Z1187,Z5769,Z1187,Z1187⟩,⟨Z1890,(R (R Z6976 u70 70) u88 88),Z1890,Z1890⟩,⟨(R u120 Z2877 120),(R Z7634 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z606,Z4978,Z606,Z606⟩,⟨Z1389,Z6308,Z1389,Z1389⟩,⟨Z2086,Z7139,Z2086,Z2086⟩,⟨Z3320,Z7740,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z972,Z5335,Z972,Z972⟩,⟨Z1576,Z6779,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7438,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z194,(R (R Z4544 u60 60) u124 124),Z194,Z194⟩,⟨Z1096,(R (R (R Z5574 u42 42) u60 60) u124 124),Z1096,Z1096⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z6897 u70 70),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u49 Z2688 49),Z7536,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z371 16),Z4858,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1207,(R (R (R Z5825 u42 42) u60 60) u124 124),Z1207,Z1207⟩,⟨Z1972,(R Z6996 u70 70),Z1972,Z1972⟩,⟨(R u107 Z3042 107),(R Z7653 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5033 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1411,Z6366,Z1411,Z1411⟩,⟨Z2203,Z7198,Z2203,Z2203⟩,⟨Z3388,Z7765,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z996,Z5385,Z996,Z996⟩,⟨Z1592,(R Z6806 u88 88),Z1592,Z1592⟩,⟨(R u49 Z2495 49),Z7456,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4740,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1112,(R (R Z5699 u60 60) u124 124),Z1112,Z1112⟩,⟨Z1780,(R Z6938 u70 70),Z1780,Z1780⟩,⟨(R u120 Z2764 120),(R Z7573 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z459,(R (R Z4886 u60 60) u124 124),Z459,Z459⟩,⟨(R Z1301 u90 90),(R Z5984 u88 88),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2026,(R Z7026 u70 70),Z2026,Z2026⟩,⟨(R u62 (R u58 Z3176 58) 62),(R Z7681 u88 88),(R u62 (R u58 Z3176 58) 62),(R u62 (R u58 Z3176 58) 62)⟩⟩,⟨⟨Z767,(R (R Z5219 u60 60) u124 124),Z767,Z767⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6476 u88 88),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2234 107),Z7242,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3506,Z7791,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,(R (R Z5461 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1614,Z6839,Z1614,Z1614⟩,⟨(R u113 Z2552 113),Z7490,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z335,Z4783,Z335,Z335⟩,⟨Z1152,Z5737,Z1152,Z1152⟩,⟨Z1867,(R Z6958 u70 70),Z1867,Z1867⟩,⟨(R u120 Z2818 120),Z7599,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4932,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u58 (R u26 Z1322 26) 58),(R Z6064 u70 70),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨Z2058,Z7097,Z2058,Z2058⟩,⟨Z3258,Z7704,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5262 u42 42),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1496,Z6568,Z1496,Z1496⟩,⟨(R u107 Z2277 107),Z7400,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3585,Z7836,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,Z5297,Z941,Z941⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z6726 u70 70),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2328 109),(R Z7425 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z181,Z4338,Z181,Z181⟩,⟨Z1071,Z5532,Z1071,Z1071⟩,⟨(R u16 Z1642 16),Z6870,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R (R (R Z2649 u50 50) u56 56) u60 60),Z7522,(R (R (R Z2649 u50 50) u56 56) u60 60),(R (R (R Z2649 u50 50) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4823 u60 60) u124 124),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1191,(R (R (R Z5776 u42 42) u60 60) u124 124),Z1191,Z1191⟩,⟨(R u109 Z1925 109),(R (R Z6981 u70 70) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7639 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z613 u80 80),Z5007,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1394,Z6326,Z1394,Z1394⟩,⟨(R u120 Z2091 120),Z7144,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z3352,Z7745,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,(R (R Z5360 u60 60) u124 124),Z983,Z983⟩,⟨Z1580,Z6783,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7443,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4640 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1100,Z5653,Z1100,Z1100⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6904 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2713 113),Z7552,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4863,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1218,(R Z5838 u42 42),Z1218,Z1218⟩,⟨Z1986,(R Z7002 u70 70),Z1986,Z1986⟩,⟨Z3105,(R Z7657 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z703 78),Z5050,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1415 26),Z6406,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2212 43),(R Z7215 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3462,Z7775,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3874,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1000,(R Z5391 u42 42),Z1000,Z1000⟩,⟨Z1602,Z6817,Z1602,Z1602⟩,⟨(R u113 Z2508 113),Z7464,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z310,Z4744,Z310,Z310⟩,⟨Z1126,Z5710,Z1126,Z1126⟩,⟨(R u107 Z1815 107),(R Z6942 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2785 u126 126),Z7580,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4897,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1306,Z6008,Z1306,Z1306⟩,⟨Z2038,(R Z7033 u70 70),Z2038,Z2038⟩,⟨Z3232,Z7688,Z3232,Z3232⟩⟩,⟨⟨(R Z775 u80 80),Z5227,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6496,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2239 107),Z7250,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3524,Z7798,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z4062,Z158,Z158⟩,⟨Z1029,(R Z5475 u42 42),Z1029,Z1029⟩,⟨Z1618,Z6843,Z1618,Z1618⟩,⟨(R Z2574 u122 122),Z7496,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z342,Z4789,Z342,Z342⟩,⟨Z1156,(R (R Z5751 u60 60) u124 124),Z1156,Z1156⟩,⟨Z1876,(R Z6962 u70 70),Z1876,Z1876⟩,⟨(R u120 Z2822 120),Z7604,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4947,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u58 (R u26 Z1326 26) 58),Z6134,(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨Z2067,(R Z7110 u88 88),Z2067,Z2067⟩,⟨Z3263,Z7720,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5268,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1501,Z6588,Z1501,Z1501⟩,⟨(R u45 Z2311 45),Z7406,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3595,Z7850,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,Z5306,Z959,Z959⟩,⟨(R u78 Z1548 78),Z6739,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7429 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z186,Z4374,Z186,Z186⟩,⟨Z1082,Z5537,Z1082,Z1082⟩,⟨Z1647,(R Z6886 u70 70),Z1647,Z1647⟩,⟨(R u120 Z2660 120),Z7526,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,Z4842,Z363,Z363⟩,⟨(R Z1196 u88 88),Z5791,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1939,(R Z6986 u70 70),Z1939,Z1939⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7644 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z618,Z5014,Z618,Z618⟩,⟨Z1399,Z6334,Z1399,Z1399⟩,⟨(R u120 Z2095 120),Z7188,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3359,Z7751,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z5372,Z988,Z988⟩,⟨Z1584,Z6789,Z1584,Z1584⟩,⟨(R u16 Z2455 16),Z7447,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4684 u42 42) u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1104,(R Z5666 u42 42),Z1104,Z1104⟩,⟨(R (R Z1755 u42 42) u50 50),(R Z6913 u70 70),(R (R Z1755 u42 42) u50 50),(R (R Z1755 u42 42) u50 50)⟩,⟨(R u113 Z2720 113),Z7560,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4869,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1225 u56 56),(R (R (R Z5854 u42 42) u60 60) u124 124),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z1993 u70 70),(R Z7006 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u109 Z3143 109),(R Z7669 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5198,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1425 26),Z6426,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2224 43),Z7226,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3489,Z7779,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1004,(R (R (R Z5405 u42 42) u60 60) u124 124),Z1004,Z1004⟩,⟨Z1606,(R Z6823 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z7474,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z324,Z4769,Z324,Z324⟩,⟨(R (R Z1142 u70 70) u88 88),Z5716,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u107 Z1828 107),(R (R Z6947 u70 70) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2807,Z7588,Z2807,Z2807⟩⟩,⟨⟨(R Z509 u90 90),Z4923,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1312 26),(R Z6042 u70 70),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2047,(R Z7070 u88 88),Z2047,Z2047⟩,⟨Z3237,Z7692,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z784 16),Z5247,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1471,Z6516,Z1471,Z1471⟩,⟨(R u43 Z2247 43),Z7261,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3547,Z7811,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4109 u60 60) u124 124),Z162,Z162⟩,⟨(R Z1036 u88 88),(R (R Z5485 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1622,Z6850,Z1622,Z1622⟩,⟨(R u49 Z2588 49),(R Z7502 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z346,Z4798,Z346,Z346⟩,⟨Z1160,Z5756,Z1160,Z1160⟩,⟨Z1882,(R Z6966 u70 70),Z1882,Z1882⟩,⟨Z2833,Z7617,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4963 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1365,Z6218,Z1365,Z1365⟩,⟨Z2077,Z7119,Z2077,Z2077⟩,⟨(R u62 Z3280 62),Z7729,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z883,Z5272,Z883,Z883⟩,⟨Z1510,Z6600,Z1510,Z1510⟩,⟨(R u109 Z2315 109),Z7412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z5328,Z968,Z968⟩,⟨Z1572,(R Z6752 u88 88),Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z7434,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z190,(R (R Z4412 u60 60) u124 124),Z190,Z190⟩,⟨Z1091,(R Z5545 u42 42),Z1091,Z1091⟩,⟨Z1664,(R Z6891 u70 70),Z1664,Z1664⟩,⟨(R u120 Z2673 120),Z7532,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 Z367 16),Z4851,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1202,(R (R Z5808 u60 60) u124 124),Z1202,Z1202⟩,⟨Z1956,(R Z6991 u70 70),Z1956,Z1956⟩,⟨Z2999,(R Z7648 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5023 u42 42),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1407,Z6348,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7192,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3378,Z7758,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,Z5377,Z992,Z992⟩,⟨Z1588,Z6797,Z1588,Z1588⟩,⟨(R Z2483 u80 80),Z7452,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z269 u14 14),Z4734,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1108,Z5675,Z1108,Z1108⟩,⟨Z1775,(R (R Z6934 u70 70) u88 88),Z1775,Z1775⟩,⟨Z2734,(R Z7569 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1255 26),Z5970,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2006,(R Z7018 u70 70),Z2006,Z2006⟩,⟨(R u109 Z3151 109),(R Z7675 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z724,Z5203,Z724,Z724⟩,⟨Z1445,Z6446,Z1445,Z1445⟩,⟨(R u107 Z2229 107),(R Z7237 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3498,Z7786,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,Z5423,Z1008,Z1008⟩,⟨Z1610,Z6830,Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z7482,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z4776,Z331,Z331⟩,⟨Z1148,Z5727,Z1148,Z1148⟩,⟨Z1849,(R Z6952 u70 70),Z1849,Z1849⟩,⟨(R Z2812 u56 56),Z7593,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4928,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u58 (R u26 Z1316 26) 58),(R (R Z6054 u70 70) u88 88),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨Z2051,Z7078,Z2051,Z2051⟩,⟨Z3244,Z7698,Z3244,Z3244⟩⟩,⟨⟨(R u16 Z794 16),Z5257,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1489,Z6540,Z1489,Z1489⟩,⟨(R u107 Z2270 107),Z7277,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3574,Z7826,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4242 u60 60) u124 124),Z172,Z172⟩,⟨(R Z1041 u88 88),(R (R Z5507 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1627,Z6855,Z1627,Z1627⟩,⟨(R u113 Z2605 113),(R Z7508 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z350,Z4804,Z350,Z350⟩,⟨Z1166,Z5763,Z1166,Z1166⟩,⟨Z1886,(R (R Z6972 u70 70) u88 88),Z1886,Z1886⟩,⟨(R u120 Z2869 120),Z7624,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z593,Z4969,Z593,Z593⟩,⟨Z1383,Z6300,Z1383,Z1383⟩,⟨(R u120 Z2081 120),Z7132,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z3310 120),Z7735,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z922,Z5278,Z922,Z922⟩,⟨Z1516,(R Z6716 u70 70),Z1516,Z1516⟩,⟨(R u109 Z2320 109),Z7416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z933 u90 90),Z5291,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1524 26),(R Z6722 u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2325 109),Z7422,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z178,Z4322,Z178,Z178⟩,⟨Z1065,(R Z5526 u42 42),Z1065,Z1065⟩,⟨Z1634,Z6863,Z1634,Z1634⟩,⟨(R u113 Z2617 113),Z7517,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4816,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1188,(R (R Z5771 u60 60) u124 124),Z1188,Z1188⟩,⟨(R u45 Z1892 45),(R (R Z6977 u70 70) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2878 120),(R Z7635 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z607,Z4992,Z607,Z607⟩,⟨Z1390,Z6310,Z1390,Z1390⟩,⟨(R u120 Z2087 120),Z7140,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3322,Z7741,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R (R Z5337 u60 60) u124 124),Z979,Z979⟩,⟨Z1577,Z6780,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7439,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4578 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1097,(R (R Z5578 u60 60) u124 124),Z1097,Z1097⟩,⟨(R (R Z1677 u80 80) u88 88),(R Z6898 u70 70),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u49 Z2694 49),Z7538,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z372,Z4859,Z372,Z372⟩,⟨Z1209,(R (R Z5829 u60 60) u124 124),Z1209,Z1209⟩,⟨Z1975,(R Z6997 u70 70),Z1975,Z1975⟩,⟨(R u107 Z3044 107),(R Z7654 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5039 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1412,Z6400,Z1412,Z1412⟩,⟨(R Z2204 u122 122),Z7201,(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z3434,Z7767,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,(R (R Z5387 u60 60) u124 124),Z997,Z997⟩,⟨Z1599,Z6809,Z1599,Z1599⟩,⟨(R (R (R u49 Z2505 49) u50 50) u57 57),Z7457,(R (R (R u49 Z2505 49) u50 50) u57 57),(R (R (R u49 Z2505 49) u50 50) u57 57)⟩⟩,⟨⟨Z300,Z4741,Z300,Z300⟩,⟨Z1113,Z5701,Z1113,Z1113⟩,⟨Z1781,(R Z6939 u70 70),Z1781,Z1781⟩,⟨(R u120 Z2772 120),(R Z7574 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4888,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1302 u90 90),Z5994,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2029,(R Z7027 u70 70),Z2029,Z2029⟩,⟨(R u62 Z3182 62),(R Z7682 u88 88),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z772 u80 80),Z5223,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z6490 u88 88),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2235 107),Z7244,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3517,Z7793,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4038 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R (R Z5470 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1615,Z6840,Z1615,Z1615⟩,⟨(R u113 Z2554 113),Z7491,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z336,Z4785,Z336,Z336⟩,⟨Z1153,(R (R (R Z5740 u42 42) u60 60) u124 124),Z1153,Z1153⟩,⟨Z1870,(R (R Z6959 u70 70) u88 88),Z1870,Z1870⟩,⟨(R u120 Z2819 120),Z7600,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4934 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u58 (R u26 Z1323 26) 58),(R Z6066 u70 70),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨Z2060,Z7098,Z2060,Z2060⟩,⟨Z3260,Z7709,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5263,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1497,Z6574,Z1497,Z1497⟩,⟨(R Z2294 u124 124),Z7401,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3589,Z7839,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R Z5298 u42 42),Z954,Z954⟩,⟨(R u62 Z1534 62),(R Z6727 u70 70),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨Z2329,(R Z7426 u88 88),Z2329,Z2329⟩⟩,⟨⟨Z182,(R (R Z4358 u60 60) u124 124),Z182,Z182⟩,⟨Z1072,Z5534,Z1072,Z1072⟩,⟨Z1643,Z6871,Z1643,Z1643⟩,⟨(R (R (R Z2650 u50 50) u56 56) u60 60),Z7523,(R (R (R Z2650 u50 50) u56 56) u60 60),(R (R (R Z2650 u50 50) u56 56) u60 60)⟩⟩,⟨⟨Z359,Z4825,Z359,Z359⟩,⟨Z1192,(R (R Z5780 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u109 Z1930 109),(R Z6982 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7640 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5009 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1395,Z6328,Z1395,Z1395⟩,⟨(R u120 Z2092 120),Z7151,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3353,Z7747,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z984,Z5362,Z984,Z984⟩,⟨Z1581,Z6784,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7444,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4664 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,Z5658,Z1101,Z1101⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6905 u70 70) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2714 113),Z7554,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4865 u60 60) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1222,(R (R (R Z5840 u42 42) u60 60) u124 124),Z1222,Z1222⟩,⟨Z1990,(R Z7003 u70 70),Z1990,Z1990⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7659 u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z5055 u60 60) u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1416 26),Z6410,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2213 43),Z7216,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3464,Z7776,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1001,(R (R Z5394 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1603,(R Z6819 u88 88),Z1603,Z1603⟩,⟨(R u113 Z2509 113),Z7465,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z4746,Z320,Z320⟩,⟨Z1128,(R Z5711 u42 42),Z1128,Z1128⟩,⟨(R u107 Z1818 107),(R Z6943 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2787,Z7583,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4902 u60 60) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1308 26),Z6010,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2043,(R Z7035 u70 70),Z2043,Z2043⟩,⟨Z3234,Z7689,Z3234,Z3234⟩⟩,⟨⟨Z776,Z5230,Z776,Z776⟩,⟨Z1466,Z6506,Z1466,Z1466⟩,⟨(R u107 Z2240 107),Z7251,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3525,Z7802,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z4064,Z159,Z159⟩,⟨Z1030,Z5476,Z1030,Z1030⟩,⟨Z1619,Z6844,Z1619,Z1619⟩,⟨Z2575,Z7497,Z2575,Z2575⟩⟩,⟨⟨Z343,Z4791,Z343,Z343⟩,⟨Z1157,Z5753,Z1157,Z1157⟩,⟨Z1878,(R Z6963 u70 70),Z1878,Z1878⟩,⟨(R u120 Z2823 120),Z7608,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z559,(R (R Z4949 u60 60) u124 124),Z559,Z559⟩,⟨(R u58 (R u26 Z1327 26) 58),Z6182,(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R Z2072 u56 56),(R Z7112 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3264,Z7722,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5269,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,Z6597,Z1503,Z1503⟩,⟨(R u45 Z2312 45),Z7407,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R (R Z5311 u60 60) u124 124),Z960,Z960⟩,⟨(R u78 Z1553 78),Z6742,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2356 109),(R Z7430 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z187,Z4376,Z187,Z187⟩,⟨Z1083,(R (R Z5539 u60 60) u124 124),Z1083,Z1083⟩,⟨Z1652,(R Z6887 u70 70),Z1652,Z1652⟩,⟨(R u120 Z2661 120),Z7528,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z364 16),Z4844,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1197 u88 88),(R (R Z5793 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,(R Z6987 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R Z7645 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5015 u42 42),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1400,Z6336,Z1400,Z1400⟩,⟨Z2097,Z7189,Z2097,Z2097⟩,⟨Z3372,Z7753,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5373,Z989,Z989⟩,⟨Z1585,Z6792,Z1585,Z1585⟩,⟨Z2456,Z7448,Z2456,Z2456⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4698 u60 60) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1105,Z5667,Z1105,Z1105⟩,⟨(R (R Z1756 u42 42) u50 50),(R Z6916 u70 70),(R (R Z1756 u42 42) u50 50),(R (R Z1756 u42 42) u50 50)⟩,⟨(R u113 Z2725 113),Z7563,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4871,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1226 u56 56),(R (R (R Z5861 u42 42) u60 60) u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z1994 u70 70),(R Z7008 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u109 Z3145 109),(R Z7672 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z5199,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1427 26),Z6430,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2226 107),(R Z7227 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3491,Z7781,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R (R Z5409 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1607,(R Z6824 u88 88),Z1607,Z1607⟩,⟨(R u113 Z2515 113),Z7476,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z4773,Z328,Z328⟩,⟨(R (R Z1144 u70 70) u88 88),Z5720,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u107 Z1830 107),(R Z6948 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2809 u56 56),Z7589,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4925,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1313 26),(R Z6044 u70 70),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2048,Z7071,Z2048,Z2048⟩,⟨Z3238,Z7693,Z3238,Z3238⟩⟩,⟨⟨(R u16 Z785 16),Z5248,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1477,Z6518,Z1477,Z1477⟩,⟨(R u43 Z2249 43),Z7264,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3550,Z7814,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4110 u60 60) u124 124),Z164,Z164⟩,⟨(R Z1037 u88 88),Z5489,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1623,Z6851,Z1623,Z1623⟩,⟨(R u113 Z2602 113),(R Z7503 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z4799,Z347,Z347⟩,⟨Z1161,(R (R Z5758 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1883,(R Z6967 u70 70),Z1883,Z1883⟩,⟨Z2839,Z7618,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z577 16),Z4965,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1371,Z6232,Z1371,Z1371⟩,⟨(R u120 Z2078 120),Z7125,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z3298 120),Z7731,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z5274 u60 60) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1513,Z6628,Z1513,Z1513⟩,⟨(R u109 Z2316 109),Z7413,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5329,Z969,Z969⟩,⟨Z1573,Z6758,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7435,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z191,(R (R Z4502 u60 60) u124 124),Z191,Z191⟩,⟨Z1093,Z5546,Z1093,Z1093⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z6892 u70 70),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R Z2678 u124 124),Z7533,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z368 16),Z4852,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1203,Z5810,Z1203,Z1203⟩,⟨Z1959,(R Z6992 u70 70),Z1959,Z1959⟩,⟨(R u43 Z3018 43),(R Z7649 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5024,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1408,Z6350,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7193,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3380,Z7760,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R (R Z5379 u60 60) u124 124),Z993,Z993⟩,⟨Z1589,Z6800,Z1589,Z1589⟩,⟨(R Z2484 u80 80),Z7453,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z270,Z4735,Z270,Z270⟩,⟨Z1109,Z5682,Z1109,Z1109⟩,⟨Z1776,(R Z6935 u70 70),Z1776,Z1776⟩,⟨(R u62 Z2754 62),(R Z7570 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4880 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,Z5972,Z1292,Z1292⟩,⟨Z2017,(R Z7021 u70 70),Z2017,Z2017⟩,⟨(R Z3153 u126 126),(R Z7677 u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z5205 u60 60) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1447,(R Z6454 u88 88),Z1447,Z1447⟩,⟨(R u107 Z2230 107),Z7238,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3500,Z7787,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,Z5424,Z1009,Z1009⟩,⟨Z1611,Z6831,Z1611,Z1611⟩,⟨(R u113 Z2521 113),Z7485,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z4777,Z332,Z332⟩,⟨Z1149,Z5731,Z1149,Z1149⟩,⟨Z1850,(R Z6954 u70 70),Z1850,Z1850⟩,⟨(R u120 Z2815 120),Z7596,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4929,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u58 (R u26 Z1317 26) 58),(R (R Z6056 u70 70) u88 88),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨Z2053,Z7085,Z2053,Z2053⟩,⟨Z3246,Z7699,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z795 16),Z5258,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1490,Z6552,Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z7289,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3575,Z7829,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4244 u60 60) u124 124),Z173,Z173⟩,⟨Z1042,Z5521,Z1042,Z1042⟩,⟨(R u16 Z1628 16),Z6856,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2612 113),(R Z7511 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z351,Z4805,Z351,Z351⟩,⟨Z1167,(R (R Z5765 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1887,(R (R Z6973 u70 70) u88 88),Z1887,Z1887⟩,⟨(R u120 Z2871 120),Z7626,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z594,Z4971,Z594,Z594⟩,⟨Z1385,(R Z6302 u88 88),Z1385,Z1385⟩,⟨(R u120 Z2083 120),Z7133,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7736,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z925,Z5280,Z925,Z925⟩,⟨Z1517,(R Z6717 u70 70),Z1517,Z1517⟩,⟨(R u109 Z2321 109),Z7417,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z934 u90 90),Z5293,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z6723 u70 70),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 Z2326 109),(R Z7423 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z179,Z4326,Z179,Z179⟩,⟨Z1067,Z5527,Z1067,Z1067⟩,⟨(R u16 Z1637 16),Z6868,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2626,Z7519,Z2626,Z2626⟩⟩,⟨⟨Z356,Z4818,Z356,Z356⟩,⟨Z1189,Z5773,Z1189,Z1189⟩,⟨(R u109 Z1918 109),(R (R Z6978 u70 70) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2880 120),(R Z7637 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z611,Z4997,Z611,Z611⟩,⟨Z1391,Z6312,Z1391,Z1391⟩,⟨(R u120 Z2089 120),Z7141,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3328,Z7742,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z5339,Z980,Z980⟩,⟨Z1578,(R Z6781 u88 88),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7440,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4580 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,Z5580,Z1098,Z1098⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6900 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2708 113),Z7545,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z373 16),Z4860,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1213,Z5831,Z1213,Z1213⟩,⟨Z1981,(R Z6998 u70 70),Z1981,Z1981⟩,⟨(R u107 Z3045 107),(R Z7655 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5044 u42 42) u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1413,(R Z6402 u88 88),Z1413,Z1413⟩,⟨(R Z2205 u122 122),Z7204,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3437,Z7772,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z998,Z5389,Z998,Z998⟩,⟨Z1600,Z6812,Z1600,Z1600⟩,⟨(R u113 Z2506 113),Z7458,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z4742,Z308,Z308⟩,⟨Z1114,(R (R Z5706 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1782,(R Z6940 u70 70),Z1782,Z1782⟩,⟨(R u120 Z2773 120),(R Z7577 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z489,(R (R (R Z4891 u42 42) u60 60) u124 124),Z489,Z489⟩,⟨(R Z1304 u90 90),Z6002,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2032,(R Z7030 u70 70),Z2032,Z2032⟩,⟨Z3211,(R Z7684 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z773 u80 80),Z5224,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z6492 u88 88),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2237 107),Z7247,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3519,Z7795,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4039 u60 60) u124 124),Z139,Z139⟩,⟨Z1024,Z5473,Z1024,Z1024⟩,⟨Z1616,Z6841,Z1616,Z1616⟩,⟨(R u113 Z2555 113),Z7492,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z4787,Z340,Z340⟩,⟨Z1154,(R (R Z5744 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1873,(R Z6960 u70 70),Z1873,Z1873⟩,⟨(R u120 Z2820 120),Z7601,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4938,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1324 26),(R Z6100 u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2062,(R Z7108 u88 88),Z2062,Z2062⟩,⟨Z3261,Z7711,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5265 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1499,Z6582,Z1499,Z1499⟩,⟨(R u45 Z2301 45),Z7402,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3591,Z7845,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,(R (R (R Z5300 u42 42) u60 60) u124 124),Z957,Z957⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z6730 u70 70),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u45 Z2331 45),(R Z7427 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z184,(R (R Z4360 u60 60) u124 124),Z184,Z184⟩,⟨Z1076,Z5535,Z1076,Z1076⟩,⟨(R u16 Z1644 16),Z6880,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R (R Z2651 u50 50) u56 56),Z7524,(R (R Z2651 u50 50) u56 56),(R (R Z2651 u50 50) u56 56)⟩⟩,⟨⟨Z360,Z4839,Z360,Z360⟩,⟨Z1193,Z5782,Z1193,Z1193⟩,⟨(R u109 Z1931 109),(R Z6983 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7642 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z616 u80 80),Z5012,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1397,Z6330,Z1397,Z1397⟩,⟨Z2093,Z7157,Z2093,Z2093⟩,⟨Z3355,Z7748,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z5363,Z985,Z985⟩,⟨Z1582,Z6787,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7445,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4682 u42 42) u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,(R (R Z5660 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1731,(R Z6906 u70 70),Z1731,Z1731⟩,⟨(R u113 Z2718 113),Z7556,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4867,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1223 u56 56),(R (R Z5844 u60 60) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1991 u70 70),(R Z7004 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7663 u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z5194,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1419,Z6418,Z1419,Z1419⟩,⟨(R u43 Z2216 43),Z7217,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3465,Z7777,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,(R (R Z5400 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1604,(R Z6820 u88 88),Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z7467,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z321,(R (R Z4748 u60 60) u124 124),Z321,Z321⟩,⟨Z1130,Z5712,Z1130,Z1130⟩,⟨(R u107 Z1819 107),(R Z6945 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2801,Z7584,Z2801,Z2801⟩⟩,⟨⟨Z500,Z4921,Z500,Z500⟩,⟨(R u26 Z1309 26),Z6012,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2044,Z7044,Z2044,Z2044⟩,⟨Z3235,Z7690,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5232 u60 60) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1467,Z6510,Z1467,Z1467⟩,⟨(R u107 Z2241 107),Z7253,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3545,Z7803,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z160,Z4066,Z160,Z160⟩,⟨Z1031,Z5481,Z1031,Z1031⟩,⟨Z1620,Z6847,Z1620,Z1620⟩,⟨(R u49 Z2576 49),Z7500,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,Z4794,Z344,Z344⟩,⟨Z1158,Z5754,Z1158,Z1158⟩,⟨Z1879,(R Z6964 u70 70),Z1879,Z1879⟩,⟨Z2828,Z7611,Z2828,Z2828⟩⟩,⟨⟨Z565,Z4951,Z565,Z565⟩,⟨Z1360,(R Z6186 u88 88),Z1360,Z1360⟩,⟨(R Z2073 u56 56),(R Z7114 u88 88),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u62 Z3267 62),Z7724,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5270,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1506,Z6598,Z1506,Z1506⟩,⟨(R u109 Z2313 109),Z7410,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,Z5319,Z962,Z962⟩,⟨(R u78 Z1559 78),Z6747,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2357 109),(R Z7431 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z188,Z4378,Z188,Z188⟩,⟨Z1089,Z5541,Z1089,Z1089⟩,⟨Z1655,(R (R Z6889 u70 70) u88 88),Z1655,Z1655⟩,⟨(R u120 Z2666 120),Z7530,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z365,(R (R Z4846 u60 60) u124 124),Z365,Z365⟩,⟨(R Z1198 u88 88),Z5797,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1953,(R Z6988 u70 70),Z1953,Z1953⟩,⟨(R u113 Z2937 113),(R Z7646 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z638 45),Z5016,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1403,Z6338,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7190 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3373,Z7754,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z5374,Z990,Z990⟩,⟨Z1586,(R Z6794 u88 88),Z1586,Z1586⟩,⟨Z2478,Z7449,Z2478,Z2478⟩⟩,⟨⟨Z263,(R (R Z4700 u60 60) u124 124),Z263,Z263⟩,⟨Z1106,(R (R Z5669 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1768,(R Z6932 u70 70),Z1768,Z1768⟩,⟨(R u113 Z2726 113),(R Z7567 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4873 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1227 u56 56),(R (R Z5867 u60 60) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z1995 u70 70),(R Z7012 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u109 Z3147 109),(R Z7673 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5200,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1438 u60 60),Z6434,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2227 107),(R Z7228 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3495,Z7782,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,(R (R Z5416 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1608,(R Z6825 u88 88),Z1608,Z1608⟩,⟨(R u113 Z2516 113),Z7478,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z4774,Z329,Z329⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5722 u60 60) u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1833,(R Z6949 u70 70),Z1833,Z1833⟩,⟨(R Z2810 u56 56),Z7590,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4926,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u58 (R u26 Z1314 26) 58),(R Z6050 u70 70),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨Z2049,Z7072,Z2049,Z2049⟩,⟨Z3239,Z7696,Z3239,Z3239⟩⟩,⟨⟨(R u16 Z786 16),Z5253,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1487,Z6530,Z1487,Z1487⟩,⟨(R u43 Z2251 43),Z7271,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3551,Z7816,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4111 u60 60) u124 124),Z166,Z166⟩,⟨(R Z1038 u88 88),(R (R (R Z5496 u42 42) u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1624,Z6852,Z1624,Z1624⟩,⟨(R u113 Z2603 113),(R Z7506 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z348,Z4801,Z348,Z348⟩,⟨Z1163,Z5760,Z1163,Z1163⟩,⟨Z1884,(R Z6970 u70 70),Z1884,Z1884⟩,⟨(R u120 Z2867 120),Z7622,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4967,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1381,Z6296,Z1381,Z1381⟩,⟨Z2079,Z7127,Z2079,Z2079⟩,⟨(R u120 Z3299 120),Z7733,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z906 u50 50),Z5276,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1514,(R Z6713 u70 70),Z1514,Z1514⟩,⟨(R u109 Z2317 109),Z7414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5330,Z970,Z970⟩,⟨Z1574,Z6760,Z1574,Z1574⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7436,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z192,(R (R Z4504 u60 60) u124 124),Z192,Z192⟩,⟨Z1094,(R (R Z5548 u60 60) u124 124),Z1094,Z1094⟩,⟨(R Z1673 u88 88),(R Z6893 u70 70),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨Z2681,Z7534,Z2681,Z2681⟩⟩,⟨⟨Z369,Z4854,Z369,Z369⟩,⟨Z1204,Z5818,Z1204,Z1204⟩,⟨Z1962,(R Z6993 u70 70),Z1962,Z1962⟩,⟨(R u107 Z3037 107),(R Z7651 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5026 u60 60) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1409,(R Z6356 u88 88),Z1409,Z1409⟩,⟨Z2196,Z7194,Z2196,Z2196⟩,⟨Z3382,Z7762,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z994,Z5381,Z994,Z994⟩,⟨Z1590,Z6801,Z1590,Z1590⟩,⟨(R Z2485 u80 80),Z7454,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z271 u14 14),Z4736,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1110,Z5688,Z1110,Z1110⟩,⟨Z1778,(R Z6936 u70 70),Z1778,Z1778⟩,⟨(R (R Z2757 u50 50) u56 56),(R Z7571 u88 88),(R (R Z2757 u50 50) u56 56),(R (R Z2757 u50 50) u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,Z5978,Z1293,Z1293⟩,⟨Z2018,(R Z7022 u70 70),Z2018,Z2018⟩,⟨(R u62 (R u58 Z3169 58) 62),(R Z7678 u88 88),(R u62 (R u58 Z3169 58) 62),(R u62 (R u58 Z3169 58) 62)⟩⟩,⟨⟨Z750,Z5207,Z750,Z750⟩,⟨Z1456,(R Z6456 u88 88),Z1456,Z1456⟩,⟨(R u107 Z2232 107),Z7239,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3501,Z7788,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1017,(R (R Z5428 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1612,Z6833,Z1612,Z1612⟩,⟨(R u113 Z2549 113),Z7487,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z333,Z4779,Z333,Z333⟩,⟨Z1150,Z5733,Z1150,Z1150⟩,⟨Z1853,(R Z6955 u70 70),Z1853,Z1853⟩,⟨(R u120 Z2816 120),Z7597,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4930,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u58 (R u26 Z1320 26) 58),(R Z6058 u70 70),(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨Z2054,Z7086,Z2054,Z2054⟩,⟨Z3252,Z7700,Z3252,Z3252⟩⟩,⟨⟨(R u16 Z796 16),Z5260,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1493,Z6554,Z1493,Z1493⟩,⟨(R u107 Z2273 107),Z7398,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3578,Z7831,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4302 u60 60) u124 124),Z175,Z175⟩,⟨Z1044,Z5522,Z1044,Z1044⟩,⟨Z1630,Z6857,Z1630,Z1630⟩,⟨(R u113 Z2613 113),Z7512,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z352,Z4806,Z352,Z352⟩,⟨Z1185,Z5767,Z1185,Z1185⟩,⟨Z1888,(R (R Z6974 u70 70) u88 88),Z1888,Z1888⟩,⟨(R u120 Z2872 120),Z7629,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z599,(R Z4973 u42 42),Z599,Z599⟩,⟨Z1387,(R Z6304 u88 88),Z1387,Z1387⟩,⟨Z2084,Z7136,Z2084,Z2084⟩,⟨Z3318,Z7737,Z3318,Z3318⟩⟩,⟨⟨(R Z930 u90 90),Z5285,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1518,(R Z6718 u70 70),Z1518,Z1518⟩,⟨(R u109 Z2322 109),Z7418,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,(R (R Z5295 u60 60) u124 124),Z936,Z936⟩,⟨(R u62 Z1528 62),(R Z6725 u70 70),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2327 109),(R Z7424 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z180,Z4337,Z180,Z180⟩,⟨Z1070,Z5531,Z1070,Z1070⟩,⟨(R u16 Z1639 16),Z6869,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2628,Z7521,Z2628,Z2628⟩⟩,⟨⟨Z357,Z4821,Z357,Z357⟩,⟨Z1190,(R Z5774 u42 42),Z1190,Z1190⟩,⟨(R u109 Z1924 109),(R (R Z6979 u70 70) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2883 120),(R Z7638 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4999 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1393,Z6320,Z1393,Z1393⟩,⟨Z2090,Z7142,Z2090,Z2090⟩,⟨Z3351,Z7743,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z5352,Z982,Z982⟩,⟨Z1579,Z6782,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7441,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4612 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1099,(R (R Z5585 u60 60) u124 124),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6902 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2712 113),Z7551,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z386,Z4861,Z386,Z386⟩,⟨Z1215,(R (R Z5836 u60 60) u124 124),Z1215,Z1215⟩,⟨Z1983,(R Z7000 u70 70),Z1983,Z1983⟩,⟨(R Z3047 u124 124),(R Z7656 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5048 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1414 26),(R Z6404 u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2206 u122 122),Z7214,(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z3460,Z7773,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z5390,Z999,Z999⟩,⟨Z1601,Z6814,Z1601,Z1601⟩,⟨(R u113 Z2507 113),Z7460,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z4743,Z309,Z309⟩,⟨Z1115,Z5709,Z1115,Z1115⟩,⟨(R u43 Z1789 43),(R Z6941 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2776 120),Z7578,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4895 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1305 u90 90),Z6006,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2035,(R Z7031 u70 70),Z2035,Z2035⟩,⟨Z3220,(R Z7686 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z774 u80 80),Z5225,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1464 u124 124),Z6494,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2238 107),Z7248,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3521,Z7797,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4040 u60 60) u124 124),Z141,Z141⟩,⟨Z1025,Z5474,Z1025,Z1025⟩,⟨Z1617,Z6842,Z1617,Z1617⟩,⟨(R u113 Z2558 113),Z7495,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z4788,Z341,Z341⟩,⟨Z1155,Z5746,Z1155,Z1155⟩,⟨Z1875,(R Z6961 u70 70),Z1875,Z1875⟩,⟨(R u120 Z2821 120),Z7602,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4942,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u58 (R u26 Z1325 26) 58),Z6118,(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨Z2064,(R Z7109 u88 88),Z2064,Z2064⟩,⟨Z3262,Z7717,Z3262,Z3262⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5267,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z6586,Z1500,Z1500⟩,⟨(R u45 Z2309 45),Z7405,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3593,Z7847,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z5304 u60 60) u124 124),Z958,Z958⟩,⟨Z1547,(R Z6736 u88 88),Z1547,Z1547⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7428 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z185,Z4368,Z185,Z185⟩,⟨Z1077,(R Z5536 u42 42),Z1077,Z1077⟩,⟨(R u16 Z1645 16),Z6882,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R (R (R Z2654 u50 50) u56 56) u60 60),Z7525,(R (R (R Z2654 u50 50) u56 56) u60 60),(R (R (R Z2654 u50 50) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z361 16),Z4841,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1194,(R (R Z5787 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u109 Z1936 109),(R Z6984 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7643 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z617 u80 80),Z5013,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1398,Z6332,Z1398,Z1398⟩,⟨(R u120 Z2094 120),Z7169,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3357,Z7749,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R (R Z5370 u60 60) u124 124),Z986,Z986⟩,⟨Z1583,Z6788,Z1583,Z1583⟩,⟨Z2435,Z7446,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4683 u42 42) u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1103,Z5662,Z1103,Z1103⟩,⟨(R Z1754 u50 50),(R Z6907 u70 70),(R Z1754 u50 50),(R Z1754 u50 50)⟩,⟨(R u113 Z2719 113),Z7558,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4868,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1224 u56 56),Z5846,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z1992 u70 70),(R Z7005 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u45 Z3121 45),(R Z7666 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5197,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1424 26),Z6422,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2217 43),Z7223,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3488,Z7778,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,(R Z5403 u42 42),Z1003,Z1003⟩,⟨Z1605,(R Z6821 u88 88),Z1605,Z1605⟩,⟨(R u113 Z2512 113),Z7473,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z323,Z4768,Z323,Z323⟩,⟨Z1139,(R (R Z5714 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u107 Z1827 107),(R Z6946 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2804,Z7587,Z2804,Z2804⟩⟩,⟨⟨(R u78 Z503 78),Z4922,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u58 (R u26 Z1311 26) 58),(R Z6034 u70 70),(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨Z2046,Z7069,Z2046,Z2046⟩,⟨Z3236,Z7691,Z3236,Z3236⟩⟩,⟨⟨(R u16 Z783 16),Z5234,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1468,Z6514,Z1468,Z1468⟩,⟨Z2242,Z7256,Z2242,Z2242⟩,⟨Z3546,Z7807,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,Z4068,Z161,Z161⟩,⟨Z1035,Z5483,Z1035,Z1035⟩,⟨Z1621,Z6849,Z1621,Z1621⟩,⟨(R u49 Z2579 49),(R Z7501 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z345,(R (R Z4796 u60 60) u124 124),Z345,Z345⟩,⟨Z1159,(R Z5755 u42 42),Z1159,Z1159⟩,⟨Z1881,(R Z6965 u70 70),Z1881,Z1881⟩,⟨Z2831,Z7614,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z571 16),Z4952,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1362,Z6206,Z1362,Z1362⟩,⟨Z2076,(R Z7117 u88 88),Z2076,Z2076⟩,⟨(R u62 Z3268 62),Z7726,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5271 u42 42),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1507,Z6599,Z1507,Z1507⟩,⟨(R u109 Z2314 109),(R Z7411 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R (R Z5324 u60 60) u124 124),Z967,Z967⟩,⟨(R (R Z1567 u90 90) u126 126),Z6751,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7433 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z189,Z4380,Z189,Z189⟩,⟨Z1090,Z5544,Z1090,Z1090⟩,⟨Z1658,(R Z6890 u70 70),Z1658,Z1658⟩,⟨(R u120 Z2667 120),Z7531,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z366,Z4849,Z366,Z366⟩,⟨(R Z1199 u88 88),(R (R (R Z5804 u42 42) u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1955,(R Z6989 u70 70),Z1955,Z1955⟩,⟨(R Z2942 u122 122),(R Z7647 u88 88),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5018 u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1404,Z6346,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7191,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3375,Z7756,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,(R Z5376 u42 42),Z991,Z991⟩,⟨Z1587,Z6796,Z1587,Z1587⟩,⟨Z2482,Z7450,Z2482,Z2482⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4728 u60 60) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1107,Z5671,Z1107,Z1107⟩,⟨Z1772,(R Z6933 u70 70),Z1772,Z1772⟩,⟨Z2731,(R Z7568 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),Z4876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,(R Z5954 u70 70),Z1254,Z1254⟩,⟨Z1996,(R Z7015 u70 70),Z1996,Z1996⟩,⟨(R u109 Z3150 109),(R Z7674 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5202 u42 42),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1444,Z6438,Z1444,Z1444⟩,⟨(R u107 Z2228 107),(R Z7234 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3496,Z7783,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1007,Z5419,Z1007,Z1007⟩,⟨Z1609,(R Z6828 u88 88),Z1609,Z1609⟩,⟨(R u113 Z2517 113),Z7480,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z4775,Z330,Z330⟩,⟨(R (R Z1147 u70 70) u88 88),Z5725,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1837,(R Z6950 u70 70),Z1837,Z1837⟩,⟨(R Z2811 u56 56),Z7592,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4927,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1315 26),(R Z6052 u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2050,Z7073,Z2050,Z2050⟩,⟨Z3241,Z7697,Z3241,Z3241⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z5255 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1488,Z6532,Z1488,Z1488⟩,⟨(R u107 Z2269 107),Z7272,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3572,Z7822,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z167,(R (R Z4112 u60 60) u124 124),Z167,Z167⟩,⟨(R Z1040 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1625,Z6853,Z1625,Z1625⟩,⟨(R u113 Z2604 113),(R Z7507 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z349,Z4802,Z349,Z349⟩,⟨Z1164,Z5761,Z1164,Z1164⟩,⟨Z1885,(R (R Z6971 u70 70) u88 88),Z1885,Z1885⟩,⟨(R u120 Z2868 120),Z7623,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z589,Z4968,Z589,Z589⟩,⟨Z1382,Z6298,Z1382,Z1382⟩,⟨Z2080,Z7130,Z2080,Z2080⟩,⟨Z3300,Z7734,Z3300,Z3300⟩⟩,⟨⟨Z921,Z5277,Z921,Z921⟩,⟨Z1515,(R Z6714 u70 70),Z1515,Z1515⟩,⟨(R u109 Z2319 109),Z7415,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,Z5332,Z971,Z971⟩,⟨Z1575,Z6763,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7437,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z193,(R (R Z4542 u60 60) u124 124),Z193,Z193⟩,⟨Z1095,Z5550,Z1095,Z1095⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6895 u70 70),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),Z7535,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4856 u60 60) u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1206,Z5822,Z1206,Z1206⟩,⟨Z1967,(R Z6994 u70 70),Z1967,Z1967⟩,⟨(R u107 Z3041 107),(R Z7652 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),Z5031,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1410,Z6364,Z1410,Z1410⟩,⟨(R Z2202 u122 122),Z7196,(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨Z3384,Z7763,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,(R Z5384 u42 42),Z995,Z995⟩,⟨Z1591,Z6805,Z1591,Z1591⟩,⟨(R Z2486 u80 80),Z7455,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z272 u14 14),Z4739,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1111,(R (R (R Z5695 u42 42) u60 60) u124 124),Z1111,Z1111⟩,⟨Z1779,(R Z6937 u70 70),Z1779,Z1779⟩,⟨(R u120 Z2763 120),(R Z7572 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z455,Z4884,Z455,Z455⟩,⟨Z1296,(R Z5982 u88 88),Z1296,Z1296⟩,⟨Z2022,(R Z7023 u70 70),Z2022,Z2022⟩,⟨(R u62 (R u58 Z3171 58) 62),(R Z7679 u88 88),(R u62 (R u58 Z3171 58) 62),(R u62 (R u58 Z3171 58) 62)⟩⟩,⟨⟨Z764,Z5217,Z764,Z764⟩,⟨(R Z1460 u90 90),(R Z6470 u88 88),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2233 107),Z7240,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3505,Z7790,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R (R Z5451 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1613,Z6838,Z1613,Z1613⟩,⟨(R u113 Z2551 113),(R Z7489 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z334,(R (R Z4781 u60 60) u124 124),Z334,Z334⟩,⟨Z1151,(R (R Z5735 u60 60) u124 124),Z1151,Z1151⟩,⟨Z1856,(R Z6956 u70 70),Z1856,Z1856⟩,⟨(R u120 Z2817 120),Z7598,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4931 u42 42),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1321 26),(R Z6062 u70 70),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2056,Z7094,Z2056,Z2056⟩,⟨Z3255,Z7701,Z3255,Z3255⟩⟩,⟨⟨(R u16 Z797 16),Z5261,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1494,Z6556,Z1494,Z1494⟩,⟨(R u107 Z2275 107),(R Z7399 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3583,Z7834,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4304 u60 60) u124 124),Z176,Z176⟩,⟨Z1063,Z5524,Z1063,Z1063⟩,⟨(R u16 Z1631 16),Z6858,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2614 113),Z7513,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,(R (R Z4810 u60 60) u124 124),Z353,Z353⟩,⟨Z1186,(R Z5768 u42 42),Z1186,Z1186⟩,⟨Z1889,(R (R Z6975 u70 70) u88 88),Z1889,Z1889⟩,⟨(R u120 Z2874 120),(R Z7633 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z605,(R (R Z4976 u60 60) u124 124),Z605,Z605⟩,⟨Z1388,Z6306,Z1388,Z1388⟩,⟨(R u120 Z2085 120),Z7138,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3319,Z7738,Z3319,Z3319⟩⟩,⟨⟨(R Z931 u90 90),Z5287,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1519,(R (R Z6719 u70 70) u88 88),Z1519,Z1519⟩,⟨(R u109 Z2323 109),Z7419,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34190 ok34190)
