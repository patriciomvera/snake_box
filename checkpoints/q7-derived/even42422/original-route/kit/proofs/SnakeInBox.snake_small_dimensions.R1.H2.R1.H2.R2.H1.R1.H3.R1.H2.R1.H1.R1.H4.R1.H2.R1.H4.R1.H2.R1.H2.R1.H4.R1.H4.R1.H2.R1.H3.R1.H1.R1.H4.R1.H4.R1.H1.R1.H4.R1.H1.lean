import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s33399 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204069) (lf 16386952846444) (lf 3589)) (node (lf 44386949) (lf 55674492) (lf 44386949) (lf 44386949)) (node (lf 8177645701663940) (lf 8458290652551208) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8671741968485542) (lf 12253577372680) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 22722974343) (lf 218465) (lf 8315629286219818) (lf 22722974343)) (node (lf 87595) (lf 24465438774) (lf 87595) (lf 87595)) (node (lf 11829658509417548) (lf 15420836846656) (lf 11829658509417548) (lf 11829658509417548)) (node (lf 17075330639) (lf 11703822603276) (lf 17075330639) (lf 17075330639))) (node (node (lf 23798817423) (lf 42803264) (lf 23798817423) (lf 23798817423)) (node (lf 125605) (lf 11565305712664) (lf 125605) (lf 125605)) (node (lf 126615) (lf 8953353282838624) (lf 126615) (lf 126615)) (node (lf 65399539) (lf 17623898183692) (lf 65399539) (lf 65399539))) (node (node (lf 9857679021582344) (lf 15415754145832) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 50163359) (lf 14592998140958) (lf 50163359) (lf 50163359)) (node (lf 34553049809) (lf 15349987703844) (lf 34553049809) (lf 34553049809)) (node (lf 34560931567) (lf 16789606033444) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 99987) (lf 214327) (lf 6485628801799204) (lf 99987)) (node (lf 60640903) (lf 33328789624) (lf 60640903) (lf 60640903)) (node (lf 8247326714725514) (lf 13768341880886) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481412265) (lf 6203875186985992) (lf 33481412265) (lf 33481412265))) (node (node (lf 7048439728771718) (lf 201071) (lf 8175442357940272) (lf 7048439728771718)) (node (lf 62743211) (lf 17069311586376) (lf 62743211) (lf 62743211)) (node (lf 32401365649) (lf 17488066179136) (lf 32401365649) (lf 32401365649)) (node (lf 66969319) (lf 6907425731921932) (lf 66969319) (lf 66969319))) (node (node (lf 6040083) (lf 11222520970264) (lf 6040083) (lf 6040083)) (node (lf 24608853655) (lf 17062862815256) (lf 24608853655) (lf 24608853655)) (node (lf 65385161) (lf 15346491738124) (lf 65385161) (lf 65385161)) (node (lf 65400503) (lf 6203875992292366) (lf 65400503) (lf 65400503))) (node (node (lf 79499) (lf 24470419510) (lf 79499) (lf 79499)) (node (lf 102083) (lf 7895064474849310) (lf 102083) (lf 102083)) (node (lf 120549) (lf 15349990849584) (lf 120549) (lf 120549)) (node (lf 34560667888) (lf 13491876431914) (lf 34560667888) (lf 34560667888)))) (node (node (node (lf 51712645) (lf 204101) (lf 17616925126692) (lf 51712645)) (node (lf 7661177353) (lf 17062869135384) (lf 7661177353) (lf 7661177353)) (node (lf 31864494733) (lf 14596225670198) (lf 31864494733) (lf 31864494733)) (node (lf 29153899) (lf 7331012052807688) (lf 29153899) (lf 29153899))) (node (node (lf 38083211) (lf 214393) (lf 17623907620912) (lf 38083211)) (node (lf 16380783056038) (lf 33341644920) (lf 16380783056038) (lf 16380783056038)) (node (lf 108179) (lf 16521182109772) (lf 108179) (lf 108179)) (node (lf 34557255405) (lf 6485625580573708) (lf 34557255405) (lf 34557255405))) (node (node (lf 40184453) (lf 21917399064) (lf 40184453) (lf 40184453)) (node (lf 16257413673) (lf 8458425944022040) (lf 16257413673) (lf 16257413673)) (node (lf 128735) (lf 15348102881294) (lf 128735) (lf 128735)) (node (lf 33485083321) (lf 11703824700436) (lf 33485083321) (lf 33485083321))) (node (node (lf 10069198377858070) (lf 32263430208) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8036632260609156) (lf 15421658415134) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30724709) (lf 16247775352888) (lf 30724709) (lf 30724709)) (node (lf 209815) (lf 34405957680) (lf 209815) (lf 209815)))) (node (node (node (lf 43848327) (lf 198993) (lf 17615851905062) (lf 43848327)) (node (lf 24876765861) (lf 13766481711144) (lf 24876765861) (lf 24876765861)) (node (lf 7825252091006094) (lf 17479207811126) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32825965) (lf 6202226456402956) (lf 32825965) (lf 32825965))) (node (node (lf 21378702983) (lf 213375) (lf 17624985036862) (lf 21378702983)) (node (lf 14444051) (lf 7047752515075096) (lf 14444051) (lf 14444051)) (node (lf 36375) (lf 8742244632813646) (lf 36375) (lf 36375)) (node (lf 9023792654438576) (lf 8315762698642444) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 40185491) (lf 28496968734) (lf 40185491) (lf 40185491)) (node (lf 21586250322970) (lf 8953893374980120) (lf 21586250322970) (lf 21586250322970)) (node (lf 113357) (lf 29977296946) (lf 113357) (lf 113357)) (node (lf 65147) (lf 8315626333429780) (lf 65147) (lf 65147))) (node (node (lf 59064985) (lf 28507735628) (lf 59064985) (lf 59064985)) (node (lf 5912387943877872648) (lf 7190141419416616) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64342725) (lf 5990982246471688) (lf 64342725) (lf 64342725)) (node (lf 199957) (lf 13494560786494) (lf 199957) (lf 199957))))) (node (node (node (node (lf 4650039322884967428) (lf 200999) (lf 34422210670) (lf 4650039322884967428)) (node (lf 85543) (lf 17072537792608) (lf 85543) (lf 85543)) (node (lf 8177645701663880) (lf 17070928490536) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16270021193) (lf 14315161690120) (lf 16270021193) (lf 16270021193))) (node (node (lf 22720877189) (lf 200035) (lf 8175441552633898) (lf 22720877189)) (node (lf 12867085) (lf 27686640704) (lf 12867085) (lf 12867085)) (node (lf 32401366733) (lf 32267886656) (lf 32401366733) (lf 32401366733)) (node (lf 12886153900119118) (lf 13490529011724) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 28093784717) (lf 27431608396) (lf 28093784717) (lf 28093784717)) (node (lf 8470687283) (lf 7190139271932952) (lf 8470687283) (lf 8470687283)) (node (lf 31769177) (lf 17074675052656) (lf 31769177) (lf 31769177)) (node (lf 64342741) (lf 11428945218574) (lf 64342741) (lf 64342741))) (node (node (lf 29173822089) (lf 26216560680) (lf 29173822089) (lf 29173822089)) (node (lf 34141465758) (lf 12528183700510) (lf 34141465758) (lf 34141465758)) (node (lf 9022690991124688) (lf 15972892200996) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 34560925375) (lf 12254388970534) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 5509637) (lf 212283) (lf 8385584908751908) (lf 5509637)) (node (lf 7661178405) (lf 34134097020) (lf 7661178405) (lf 7661178405)) (node (lf 14651005509) (lf 15417615614006) (lf 14651005509) (lf 14651005509)) (node (lf 33481411241) (lf 8385306272746504) (lf 33481411241) (lf 33481411241))) (node (node (lf 11279883) (lf 215409) (lf 8175854674803760) (lf 11279883)) (node (lf 50160271) (lf 28507709516) (lf 50160271) (lf 50160271)) (node (lf 32405562001) (lf 8739769926326344) (lf 32405562001) (lf 32405562001)) (node (lf 15195757161) (lf 8385169370662924) (lf 15195757161) (lf 15195757161))) (node (node (lf 7400970914441363) (lf 21917368344) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8668436978558102) (lf 7261744967225368) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 47691) (lf 15349176102924) (lf 47691) (lf 47691)) (node (lf 66973367) (lf 8174475721856014) (lf 66973367) (lf 66973367))) (node (node (lf 82587) (lf 26894700608) (lf 82587) (lf 82587)) (node (lf 11406618186253316) (lf 8950595645378590) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 120551) (lf 15972895346736) (lf 120551) (lf 120551)) (node (lf 34559090912) (lf 16378094476330) (lf 34559090912) (lf 34559090912)))) (node (node (node (lf 43330181) (lf 216393) (lf 8177090014781476) (lf 43330181)) (node (lf 14107828777) (lf 12528188943390) (lf 14107828777) (lf 14107828777)) (node (lf 7754883078391948) (lf 17070932160566) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 65919723) (lf 8316999112361992) (lf 65919723) (lf 65919723))) (node (node (lf 53813901) (lf 221561) (lf 8390122273298482) (lf 53813901)) (node (lf 16380781481102) (lf 17072532811872) (lf 16380781481102) (lf 16380781481102)) (node (lf 7755433910044820) (lf 8459669873934412) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557255345) (lf 8315212942824460) (lf 34557255345) (lf 34557255345))) (node (node (lf 28628560517) (lf 17480959458328) (lf 28628560517) (lf 28628560517)) (node (lf 48590505) (lf 16521168478232) (lf 48590505) (lf 48590505)) (node (lf 128715) (lf 28361959444) (lf 128715) (lf 128715)) (node (lf 34559349433) (lf 13490531108884) (lf 34559349433) (lf 34559349433))) (node (node (lf 7821947101064334) (lf 51181632) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 52792967) (lf 17483242732574) (lf 52792967) (lf 52792967)) (node (lf 28625477) (lf 16797534316612) (lf 28625477) (lf 28625477)) (node (lf 200969) (lf 15966851354674) (lf 200969) (lf 200969)))) (node (node (node (lf 52252295) (lf 210263) (lf 8317003138893862) (lf 52252295)) (node (lf 31321313957) (lf 15415749165096) (lf 31321313957) (lf 31321313957)) (node (lf 107089) (lf 16519547359296) (lf 107089) (lf 107089)) (node (lf 32823885) (lf 8383657542163468) (lf 32823885) (lf 32823885))) (node (node (lf 27824824975) (lf 221567) (lf 8389851421921360) (lf 27824824975)) (node (lf 16654588003474) (lf 8455127409114136) (lf 16654588003474) (lf 16654588003474)) (node (lf 114393) (lf 16522794819680) (lf 114393) (lf 114393)) (node (lf 30729779) (lf 8316175015505932) (lf 30729779) (lf 30729779))) (node (node (lf 41758355) (lf 16514593382430) (lf 41758355) (lf 41758355)) (node (lf 21594303386650) (lf 7048440515153950) (lf 21594303386650) (lf 21594303386650)) (node (lf 48671) (lf 31717382227) (lf 48671) (lf 48671)) (node (lf 13378667733375068) (lf 8390118246766612) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 18979) (lf 27431598156) (lf 18979) (lf 18979)) (node (lf 31327621831) (lf 12529525877800) (lf 31327621831) (lf 31327621831)) (node (lf 29151847) (lf 8313150821636104) (lf 29151847) (lf 29151847)) (node (lf 208149) (lf 14319999819844) (lf 208149) (lf 208149))))) (node (node (node (node (lf 99973) (lf 208167) (lf 6485353923890212) (lf 99973)) (node (lf 5299825683971458054) (lf 17484854656096) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28088907) (lf 8741140020903976) (lf 28088907) (lf 28088907)) (node (lf 6489413298765219912) (lf 16789062871048) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 22722978441) (lf 199017) (lf 8317003675764778) (lf 22722978441)) (node (lf 28595725) (lf 33323806784) (lf 28595725) (lf 28595725)) (node (lf 28105872017) (lf 16522768597056) (lf 28105872017) (lf 28105872017)) (node (lf 63299307) (lf 16789063919628) (lf 63299307) (lf 63299307))) (node (node (lf 28097979017) (lf 30115962976) (lf 28097979017) (lf 28097979017)) (node (lf 5588619561984091158) (lf 8738251655375896) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 31765017) (lf 29972566024) (lf 31765017) (lf 31765017)) (node (lf 33354359) (lf 16239308625934) (lf 33354359) (lf 33354359))) (node (node (lf 7612489329617032) (lf 14044993460278) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 42966744120) (lf 28495609886) (lf 42966744120) (lf 42966744120)) (node (lf 9022690990071968) (lf 15349182918694) (lf 9022690990071968) (lf 9022690990071968)) (node (lf 9024756340341950) (lf 15965240741926) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 9705989) (lf 213313) (lf 7330466055086116) (lf 9705989)) (node (lf 6587436553) (lf 12527383637016) (lf 6587436553) (lf 6587436553)) (node (lf 5984586550283113540) (lf 17479207780406) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 33481396905) (lf 17615038731272) (lf 33481396905) (lf 33481396905))) (node (node (lf 53287563) (lf 199029) (lf 7331842055243824) (lf 53287563)) (node (lf 44912271) (lf 27418228812) (lf 44912271) (lf 44912271)) (node (lf 8459670569719952) (lf 28506650696) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 15195230801) (lf 6485350702664716) (lf 15195230801) (lf 15195230801))) (node (node (lf 37050395154) (lf 14182424550424) (lf 37050395154) (lf 37050395154)) (node (lf 94777) (lf 8950594840072216) (lf 94777) (lf 94777)) (node (lf 63051) (lf 15352397340684) (lf 63051) (lf 63051)) (node (lf 13237654830239832) (lf 8315625528123406) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 82581) (lf 27700010048) (lf 82581) (lf 82581)) (node (lf 27567426181) (lf 8739764289181726) (lf 27567426181) (lf 27567426181)) (node (lf 124651) (lf 34418286640) (lf 124651) (lf 124651)) (node (lf 201607) (lf 12668048011312) (lf 201607) (lf 201607)))) (node (node (node (lf 69127) (lf 211277) (lf 8390120394250276) (lf 69127)) (node (lf 24874667685) (lf 14177456397342) (lf 24874667685) (lf 24874667685)) (node (lf 8318658068973708) (lf 8741141899952182) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62772939) (lf 8599298724896776) (lf 62772939) (lf 62772939))) (node (node (lf 10611334667) (lf 212349) (lf 8319479455993912) (lf 10611334667)) (node (lf 29655601) (lf 32250067056) (lf 29655601) (lf 29655601)) (node (lf 45651) (lf 8742244364378188) (lf 45651) (lf 45651)) (node (lf 34557254353) (lf 6486037897437196) (lf 34557254353) (lf 34557254353))) (node (node (lf 109205) (lf 13424767036446) (lf 109205) (lf 109205)) (node (lf 33468804777) (lf 8459662894612504) (lf 33468804777) (lf 33468804777)) (node (lf 25475661) (lf 28363014180) (lf 25475661) (lf 25475661)) (node (lf 9024343486091448) (lf 16789066016788) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 7824008685366414) (lf 15420057501768) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14112034313) (lf 8952244912832542) (lf 14112034313) (lf 14112034313)) (node (lf 26511909) (lf 34421659731) (lf 26511909) (lf 26511909)) (node (lf 199949) (lf 13081438616632) (lf 199949) (lf 199949)))) (node (node (node (lf 9293625257364484) (lf 210267) (lf 8389845784776742) (lf 9293625257364484)) (node (lf 31319216777) (lf 17477333482536) (lf 31319216777) (lf 31319216777)) (node (lf 13040393801) (lf 14183613110336) (lf 13040393801) (lf 13040393801)) (node (lf 16524545476812) (lf 5991532539160588) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 41754247) (lf 20438877720) (lf 8390129521055848) (lf 41754247)) (node (lf 125619) (lf 6415121007530008) (lf 125619) (lf 125619)) (node (lf 108231) (lf 17074698121328) (lf 108231) (lf 108231)) (node (lf 8813030826419378) (lf 17617724144652) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 48049799) (lf 21918971934) (lf 48049799) (lf 48049799)) (node (lf 33325631) (lf 7892865451577374) (lf 33325631) (lf 33325631)) (node (lf 114335) (lf 67217056) (lf 114335) (lf 114335)) (node (lf 13378667733375068) (lf 12254120535076) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 84643) (lf 17070130262094) (lf 84643) (lf 84643)) (node (lf 28104297097) (lf 15415736565800) (lf 28104297097) (lf 28104297097)) (node (lf 29150759) (lf 7328125834763272) (lf 29150759) (lf 29150759)) (node (lf 220441) (lf 34411200580) (lf 220441) (lf 220441))))) (node (node (node (node (lf 99975) (lf 207155) (lf 8385310030842916) (lf 99975)) (node (lf 24606232199) (lf 32255047792) (lf 24606232199) (lf 24606232199)) (node (lf 61709003) (lf 16515255558184) (lf 61709003) (lf 61709003)) (node (lf 6489413298765205544) (lf 7329637663262728) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 5921439234722948) (lf 207209) (lf 8390121199556650) (lf 5921439234722948)) (node (lf 28592653) (lf 14183093541960) (lf 28592653) (lf 28592653)) (node (lf 30253882057) (lf 17074673999936) (lf 30253882057) (lf 30253882057)) (node (lf 34288819919) (lf 6203738284902412) (lf 34288819919) (lf 34288819919))) (node (node (lf 7330465535302796) (lf 33337188472) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 33201943223) (lf 14176633782296) (lf 33201943223) (lf 33201943223)) (node (lf 56994457) (lf 15352396292104) (lf 56994457) (lf 56994457)) (node (lf 33353319) (lf 6203738553337870) (lf 33353319) (lf 33353319))) (node (node (lf 15899) (lf 15419383005238) (lf 15899) (lf 15899)) (node (lf 99907) (lf 21238939678) (lf 99907) (lf 99907)) (node (lf 52803) (lf 15348110221354) (lf 52803) (lf 52803)) (node (lf 34560930545) (lf 34403336230) (lf 34560930545) (lf 34560930545)))) (node (node (node (lf 18106885) (lf 222127) (lf 17615851380772) (lf 18106885)) (node (lf 14103629321) (lf 14176651090968) (lf 14103629321) (lf 14103629321)) (node (lf 27567950477) (lf 7895342573983798) (lf 27567950477) (lf 27567950477)) (node (lf 8741766846058664) (lf 8315624722817032) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 53302923) (lf 209269) (lf 8388197859500080) (lf 53302923)) (node (lf 62750375) (lf 27686664270) (lf 62750375) (lf 62750375)) (node (lf 42515) (lf 17069306343496) (lf 42515) (lf 42515)) (node (lf 6633282059200667696) (lf 8385306809617420) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 40184467) (lf 16513104905752) (lf 40184467) (lf 40184467)) (node (lf 7664849433) (lf 8739763483875352) (lf 7664849433) (lf 7664849433)) (node (lf 113355) (lf 34418268172) (lf 113355) (lf 113355)) (node (lf 13237654558650424) (lf 8319473818849294) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 113293) (lf 30107549760) (lf 113293) (lf 113293)) (node (lf 30789700229) (lf 7895476791712798) (lf 30789700229) (lf 30789700229)) (node (lf 124579) (lf 15350798256184) (lf 124579) (lf 124579)) (node (lf 205711) (lf 15966582919216) (lf 205711) (lf 205711)))) (node (node (node (lf 10231303) (lf 210255) (lf 6486041387098150) (lf 10231303)) (node (lf 23800925833) (lf 17063674441758) (lf 23800925833) (lf 23800925833)) (node (lf 6020685853485730830) (lf 16517134606390) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8812479994762410) (lf 5217064030575628) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 18564735573510) (lf 219517) (lf 8388199738548286) (lf 18564735573510)) (node (lf 63267473) (lf 34129116284) (lf 63267473) (lf 63267473)) (node (lf 61011) (lf 8953900354302028) (lf 61011) (lf 61011)) (node (lf 34557252273) (lf 8315625259687948) (lf 34557252273) (lf 34557252273))) (node (node (lf 14430743) (lf 13770109259806) (lf 14430743) (lf 14430743)) (node (lf 65368729) (lf 8742237385056280) (lf 65368729) (lf 65368729)) (node (lf 59095757) (lf 29975199786) (lf 59095757) (lf 59095757)) (node (lf 9024343214502072) (lf 6204151675507732) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 21650813585) (lf 17481641819208) (lf 21650813585) (lf 21650813585)) (node (lf 14114132489) (lf 17063669198878) (lf 14114132489) (lf 14114132489)) (node (lf 61196965) (lf 5005819820644360) (lf 61196965) (lf 61196965)) (node (lf 203023) (lf 16242534570040) (lf 203023) (lf 203023)))) (node (node (node (lf 9293627408781828) (lf 211297) (lf 6697148158074922) (lf 9293627408781828)) (node (lf 8174891678910600) (lf 28501942326) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 15187876425) (lf 17069842143296) (lf 15187876425) (lf 15187876425)) (node (lf 32274499788) (lf 8313701114325004) (lf 32274499788) (lf 32274499788))) (node (node (lf 23794622093) (lf 24465402915) (lf 23794622093) (lf 23794622093)) (node (lf 94869) (lf 7259545943953432) (lf 94869) (lf 94869)) (node (lf 126687) (lf 17488088726648) (lf 126687) (lf 126687)) (node (lf 13097123769017444) (lf 8317824282959884) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 9855475836790792) (lf 22591340584) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16543263) (lf 8948396622106654) (lf 16543263) (lf 16543263)) (node (lf 24202299619416) (lf 12116661395492) (lf 24202299619416) (lf 24202299619416)) (node (lf 13449173917023294) (lf 14315704852516) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 84517) (lf 30120445536) (lf 84517) (lf 84517)) (node (lf 31329723081) (lf 17477328732200) (lf 31329723081) (lf 31329723081)) (node (lf 61197991) (lf 11291504691208) (lf 61197991) (lf 61197991)) (node (lf 217375) (lf 34414346320) (lf 217375) (lf 217375)))))) (node (node (node (node (node (lf 9733) (lf 207141) (lf 16799269709932) (lf 9733)) (node (lf 60117669) (lf 34146977406) (lf 60117669) (lf 60117669)) (node (lf 7614145052117128) (lf 14041354377256) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 119401) (lf 12665894236168) (lf 119401) (lf 119401))) (node (node (lf 27017941639) (lf 220075) (lf 8385998030921770) (lf 27017941639)) (node (lf 54827) (lf 17479212530742) (lf 54827) (lf 54827)) (node (lf 11829658509417544) (lf 17070110579776) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 17074804303) (lf 12116139466764) (lf 17074804303) (lf 17074804303))) (node (node (lf 28097979023) (lf 51191872) (lf 28097979023) (lf 28097979023)) (node (lf 125589) (lf 8948395816800280) (lf 125589) (lf 125589)) (node (lf 8670640303869078) (lf 17072527568992) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64349909) (lf 11015017736206) (lf 64349909) (lf 64349909))) (node (node (lf 24870465161) (lf 15419379335208) (lf 24870465161) (lf 24870465161)) (node (lf 66944695) (lf 7893827524258846) (lf 66944695) (lf 66944695)) (node (lf 30255981217) (lf 15350793013284) (lf 30255981217) (lf 30255981217)) (node (lf 34560931519) (lf 34402811940) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 6836920372497540) (lf 198969) (lf 6696735035905060) (lf 6836920372497540)) (node (lf 8104935117636742) (lf 33337178232) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 105037) (lf 14043220836406) (lf 105037) (lf 105037)) (node (lf 33483510501) (lf 7329775102217224) (lf 33483510501) (lf 33483510501))) (node (node (lf 7048439728771716) (lf 203119) (lf 8316179847344176) (lf 7048439728771716)) (node (lf 50160295) (lf 26881357896) (lf 50160295) (lf 50160295)) (node (lf 32405562057) (lf 34124396608) (lf 32405562057) (lf 32405562057)) (node (lf 66969295) (lf 7329638200133644) (lf 66969295) (lf 66969295))) (node (node (lf 13380115) (lf 13421544225816) (lf 13380115) (lf 13380115)) (node (lf 33199842983) (lf 20433633304) (lf 33199842983) (lf 33199842983)) (node (lf 56988313) (lf 15347297047564) (lf 56988313) (lf 56988313)) (node (lf 66973427) (lf 8174200843947022) (lf 66973427) (lf 66973427))) (node (node (lf 41760403) (lf 26220230710) (lf 41760403) (lf 41760403)) (node (lf 104131) (lf 8458014432464926) (lf 104131) (lf 104131)) (node (lf 124645) (lf 14526162438192) (lf 124645) (lf 124645)) (node (lf 34560667872) (lf 14316510158890) (lf 34560667872) (lf 34560667872)))) (node (node (node (lf 39131781) (lf 206149) (lf 7331428127767588) (lf 39131781)) (node (lf 14107824677) (lf 20438906904) (lf 14107824677) (lf 14107824677)) (node (lf 31867640517) (lf 14180672379958) (lf 31867640517) (lf 31867640517)) (node (lf 28628523) (lf 17616917786632) (lf 28628523) (lf 28628523))) (node (node (lf 27552717451) (lf 215971) (lf 17617734106162) (lf 27552717451)) (node (lf 16378902432910) (lf 55648380) (lf 16378902432910) (lf 16378902432910)) (node (lf 32940337861) (lf 17070937927756) (lf 32940337861) (lf 32940337861)) (node (lf 34557255401) (lf 6696731814679564) (lf 34557255401) (lf 34557255401))) (node (node (lf 78485) (lf 20433634840) (lf 78485) (lf 78485)) (node (lf 16257413657) (lf 8739900922829848) (lf 16257413657) (lf 16257413657)) (node (lf 114331) (lf 15349981936654) (lf 114331) (lf 114331)) (node (lf 34559355625) (lf 12116141563924) (lf 34559355625) (lf 34559355625))) (node (node (lf 10069198377858062) (lf 33328787520) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8036632797480068) (lf 16521170051102) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576901) (lf 34418290744) (lf 27576901) (lf 27576901)) (node (lf 220075) (lf 12668316446770) (lf 220075) (lf 220075)))) (node (node (node (lf 52236935) (lf 201041) (lf 8175441015762982) (lf 52236935)) (node (lf 23800924809) (lf 14041359620136) (lf 23800924809) (lf 23800924809)) (node (lf 8389164252632206) (lf 14045636759616) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29678157) (lf 6905913903422476) (lf 29678157) (lf 29678157))) (node (node (lf 38084231) (lf 215423) (lf 8317831799152708) (lf 38084231)) (node (lf 10774259140674578) (lf 7188490004479000) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 60951) (lf 17070111649870) (lf 60951) (lf 60951)) (node (lf 8495820645179568) (lf 17616113525772) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 41759383) (lf 28505357342) (lf 41759383) (lf 41759383)) (node (lf 21594306536490) (lf 17475181279256) (lf 21594306536490) (lf 21594306536490)) (node (lf 49759) (lf 29978869816) (lf 49759) (lf 49759)) (node (lf 66975475) (lf 8316176089247764) (lf 66975475) (lf 66975475))) (node (node (lf 59064977) (lf 15420594372684) (lf 59064977) (lf 59064977)) (node (lf 5912387943877871624) (lf 14593000762408) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64342693) (lf 6202088480577544) (lf 64342693) (lf 64342693)) (node (lf 202005) (lf 16243339876414) (lf 202005) (lf 202005))))) (node (node (node (node (lf 69253) (lf 202023) (lf 34423783540) (lf 69253)) (node (lf 10347921624810502) (lf 17072546181216) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 8177645701662856) (lf 28498262056) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16270021161) (lf 15964429144072) (lf 16270021161) (lf 16270021161))) (node (node (lf 27015844485) (lf 202083) (lf 8316179042037802) (lf 27015844485)) (node (lf 28598827) (lf 55648320) (lf 28598827) (lf 28598827)) (node (lf 28105874065) (lf 33341632576) (lf 28105874065) (lf 28105874065)) (node (lf 12886153900117070) (lf 14315162738700) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 28097979021) (lf 27700043854) (lf 28097979021) (lf 28097979021)) (node (lf 7664854567) (lf 14592996568088) (lf 7664854567) (lf 7664854567)) (node (lf 25473561) (lf 8953905186140272) (lf 25473561) (lf 25473561)) (node (lf 17075377129684) (lf 11703823127566) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 6484940155332744) (lf 24470388790) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8740696625) (lf 8949358694788126) (lf 8740696625) (lf 8740696625)) (node (lf 7931769028452512) (lf 34418280484) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 34291445439) (lf 12666705834022) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 9703941) (lf 219451) (lf 17615046071332) (lf 9703941)) (node (lf 5513169417) (lf 34142485628) (lf 5513169417) (lf 5513169417)) (node (lf 10891856397) (lf 16517131436086) (lf 10891856397) (lf 10891856397)) (node (lf 33483510473) (lf 6204150064894984) (lf 33483510473) (lf 33483510473))) (node (node (lf 37558923) (lf 216433) (lf 8316592164207664) (lf 37558923)) (node (lf 62750385) (lf 15420581003340) (lf 62750385) (lf 62750385)) (node (lf 8459670569720008) (lf 8951013599386696) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15195757137) (lf 17614234470412) (lf 15195757137) (lf 15195757137))) (node (node (lf 76309) (lf 26212335640) (lf 76309) (lf 76309)) (node (lf 8668024526163094) (lf 14595412496408) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 63069) (lf 14525347691532) (lf 63069) (lf 63069)) (node (lf 8953906156129462) (lf 6486038165872654) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 79509) (lf 27423184960) (lf 79509) (lf 79509)) (node (lf 11406618723124228) (lf 14595950942238) (lf 11406618723124228) (lf 11406618723124228)) (node (lf 124647) (lf 16247773255728) (lf 124647) (lf 124647)) (node (lf 197891) (lf 16790411339818) (lf 197891) (lf 197891)))) (node (node (node (lf 51718789) (lf 218441) (lf 8317827504185380) (lf 51718789)) (node (lf 14105727497) (lf 21244182558) (lf 14105727497) (lf 14105727497)) (node (lf 8317833031813260) (lf 28501932086) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62248651) (lf 8177086256685064) (lf 62248651) (lf 62248651))) (node (node (lf 53811845) (lf 199555) (lf 8316593237949496) (lf 53811845)) (node (lf 90673) (lf 30102583392) (lf 90673) (lf 90673)) (node (lf 8600134121530516) (lf 8741144852742220) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409232049) (lf 8385581687526412) (lf 32409232049) (lf 32409232049))) (node (node (lf 55915157) (lf 11566791020574) (lf 55915157) (lf 55915157)) (node (lf 48590489) (lf 17070924296216) (lf 48590489) (lf 48590489)) (node (lf 104091) (lf 29972572180) (lf 104091) (lf 104091)) (node (lf 34559341241) (lf 14315164835860) (lf 34559341241) (lf 34559341241))) (node (node (lf 7824008820896918) (lf 34142485568) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 60661447) (lf 8459663699918878) (lf 60661447) (lf 60661447)) (node (lf 28625445) (lf 16247781644368) (lf 28625445) (lf 28625445)) (node (lf 201993) (lf 16241729263666) (lf 201993) (lf 201993)))) (node (node (node (lf 70153) (lf 214359) (lf 8177090283216934) (lf 70153)) (node (lf 31317117577) (lf 16515260801064) (lf 31317117577) (lf 31317117577)) (node (lf 10892384841) (lf 17069305270336) (lf 10892384841) (lf 10892384841)) (node (lf 6561611630829422668) (lf 11015017211916) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 54338191) (lf 26213893662) (lf 17623379136592) (lf 54338191)) (node (lf 94899) (lf 8736602387921944) (lf 94899) (lf 94899)) (node (lf 111303) (lf 17072550637664) (lf 111303) (lf 111303)) (node (lf 65923827) (lf 8386543760207884) (lf 65923827) (lf 65923827))) (node (node (lf 48049811) (lf 16518888349726) (lf 48049811) (lf 48049811)) (node (lf 97855) (lf 7189178004557854) (lf 97855) (lf 97855)) (node (lf 115423) (lf 31730778220) (lf 115423) (lf 115423)) (node (lf 26130210416748) (lf 11429486808100) (lf 26130210416748) (lf 26130210416748))) (node (node (lf 20003) (lf 17482178690124) (lf 20003) (lf 20003)) (node (lf 28104298121) (lf 13766462832680) (lf 28104298121) (lf 28104298121)) (node (lf 27577895) (lf 8383519566338056) (lf 27577895) (lf 27577895)) (node (lf 211225) (lf 15969267273796) (lf 211225) (lf 211225))))) (node (node (node (node (lf 71303) (lf 197939) (lf 7329778860313636) (lf 71303)) (node (lf 10351222038742022) (lf 17484863044704) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 20223499) (lf 15415743922216) (lf 20223499) (lf 20223499)) (node (lf 6489413298765219880) (lf 34401751048) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27017945737) (lf 201065) (lf 8177090820087850) (lf 27017945737)) (node (lf 12864013) (lf 37812288) (lf 12864013) (lf 12864013)) (node (lf 32405562063) (lf 17072526508096) (lf 32405562063) (lf 32405562063)) (node (lf 34288819943) (lf 34401753100) (lf 34288819943) (lf 34288819943))) (node (node (lf 6203464102779016) (lf 32255058032) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 5588619561984085014) (lf 12527378394136) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59093717) (lf 12112903299080) (lf 59093717) (lf 59093717)) (node (lf 31780455) (lf 16789064443918) (lf 31780455) (lf 31780455))) (node (node (lf 7612490269928584) (lf 14182432414774) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 42966744112) (lf 15414394388510) (lf 42966744112) (lf 42966744112)) (node (lf 52837) (lf 15349988228134) (lf 52837) (lf 52837)) (node (lf 9024756338244798) (lf 16240118650918) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 18094597) (lf 215361) (lf 8174890991509540) (lf 18094597)) (node (lf 14105727527) (lf 20438876184) (lf 14105727527) (lf 14105727527)) (node (lf 5984586550283113484) (lf 14595420360758) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8742248285587656) (lf 6697143594672136) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 40705675) (lf 200053) (lf 8317004481071152) (lf 40705675)) (node (lf 50157199) (lf 17482165320780) (lf 50157199) (lf 50157199)) (node (lf 8459670569717904) (lf 8952250549977160) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 15195230769) (lf 6907563170876428) (lf 15195230769) (lf 15195230769))) (node (node (lf 18969802318852) (lf 28505354264) (lf 18969802318852) (lf 18969802318852)) (node (lf 8739122729) (lf 14595949369368) (lf 8739122729) (lf 8739122729)) (node (lf 63003) (lf 15972885909516) (lf 63003) (lf 63003)) (node (lf 13237654830239800) (lf 8316175283941390) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 82573) (lf 55658048) (lf 82573) (lf 82573)) (node (lf 28641168005) (lf 14040012199966) (lf 28641168005) (lf 28641168005)) (node (lf 120515) (lf 34418287666) (lf 120515) (lf 120515)) (node (lf 201987) (lf 13080364874800) (lf 201987) (lf 201987)))) (node (node (node (lf 3936775) (lf 212301) (lf 17623904475172) (lf 3936775)) (node (lf 22726658697) (lf 28495650846) (lf 22726658697) (lf 22726658697)) (node (lf 14919441935) (lf 15417622970422) (lf 14919441935) (lf 14919441935)) (node (lf 62772907) (lf 17620139024392) (lf 62772907) (lf 62772907))) (node (node (lf 10611334663) (lf 213919) (lf 17623372845112) (lf 10611334663)) (node (lf 15183667753) (lf 17486997159024) (lf 15183667753) (lf 15183667753)) (node (lf 61017) (lf 16520087396428) (lf 61017) (lf 61017)) (node (lf 34557254321) (lf 6697144131543052) (lf 34557254321) (lf 34557254321))) (node (node (lf 55913093) (lf 21918941214) (lf 55913093) (lf 55913093)) (node (lf 33468804761) (lf 8741137873420312) (lf 33468804761) (lf 33468804761)) (node (lf 32817757) (lf 29973626916) (lf 32817757) (lf 32817757)) (node (lf 9024343486083256) (lf 34401757204) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 42286745) (lf 16519569137736) (lf 42286745) (lf 42286745)) (node (lf 14114132549) (lf 8742238190362654) (lf 14114132549) (lf 14114132549)) (node (lf 62247653) (lf 34421718636) (lf 62247653) (lf 62247653)) (node (lf 203021) (lf 13493755480120) (lf 203021) (lf 203021)))) (node (node (node (lf 9293627404848132) (lf 212315) (lf 8390120662685734) (lf 9293627404848132)) (node (lf 31321313929) (lf 24465408054) (lf 31321313929) (lf 31321313929)) (node (lf 15187877449) (lf 28507674688) (lf 15187877449) (lf 15187877449)) (node (lf 32274502884) (lf 6202638773266444) (lf 32274502884) (lf 32274502884))) (node (node (lf 54345359) (lf 26212376600) (lf 54345359) (lf 54345359)) (node (lf 47008405) (lf 11565289984024) (lf 47008405) (lf 47008405)) (node (lf 126675) (lf 32267892848) (lf 126675) (lf 126675)) (node (lf 125557) (lf 8316999649232908) (lf 125557) (lf 125557))) (node (node (lf 6414433838244998) (lf 26213939230) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8740695583) (lf 8455815409192990) (lf 8740695583) (lf 8740695583)) (node (lf 115297) (lf 67223200) (lf 115297) (lf 115297)) (node (lf 26130208839772) (lf 12666437398564) (lf 26130208839772) (lf 26130208839772))) (node (node (lf 85667) (lf 27700033614) (lf 85667) (lf 85667)) (node (lf 31329718981) (lf 16515252387880) (lf 31329718981) (lf 31329718981)) (node (lf 62771943) (lf 8313288260590600) (lf 62771943) (lf 62771943)) (node (lf 210207) (lf 15970877886544) (lf 210207) (lf 210207))))) (node (node (node (node (lf 75403) (lf 208179) (lf 17614509198372) (lf 75403)) (node (lf 31052354215) (lf 32263436400) (lf 31052354215) (lf 31052354215)) (node (lf 53843595) (lf 17065011376168) (lf 53843595) (lf 53843595)) (node (lf 6489413298764681256) (lf 8174062599686152) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 7047339141565572) (lf 209257) (lf 8315767530480688) (lf 7047339141565572)) (node (lf 46487207) (lf 28506660936) (lf 46487207) (lf 46487207)) (node (lf 28105347729) (lf 32244817984) (lf 28105347729) (lf 28105347729)) (node (lf 66970351) (lf 6274107029604364) (lf 66970351) (lf 66970351))) (node (node (lf 7330465535302792) (lf 42803324) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 24878337687) (lf 28494037016) (lf 24878337687) (lf 24878337687)) (node (lf 59093705) (lf 34418266120) (lf 59093705) (lf 59093705)) (node (lf 33353271) (lf 6696319766251534) (lf 33353271) (lf 33353271))) (node (node (lf 13843) (lf 16517144830006) (lf 13843) (lf 13843)) (node (lf 35395) (lf 17475986554910) (lf 35395) (lf 35395)) (node (lf 52771) (lf 15349989276714) (lf 52771) (lf 52771)) (node (lf 34560930529) (lf 12117486886954) (lf 34560930529) (lf 34560930529)))) (node (node (node (lf 37032581) (lf 198981) (lf 8315765919867940) (lf 37032581)) (node (lf 7663276581) (lf 28494077976) (lf 7663276581) (lf 7663276581)) (node (lf 31864494789) (lf 8739767510407222) (lf 31864494789) (lf 31864494789)) (node (lf 8742248285573288) (lf 8385993467518984) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 7118946179815563) (lf 203659) (lf 8319478382252080) (lf 7118946179815563)) (node (lf 62738063) (lf 17482433756238) (lf 62738063) (lf 62738063)) (node (lf 109267) (lf 17481623730248) (lf 109267) (lf 109267)) (node (lf 12955629021863984) (lf 17614502906892) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 40184467) (lf 16518886776856) (lf 40184467) (lf 40184467)) (node (lf 16255315497) (lf 14039206893592) (lf 16255315497) (lf 16255315497)) (node (lf 128733) (lf 29972569102) (lf 128733) (lf 128733)) (node (lf 33485089513) (lf 8390117441460238) (lf 33485089513) (lf 33485089513))) (node (node (lf 15139800164492) (lf 30089971264) (lf 15139800164492) (lf 15139800164492)) (node (lf 8036632798268098) (lf 8458426749328414) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8530729332999330) (lf 14318369022008) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 206083) (lf 16241460828208) (lf 206083) (lf 206083)))) (node (node (node (lf 18619911) (lf 213327) (lf 7330466323521574) (lf 18619911)) (node (lf 31319216807) (lf 21244213278) (lf 31319216807) (lf 31319216807)) (node (lf 32132931275) (lf 8953347645694006) (lf 32132931275) (lf 32132931275)) (node (lf 121453) (lf 5780013988191244) (lf 121453) (lf 121453))) (node (node (lf 21378702987) (lf 221565) (lf 8390123883911230) (lf 21378702987)) (node (lf 32392958609) (lf 5921852599843864) (lf 32392958609) (lf 32392958609)) (node (lf 42519) (lf 17482160601164) (lf 42519) (lf 42519)) (node (lf 32407659185) (lf 8385994004389900) (lf 32407659185) (lf 32407659185))) (node (node (lf 8138259) (lf 14044987168798) (lf 8138259) (lf 8138259)) (node (lf 33468797593) (lf 16513108074520) (lf 33468797593) (lf 33468797593)) (node (lf 115421) (lf 28366159920) (lf 115421) (lf 115421)) (node (lf 128635) (lf 8315214016566292) (lf 128635) (lf 128635))) (node (node (lf 30241275545) (lf 28507674659) (lf 30241275545) (lf 30241275545)) (node (lf 5912387943877872708) (lf 8953894180286494) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64346853) (lf 11013942417416) (lf 64346853) (lf 64346853)) (node (lf 206095) (lf 16379973524536) (lf 206095) (lf 206095)))) (node (node (node (lf 20573393543) (lf 213345) (lf 6908254392180778) (lf 20573393543)) (node (lf 8175441434724488) (lf 15417628213302) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 15192072781) (lf 27412961344) (lf 15192072781) (lf 15192072781)) (node (lf 122479) (lf 8384069859026956) (lf 122479) (lf 122479))) (node (node (lf 28089589389) (lf 24465409590) (lf 28089589389) (lf 28089589389)) (node (lf 125625) (lf 14591117512728) (lf 125625) (lf 125625)) (node (lf 114327) (lf 34146942076) (lf 114327) (lf 114327)) (node (lf 25579782202468) (lf 8388193027661836) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 9857674860046344) (lf 26216529960) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33324599) (lf 12528167971870) (lf 33324599) (lf 33324599)) (node (lf 24202299619408) (lf 14523474927652) (lf 24202299619408) (lf 24202299619408)) (node (lf 13449173914926142) (lf 15964972306468) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 10766853) (lf 32267929200) (lf 10766853) (lf 10766853)) (node (lf 29180138121) (lf 7191378370007080) (lf 29180138121) (lf 29180138121)) (node (lf 62770855) (lf 11428943645704) (lf 62770855) (lf 62770855)) (node (lf 218399) (lf 16248977021032) (lf 218399) (lf 218399)))))) (node (node (node (node (node (lf 34309) (lf 208165) (lf 34421686380) (lf 34309)) (node (lf 60115589) (lf 16522781974624) (lf 60115589) (lf 60115589)) (node (lf 8177095005538440) (lf 15421661036584) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16270021221) (lf 13078211099656) (lf 16270021221) (lf 16270021221))) (node (node (lf 27022135943) (lf 221537) (lf 17615852953642) (lf 27022135943)) (node (lf 31451858058) (lf 26881331264) (lf 31451858058) (lf 31451858058)) (node (lf 28105874121) (lf 27681397824) (lf 28105874121) (lf 28105874121)) (node (lf 12886153900119142) (lf 12253578421260) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 23794621065) (lf 26894737480) (lf 23794621065) (lf 23794621065)) (node (lf 16792295131284) (lf 12527362665496) (lf 16792295131284) (lf 16792295131284)) (node (lf 111193) (lf 8953903038656608) (lf 111193) (lf 111193)) (node (lf 65399525) (lf 8313701382760462) (lf 65399525) (lf 65399525))) (node (node (lf 24870464137) (lf 16518890971176) (lf 24870464137) (lf 24870464137)) (node (lf 34275683999) (lf 8456777481874462) (lf 34275683999) (lf 34275683999)) (node (lf 34553049761) (lf 14315684667428) (lf 34553049761) (lf 34553049761)) (node (lf 34560929519) (lf 11704633152550) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 68101) (lf 205113) (lf 7330053738222628) (lf 68101)) (node (lf 86569) (lf 17488075881592) (lf 86569) (lf 86569)) (node (lf 10891859525) (lf 14180660314166) (lf 10891859525) (lf 10891859525)) (node (lf 32407669449) (lf 8174200038640648) (lf 32407669449) (lf 32407669449))) (node (node (lf 71179) (lf 205711) (lf 8386548592046128) (lf 71179)) (node (lf 46485135) (lf 17481628449864) (lf 46485135) (lf 46485135)) (node (lf 30253879953) (lf 14595961952328) (lf 30253879953) (lf 30253879953)) (node (lf 8953355324476622) (lf 8174063136557068) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 7089683) (lf 13422886408216) (lf 7089683) (lf 7089683)) (node (lf 6697699689188502) (lf 17475181248536) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 65385113) (lf 14523468636172) (lf 65385113) (lf 65385113)) (node (lf 64874167) (lf 8314938333350926) (lf 64874167) (lf 64874167))) (node (node (lf 41760395) (lf 17480967322678) (lf 41760395) (lf 41760395)) (node (lf 100933) (lf 8739489411272734) (lf 100933) (lf 100933)) (node (lf 117443) (lf 15350796159024) (lf 117443) (lf 117443)) (node (lf 34560663776) (lf 15965777612842) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 43326085) (lf 209221) (lf 8316590553594916) (lf 43326085)) (node (lf 14103628297) (lf 17475185998872) (lf 14103628297) (lf 14103628297)) (node (lf 31863442061) (lf 15421664706614) (lf 31863442061) (lf 31863442061)) (node (lf 29152811) (lf 7331424369671176) (lf 29152811) (lf 29152811))) (node (node (lf 53811851) (lf 217465) (lf 8317829383233586) (lf 53811851)) (node (lf 16380783056014) (lf 34146951294) (lf 16380783056014) (lf 16380783056014)) (node (lf 32939281045) (lf 28507699276) (lf 32939281045) (lf 32939281045)) (node (lf 32409244369) (lf 6907838048785420) (lf 32409244369) (lf 32409244369))) (node (node (lf 55915157) (lf 26212366360) (lf 55915157) (lf 55915157)) (node (lf 16255308313) (lf 14176645848088) (lf 16255308313) (lf 16255308313)) (node (lf 128723) (lf 16247764342798) (lf 128723) (lf 128723)) (node (lf 34559355577) (lf 12253580518420) (lf 34559355577) (lf 34559355577))) (node (node (lf 10069198377856014) (lf 33337176128) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 20746823) (lf 17070925869086) (lf 20746823) (lf 20746823)) (node (lf 27576869) (lf 16247776925758) (lf 27576869) (lf 27576869)) (node (lf 222127) (lf 13492950173746) (lf 222127) (lf 222127)))) (node (node (node (lf 43851399) (lf 203089) (lf 8316178505166886) (lf 43851399)) (node (lf 31319216805) (lf 14178798574632) (lf 31319216805) (lf 31319216805)) (node (lf 8389164252630158) (lf 28506624064) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32823909) (lf 8172551308057612) (lf 32823909) (lf 32823909))) (node (node (lf 27821153927) (lf 217471) (lf 8390124689217604) (lf 27821153927)) (node (lf 48064147) (lf 14589775330328) (lf 48064147) (lf 48064147)) (node (lf 6165082517612825622) (lf 8953900622737486) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 9023792654426288) (lf 7331012589678604) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 40185479) (lf 15415081746462) (lf 40185479) (lf 40185479)) (node (lf 21594306536474) (lf 6415121812836382) (lf 21594306536474) (lf 21594306536474)) (node (lf 48719) (lf 29980442686) (lf 48719) (lf 48719)) (node (lf 66975467) (lf 17617726241812) (lf 66975467) (lf 66975467))) (node (node (lf 30241272465) (lf 16520106008652) (lf 30241272465) (lf 30241272465)) (node (lf 31325523653) (lf 7893828866436136) (lf 31325523653) (lf 31325523653)) (node (lf 60132005) (lf 6483563459385352) (lf 60132005) (lf 60132005)) (node (lf 205077) (lf 16380778830910) (lf 205077) (lf 205077))))) (node (node (node (node (lf 71301) (lf 204071) (lf 5992772710976548) (lf 71301)) (node (lf 10351222039006754) (lf 30107564128) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 104011) (lf 17483245354024) (lf 104011) (lf 104011)) (node (lf 15194165801) (lf 16239307053064) (lf 15194165801) (lf 15194165801))) (node (node (lf 22722974341) (lf 207203) (lf 17616926699562) (lf 22722974341)) (node (lf 11291149) (lf 30102569024) (lf 11291149) (lf 11291149)) (node (lf 30253883081) (lf 55638080) (lf 30253883081) (lf 30253883081)) (node (lf 34288819947) (lf 15964430192652) (lf 34288819947) (lf 34288819947))) (node (node (lf 23798817417) (lf 55658128) (lf 23798817417) (lf 23798817417)) (node (lf 8470687271) (lf 7893826718952472) (lf 8470687271) (lf 8470687271)) (node (lf 31765065) (lf 17486992439408) (lf 31765065) (lf 31765065)) (node (lf 126583) (lf 12116139991054) (lf 126583) (lf 126583))) (node (node (lf 7610840062175368) (lf 26220199990) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 21998972989488) (lf 13765120655390) (lf 21998972989488) (lf 21998972989488)) (node (lf 9022690991124640) (lf 12116929830950) (lf 9022690991124640) (lf 9022690991124640)) (node (lf 34291441343) (lf 13491339560998) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 18092549) (lf 209815) (lf 6486041118662692) (lf 18092549)) (node (lf 14103629349) (lf 10878116183064) (lf 14103629349) (lf 14103629349)) (node (lf 14651005453) (lf 17066889347126) (lf 14651005453) (lf 14651005453)) (node (lf 33483510441) (lf 7330049980126216) (lf 33483510441) (lf 33483510441))) (node (node (lf 40704651) (lf 218023) (lf 8386960908909616) (lf 40704651)) (node (lf 62743183) (lf 16520092639308) (lf 62743183) (lf 62743183)) (node (lf 7895689420968080) (lf 15421669425224) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 15195757105) (lf 5992769489751052) (lf 15195757105) (lf 15195757105))) (node (node (lf 18969802318852) (lf 13770107686936) (lf 18969802318852) (lf 18969802318852)) (node (lf 8668436978551958) (lf 8739488605966360) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 47643) (lf 15349981412364) (lf 47643) (lf 47643)) (node (lf 127609) (lf 6908250634084366) (lf 127609) (lf 127609))) (node (node (lf 79501) (lf 27431573568) (lf 79501) (lf 79501)) (node (lf 28642218693) (lf 7895339352758302) (lf 28642218693) (lf 28642218693)) (node (lf 118467) (lf 16797529073712) (lf 118467) (lf 118467)) (node (lf 199555) (lf 34404384810) (lf 199555) (lf 199555)))) (node (node (node (lf 51726981) (lf 221513) (lf 8319476771639332) (lf 51726981)) (node (lf 14107824649) (lf 13765139533854) (lf 14107824649) (lf 14107824649)) (node (lf 8318658068976780) (lf 17483249024054) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62248619) (lf 8317823746088968) (lf 62248619) (lf 62248619))) (node (node (lf 14038137640068) (lf 201607) (lf 17617735679032) (lf 14038137640068)) (node (lf 17064489) (lf 17484849675360) (lf 17064489) (lf 17064489)) (node (lf 8599858840176788) (lf 15420575760460) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557254377) (lf 17615039779852) (lf 34557254377) (lf 34557254377))) (node (node (lf 76421) (lf 13422887981086) (lf 76421) (lf 76421)) (node (lf 65368759) (lf 28494067736) (lf 65368759) (lf 65368759)) (node (lf 128667) (lf 15348104454164) (lf 128667) (lf 128667)) (node (lf 33481405113) (lf 15964432289812) (lf 33481405113) (lf 33481405113))) (node (node (lf 7824008820896910) (lf 14045667956808) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 54365831) (lf 8741138678726686) (lf 54365831) (lf 54365831)) (node (lf 30722629) (lf 16248963387475) (lf 30722629) (lf 30722629)) (node (lf 206089) (lf 16791485081650) (lf 206089) (lf 206089)))) (node (node (node (lf 9808654857) (lf 218455) (lf 8317827772620838) (lf 9808654857)) (node (lf 24876765833) (lf 17065016619048) (lf 24876765833) (lf 24876765833)) (node (lf 13040393805) (lf 26876088384) (lf 13040393805) (lf 13040393805)) (node (lf 32408721101) (lf 5780426305054732) (lf 32408721101) (lf 32408721101))) (node (node (lf 41754251) (lf 20438861336) (lf 8390126299830352) (lf 41754251)) (node (lf 91813) (lf 10878110940184) (lf 91813) (lf 91813)) (node (lf 126681) (lf 30120409184) (lf 126681) (lf 126681)) (node (lf 64874163) (lf 17616918835212) (lf 64874163) (lf 64874163))) (node (node (lf 41758343) (lf 17064349200414) (lf 41758343) (lf 41758343)) (node (lf 17071671) (lf 7259546749259806) (lf 17071671) (lf 17071671)) (node (lf 114383) (lf 31733923948) (lf 114383) (lf 114383)) (node (lf 26130210416732) (lf 11704364717092) (lf 26130210416732) (lf 26130210416732))) (node (node (lf 22051) (lf 28508259918) (lf 22051) (lf 22051)) (node (lf 31325523593) (lf 14041341788200) (lf 31325523593) (lf 31325523593)) (node (lf 31252071) (lf 11014210853896) (lf 31252071) (lf 31252071)) (node (lf 214297) (lf 16244145182788) (lf 214297) (lf 214297))))) (node (node (node (node (lf 75399) (lf 199987) (lf 8174203796737060) (lf 75399)) (node (lf 48059047) (lf 17074685276272) (lf 48059047) (lf 48059047)) (node (lf 5948486421909898250) (lf 8952246255009832) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 6489131342348980264) (lf 5851894024521736) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 27022140041) (lf 202089) (lf 8317828309491754) (lf 27022140041)) (node (lf 28598821) (lf 34129116224) (lf 28598821) (lf 28598821)) (node (lf 30253883025) (lf 30097326144) (lf 30253883025) (lf 30253883025)) (node (lf 32409243343) (lf 5851894561392652) (lf 32409243343) (lf 32409243343))) (node (node (lf 7329364009621640) (lf 32263446640) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 24878343847) (lf 13764315349016) (lf 24878343847) (lf 24878343847)) (node (lf 56994505) (lf 15349980363784) (lf 56994505) (lf 56994505)) (node (lf 31780407) (lf 5851894829828110) (lf 31780407) (lf 31780407))) (node (node (lf 7612490269927560) (lf 28505369654) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 21998972989488) (lf 16513910210590) (lf 21998972989488) (lf 21998972989488)) (node (lf 54887) (lf 34418281510) (lf 54887) (lf 54887)) (node (lf 9024755801373886) (lf 16377557605414) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 9710085) (lf 219457) (lf 8315628480913444) (lf 9710085)) (node (lf 7661178377) (lf 13764334227480) (lf 7661178377) (lf 7661178377)) (node (lf 28105348749) (lf 13768355516470) (lf 28105348749) (lf 28105348749)) (node (lf 8742248285587624) (lf 7330462296989704) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 44899979) (lf 205173) (lf 8387373225773104) (lf 44899979)) (node (lf 62740111) (lf 28508233806) (lf 62740111) (lf 62740111)) (node (lf 8459670569193616) (lf 8742243827507272) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 15195218481) (lf 7329775639088140) (lf 15195218481) (lf 15195218481))) (node (node (lf 37049607172) (lf 15415080173592) (lf 37049607172) (lf 37049607172)) (node (lf 8739122713) (lf 7895338547451928) (lf 8739122713) (lf 8739122713)) (node (lf 6237280849675981850) (lf 16247763818508) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 13237654830231608) (lf 8316999917668366) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 113313) (lf 55674432) (lf 113313) (lf 113313)) (node (lf 30791801541) (lf 8950870523287582) (lf 30791801541) (lf 30791801541)) (node (lf 120483) (lf 14525359225912) (lf 120483) (lf 120483)) (node (lf 203659) (lf 13492681738288) (lf 203659) (lf 203659)))) (node (node (node (lf 10228231) (lf 216397) (lf 6204154091426854) (lf 10228231)) (node (lf 31317118629) (lf 15414406987806) (lf 31317118629) (lf 31317118629)) (node (lf 6020685853485732934) (lf 8952248134058038) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65918635) (lf 8389841758244872) (lf 65918635) (lf 65918635))) (node (node (lf 18564731638790) (lf 215421) (lf 8390123078604856) (lf 18564731638790)) (node (lf 46486161) (lf 33323808888) (lf 46486161) (lf 46486161)) (node (lf 45591) (lf 8953350598484044) (lf 45591) (lf 45591)) (node (lf 32408707761) (lf 6908250365648908) (lf 32408707761) (lf 32408707761))) (node (node (lf 77335) (lf 26213908510) (lf 77335) (lf 77335)) (node (lf 48583321) (lf 15413596438552) (lf 48583321) (lf 48583321)) (node (lf 32815693) (lf 29974151206) (lf 32815693) (lf 32815693)) (node (lf 8777846451450040) (lf 6907426805663764) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 42286737) (lf 17069324955720) (lf 42286737) (lf 42286737)) (node (lf 10890807817) (lf 16513913380894) (lf 10890807817) (lf 10890807817)) (node (lf 64344805) (lf 34422242926) (lf 64344805) (lf 64344805)) (node (lf 197903) (lf 14318389207096) (lf 197903) (lf 197903)))) (node (node (node (lf 4758337233296296964) (lf 218459) (lf 6274935689863210) (lf 4758337233296296964)) (node (lf 6486041818646664) (lf 14043238668342) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 15192072783) (lf 15420568410176) (lf 15192072783) (lf 15192072783)) (node (lf 32274502860) (lf 6906326220285964) (lf 32274502860) (lf 32274502860))) (node (node (lf 7258857692533894) (lf 26213949470) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 64317093) (lf 7048439709847576) (lf 64317093) (lf 64317093)) (node (lf 108183) (lf 17487014984816) (lf 108183) (lf 108183)) (node (lf 16808995443) (lf 8387368393934860) (lf 16808995443) (lf 16808995443))) (node (node (lf 78361) (lf 17476666063902) (lf 78361) (lf 78361)) (node (lf 17062723127) (lf 8737290388000798) (lf 17062723127) (lf 17062723127)) (node (lf 12391577405141072) (lf 15346766466084) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 130687) (lf 13078754262052) (lf 130687) (lf 130687))) (node (node (lf 87715) (lf 17482447125582) (lf 87715) (lf 87715)) (node (lf 29178038921) (lf 17065010298920) (lf 29178038921) (lf 29178038921)) (node (lf 64869095) (lf 11015016163336) (lf 64869095) (lf 64869095)) (node (lf 213279) (lf 16245755795536) (lf 213279) (lf 213279))))) (node (node (node (node (lf 83595) (lf 210231) (lf 6204153822991396) (lf 83595)) (node (lf 48057991) (lf 17487002139760) (lf 48057991) (lf 48057991)) (node (lf 61710027) (lf 8953895522463784) (lf 61710027) (lf 61710027)) (node (lf 33483510503) (lf 8385168833792008) (lf 33483510503) (lf 33483510503))) (node (node (lf 7048438653193348) (lf 200045) (lf 6697698719199280) (lf 7048438653193348)) (node (lf 50160299) (lf 15420044132424) (lf 50160299) (lf 50160299)) (node (lf 32405562061) (lf 17486992433216) (lf 32405562061) (lf 32405562061)) (node (lf 63299279) (lf 6485213263710220) (lf 63299279) (lf 63299279))) (node (node (lf 7330465535301768) (lf 51191932) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 33200369319) (lf 15413589082136) (lf 33200369319) (lf 33200369319)) (node (lf 65389273) (lf 15343538936844) (lf 65389273) (lf 65389273)) (node (lf 66974455) (lf 8174063404992526) (lf 66974455) (lf 66974455))) (node (node (lf 81563) (lf 16518894641206) (lf 81563) (lf 81563)) (node (lf 38467) (lf 7261745772531742) (lf 38467) (lf 38467)) (node (lf 6381115388755739682) (lf 34418283562) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560926433) (lf 12254925841450) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 39129733) (lf 200005) (lf 8175440747327524) (lf 39129733)) (node (lf 6587435529) (lf 15413601681432) (lf 6587435529) (lf 6587435529)) (node (lf 28105345677) (lf 14043233425462) (lf 28105345677) (lf 28105345677)) (node (lf 8742248285049000) (lf 17615844040712) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 72205) (lf 211321) (lf 8390122004863024) (lf 72205)) (node (lf 62750351) (lf 30120419424) (lf 62750351) (lf 62750351)) (node (lf 108227) (lf 14596231437388) (lf 108227) (lf 108227)) (node (lf 12955628752379952) (lf 6204150601765900) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 76435) (lf 17062862816792) (lf 76435) (lf 76435)) (node (lf 16255315481) (lf 8950869717981208) (lf 16255315481) (lf 16255315481)) (node (lf 113307) (lf 15346492262414) (lf 113307) (lf 113307)) (node (lf 34559356649) (lf 11291507836948) (lf 34559356649) (lf 34559356649))) (node (node (lf 81439) (lf 30115938368) (lf 81439) (lf 81439)) (node (lf 7473132551373956) (lf 8739901728136222) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117349) (lf 15352408875064) (lf 117349) (lf 117349)) (node (lf 207763) (lf 16378899782704) (lf 207763) (lf 207763)))) (node (node (node (lf 37556871) (lf 216399) (lf 8174891259944998) (lf 37556871)) (node (lf 31321313959) (lf 17475991305246) (lf 31321313959) (lf 31321313959)) (node (lf 32132931215) (lf 17066890424374) (lf 32132931215) (lf 32132931215)) (node (lf 32823915) (lf 5850382732893196) (lf 32823915) (lf 32823915))) (node (node (lf 38084235) (lf 210303) (lf 17623911290942) (lf 38084235)) (node (lf 32258740368) (lf 6414433812757528) (lf 32258740368) (lf 32258740368)) (node (lf 48663) (lf 16521182634062) (lf 48663) (lf 48663)) (node (lf 34557239985) (lf 8597100238495756) (lf 34557239985) (lf 34557239985))) (node (node (lf 8138247) (lf 14178131155998) (lf 8138247) (lf 8138247)) (node (lf 17067308306584) (lf 8953343619162136) (lf 17067308306584) (lf 17067308306584)) (node (lf 58043085) (lf 29976772656) (lf 58043085) (lf 58043085)) (node (lf 33356411) (lf 17615041877012) (lf 33356411) (lf 33356411))) (node (node (lf 30241275537) (lf 28507719244) (lf 30241275537) (lf 30241275537)) (node (lf 5911824443228325896) (lf 17475986585630) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62245573) (lf 5779876012365832) (lf 62245573) (lf 62245573)) (node (lf 208143) (lf 16792290388024) (lf 208143) (lf 208143)))) (node (node (node (lf 22720877191) (lf 215393) (lf 7330466860392490) (lf 22720877191)) (node (lf 8175442375036040) (lf 16517139849270) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 15192072777) (lf 17482160576576) (lf 15192072777) (lf 15192072777)) (node (lf 15195756111) (lf 11291505739788) (lf 15195756111) (lf 15195756111))) (node (node (lf 23794622089) (lf 26220240950) (lf 23794622089) (lf 23794622089)) (node (lf 64320165) (lf 7892864646271000) (lf 64320165) (lf 64320165)) (node (lf 126663) (lf 8742247048732768) (lf 126663) (lf 126663)) (node (lf 25580319073380) (lf 8389842295115788) (lf 25580319073380) (lf 25580319073380))) (node (node (lf 9857679021583380) (lf 14044989790248) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 33324575) (lf 7049402587835422) (lf 33324575) (lf 33324575)) (node (lf 24202299617360) (lf 15348108648484) (lf 24202299617360) (lf 24202299617360)) (node (lf 13449173378055230) (lf 16239850215460) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 26497573) (lf 33341671032) (lf 26497573) (lf 26497573)) (node (lf 31327621769) (lf 14595953563688) (lf 31327621769) (lf 31327621769)) (node (lf 64868007) (lf 11703821554696) (lf 64868007) (lf 64868007)) (node (lf 220447) (lf 16386415975528) (lf 220447) (lf 220447)))))) (node (node (node (node (node (lf 9735) (lf 197927) (lf 16799538145390) (lf 9735)) (node (lf 15690632610948) (lf 16522790363232) (lf 15690632610948) (lf 15690632610948)) (node (lf 8177644761352328) (lf 16521172672552) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16267921993) (lf 13490527963144) (lf 16267921993) (lf 16267921993))) (node (node (lf 20573393541) (lf 197987) (lf 8315766725174314) (lf 20573393541)) (node (lf 12867109) (lf 27418204224) (lf 12867109) (lf 12867109)) (node (lf 30253883085) (lf 30120394816) (lf 30253883085) (lf 30253883085)) (node (lf 12885191691914318) (lf 12665895284748) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 28089588361) (lf 27423219788) (lf 28089588361) (lf 28089588361)) (node (lf 93751) (lf 7049401782529048) (lf 93751) (lf 93751)) (node (lf 25473609) (lf 17484844955744) (lf 25473609) (lf 25473609)) (node (lf 65399509) (lf 11291506264078) (lf 65399509) (lf 65399509))) (node (node (lf 24872563337) (lf 22591371304) (lf 24872563337) (lf 24872563337)) (node (lf 66944671) (lf 8738252460682270) (lf 66944671) (lf 66944671)) (node (lf 34553045665) (lf 15352403632164) (lf 34553045665) (lf 34553045665)) (node (lf 34560929471) (lf 12116950016038) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 3412485) (lf 210235) (lf 8315216164049956) (lf 3412485)) (node (lf 6587436581) (lf 17488084270200) (lf 6587436581) (lf 6587436581)) (node (lf 10354461197) (lf 28501901366) (lf 10354461197) (lf 10354461197)) (node (lf 33481411273) (lf 8314937528044552) (lf 33481411273) (lf 33481411273))) (node (node (lf 3938827) (lf 209263) (lf 17616928272432) (lf 3938827)) (node (lf 62743207) (lf 14183630412876) (lf 62743207) (lf 62743207)) (node (lf 32401363601) (lf 8458294947518536) (lf 32401363601) (lf 32401363601)) (node (lf 123505) (lf 8314800625960972) (lf 123505) (lf 123505))) (node (node (lf 47001235) (lf 13424765463576) (lf 47001235) (lf 47001235)) (node (lf 8668436978558118) (lf 7191376222523416) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 47699) (lf 15348102357004) (lf 47699) (lf 47699)) (node (lf 66973415) (lf 6204150870201358) (lf 66973415) (lf 66973415))) (node (node (lf 42284685) (lf 26886312000) (lf 42284685) (lf 42284685)) (node (lf 5840188786643076100) (lf 13765134290974) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117411) (lf 15352406777904) (lf 117411) (lf 117411)) (node (lf 17695061958880) (lf 16240655521834) (lf 17695061958880) (lf 17695061958880)))) (node (node (node (lf 51714693) (lf 214345) (lf 17617730436132) (lf 51714693)) (node (lf 7663276553) (lf 11566116261918) (lf 7663276553) (lf 7663276553)) (node (lf 8318658068976836) (lf 16521176342582) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62773995) (lf 7331836686534664) (lf 62773995) (lf 62773995))) (node (node (lf 38083205) (lf 219513) (lf 8319478650687538) (lf 38083205)) (node (lf 16380783053966) (lf 16522776993888) (lf 16380783053966) (lf 16380783053966)) (node (lf 8600134121530564) (lf 17483254791244) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409244337) (lf 7330050516997132) (lf 32409244337) (lf 32409244337))) (node (node (lf 40184453) (lf 17476664491032) (lf 40184453) (lf 40184453)) (node (lf 10985778093510680) (lf 15421656842264) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 108187) (lf 34418269198) (lf 108187) (lf 108187)) (node (lf 34559349465) (lf 12665897381908) (lf 34559349465) (lf 34559349465))) (node (node (lf 5155429569463331854) (lf 42793024) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 54366919) (lf 28495640606) (lf 54366919) (lf 54366919)) (node (lf 30726757) (lf 34418293822) (lf 30726757) (lf 30726757)) (node (lf 198921) (lf 14317583900722) (lf 198921) (lf 198921)))) (node (node (node (lf 43855495) (lf 209233) (lf 17616925650982) (lf 43855495)) (node (lf 24874666633) (lf 28498272296) (lf 24874666633) (lf 24874666633)) (node (lf 8389164117101710) (lf 15420031537216) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 28625485) (lf 8313288797461516) (lf 28625485) (lf 28625485))) (node (node (lf 41755279) (lf 219519) (lf 8319482677219408) (lf 41755279)) (node (lf 63794867) (lf 7892177451498520) (lf 63794867) (lf 63794867)) (node (lf 111315) (lf 17482429036622) (lf 111315) (lf 111315)) (node (lf 9023792653377712) (lf 8175437526102028) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 48050839) (lf 15419376713758) (lf 48050839) (lf 48050839)) (node (lf 21594306532378) (lf 11566095290398) (lf 21594306532378) (lf 21594306532378)) (node (lf 65119) (lf 27959273040) (lf 65119) (lf 65119)) (node (lf 34157225194) (lf 8317825356701716) (lf 34157225194) (lf 34157225194))) (node (node (lf 15414813339792) (lf 17069861826636) (lf 15414813339792) (lf 15414813339792)) (node (lf 27030030985) (lf 8738253802859560) (lf 27030030985) (lf 27030030985)) (node (lf 118375) (lf 7327988395808776) (lf 118375) (lf 118375)) (node (lf 206101) (lf 34409627710) (lf 206101) (lf 206101))))) (node (node (node (node (lf 83589) (lf 207143) (lf 6203878945082404) (lf 83589)) (node (lf 10351220159693830) (lf 30115952736) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 20748875) (lf 8459665042096168) (lf 20748875) (lf 20748875)) (node (lf 16267907625) (lf 16376746007560) (lf 16267907625) (lf 16267907625))) (node (node (lf 27017941637) (lf 209251) (lf 8316591358901290) (lf 27017941637)) (node (lf 28595749) (lf 32250060864) (lf 28595749) (lf 28595749)) (node (lf 32401366729) (lf 34146942016) (lf 32401366729) (lf 32401366729)) (node (lf 32409245391) (lf 16239308101644) (lf 32409245391) (lf 32409245391))) (node (node (lf 28093784713) (lf 55674512) (lf 28093784713) (lf 28093784713)) (node (lf 8470160935) (lf 8456776676568088) (lf 8470160935) (lf 8470160935)) (node (lf 23368217) (lf 17488066181240) (lf 23368217) (lf 23368217)) (node (lf 31780467) (lf 12665895809038) (lf 31780467) (lf 31780467))) (node (node (lf 7612490269928596) (lf 13768365740086) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 21998972989488) (lf 14039999610910) (lf 21998972989488) (lf 21998972989488)) (node (lf 9022690991120544) (lf 15348109172774) (lf 9022690991120544) (lf 9022690991120544)) (node (lf 9024756340350174) (lf 14315973287974) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 5511685) (lf 211265) (lf 6697147352768548) (lf 5511685)) (node (lf 7663276583) (lf 11565310955544) (lf 7663276583) (lf 7663276583)) (node (lf 14649952781) (lf 24460165174) (lf 14649952781) (lf 14649952781)) (node (lf 32407655081) (lf 8315212405953544) (lf 32407655081) (lf 32407655081))) (node (node (lf 44898955) (lf 219505) (lf 17617733581872) (lf 44898955)) (node (lf 50157223) (lf 17069848457292) (lf 50157223) (lf 50157223)) (node (lf 8458639374389392) (lf 16521181061192) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 15195755057) (lf 6203875723856908) (lf 15195755057) (lf 15195755057))) (node (node (lf 18969802318852) (lf 14044985595928) (lf 18969802318852) (lf 18969802318852)) (node (lf 8668436843023510) (lf 13764328984600) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 63059) (lf 14312463441932) (lf 63059) (lf 63059)) (node (lf 16271069753) (lf 7330463102296078) (lf 16271069753) (lf 16271069753))) (node (node (lf 42281613) (lf 27691621440) (lf 42281613) (lf 42281613)) (node (lf 30789702341) (lf 8458289310373918) (lf 30789702341) (lf 30789702341)) (node (lf 118435) (lf 34415140912) (lf 118435) (lf 118435)) (node (lf 199939) (lf 12255731147824) (lf 199939) (lf 199939)))) (node (node (node (lf 6907426824589445) (lf 200011) (lf 8389845516341284) (lf 6907426824589445)) (node (lf 23800925861) (lf 14040017442846) (lf 23800925861) (lf 23800925861)) (node (lf 8318657665534092) (lf 8459666921144374) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 65920747) (lf 8388192490790920) (lf 65920747) (lf 65920747))) (node (node (lf 73231) (lf 211325) (lf 8317830188539960) (lf 73231)) (node (lf 29647401) (lf 17074680295536) (lf 29647401) (lf 29647401)) (node (lf 8600133718083732) (lf 8952251086848076) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32408720049) (lf 6274931663331340) (lf 32408720049) (lf 32408720049))) (node (node (lf 55913093) (lf 12528863702046) (lf 55913093) (lf 55913093)) (node (lf 24878338713) (lf 17483241159704) (lf 24878338713) (lf 24878338713)) (node (lf 8811378329097370) (lf 34418272276) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 9024343486091480) (lf 16239310198804) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 7824008820894862) (lf 28506687048) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 102985) (lf 15414401744926) (lf 102985) (lf 102985)) (node (lf 30722597) (lf 16799286225004) (lf 30722597) (lf 30722597)) (node (lf 208137) (lf 34406481970) (lf 208137) (lf 208137)))) (node (node (node (lf 9291426234108932) (lf 221527) (lf 8319477040074790) (lf 9291426234108932)) (node (lf 31321318057) (lf 22586390568) (lf 31321318057) (lf 31321318057)) (node (lf 15187877453) (lf 17481623703616) (lf 15187877453) (lf 15187877453)) (node (lf 32408718029) (lf 5850795049756684) (lf 32408718029) (lf 32408718029))) (node (node (lf 54337163) (lf 21917409304) (lf 17623916009552) (lf 54337163)) (node (lf 91797) (lf 8947708622027800) (lf 91797) (lf 91797)) (node (lf 111255) (lf 17484867501152) (lf 111255) (lf 111255)) (node (lf 65922739) (lf 8316587332369420) (lf 65922739) (lf 65922739))) (node (node (lf 48053911) (lf 17068644167710) (lf 48053911) (lf 48053911)) (node (lf 17071647) (lf 14591119085598) (lf 17071647) (lf 17071647)) (node (lf 130783) (lf 67190867) (lf 130783) (lf 130783)) (node (lf 26130210412636) (lf 12116681580580) (lf 26130210412636) (lf 26130210412636))) (node (node (lf 26147) (lf 15420862808142) (lf 26147) (lf 26147)) (node (lf 31327621829) (lf 28498231336) (lf 31327621829) (lf 31327621829)) (node (lf 29150791) (lf 6202225919532040) (lf 29150791) (lf 29150791)) (node (lf 218393) (lf 16793901000772) (lf 218393) (lf 218393))))) (node (node (node (node (lf 83591) (lf 205107) (lf 8314941286140964) (lf 83591)) (node (lf 60641959) (lf 17074693664880) (lf 60641959) (lf 60641959)) (node (lf 54368971) (lf 8742239532539944) (lf 54368971) (lf 54368971)) (node (lf 6489412817325690920) (lf 6203737748031496) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 27022144137) (lf 204137) (lf 8389846321647658) (lf 27022144137)) (node (lf 28598797) (lf 14045654587464) (lf 28598797) (lf 28598797)) (node (lf 32401366673) (lf 17484844941376) (lf 32401366673) (lf 32401366673)) (node (lf 63299303) (lf 5992632050796556) (lf 63299303) (lf 63299303))) (node (node (lf 7330463521249416) (lf 33328799864) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 25684176551) (lf 14039194304536) (lf 25684176551) (lf 25684176551)) (node (lf 65385173) (lf 14527762571272) (lf 65385173) (lf 65385173)) (node (lf 33353331) (lf 5992632319232014) (lf 33353331) (lf 33353331))) (node (node (lf 79387) (lf 15417633194038) (lf 79387) (lf 79387)) (node (lf 42966741040) (lf 17063668121630) (lf 42966741040) (lf 42966741040)) (node (lf 58983) (lf 12117466701866) (lf 58983) (lf 58983)) (node (lf 8989227831901374) (lf 16789874468902) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 18098693) (lf 220481) (lf 8385997225615396) (lf 18098693)) (node (lf 14107824679) (lf 14039212136472) (lf 14107824679) (lf 14107824679)) (node (lf 31863445189) (lf 14595957233718) (lf 31863445189) (lf 31863445189)) (node (lf 8460291869348008) (lf 8174887233413128) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 44906123) (lf 207221) (lf 8317829114798128) (lf 44906123)) (node (lf 50155151) (lf 17070116892750) (lf 50155151) (lf 50155151)) (node (lf 58963) (lf 8953350061613128) (lf 58963) (lf 58963)) (node (lf 12955629021876304) (lf 8314938064915468) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 37050395140) (lf 15419375140888) (lf 37050395140) (lf 37050395140)) (node (lf 16257413687) (lf 8458288505067544) (lf 16257413687) (lf 16257413687)) (node (lf 114397) (lf 16385202773004) (lf 114397) (lf 114397)) (node (lf 13237654827085880) (lf 8317824551395342) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 76429) (lf 30089969699) (lf 76429) (lf 76429)) (node (lf 28642216581) (lf 14596219378718) (lf 28642216581) (lf 28642216581)) (node (lf 124611) (lf 15349992946744) (lf 124611) (lf 124611)) (node (lf 204035) (lf 14317315465264) (lf 204035) (lf 204035)))) (node (node (node (lf 6036999) (lf 218445) (lf 8315216432485414) (lf 6036999)) (node (lf 24876765863) (lf 16513918623774) (lf 24876765863) (lf 24876765863)) (node (lf 6020121941324106766) (lf 8742241411588150) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 61707947) (lf 8390116636153864) (lf 61707947) (lf 61707947))) (node (node (lf 18564735573514) (lf 217469) (lf 17623909718072) (lf 18564735573514)) (node (lf 63267497) (lf 17488070900856) (lf 63267497) (lf 63267497)) (node (lf 42567) (lf 17069843214412) (lf 42567) (lf 42567)) (node (lf 34557252305) (lf 7330462833860620) (lf 34557252305) (lf 34557252305))) (node (node (lf 8139287) (lf 13765814292510) (lf 8139287) (lf 8139287)) (node (lf 65368745) (lf 8952244107526168) (lf 65368745) (lf 65368745)) (node (lf 59095765) (lf 28364587050) (lf 59095765) (lf 59095765)) (node (lf 9024343482937528) (lf 8314939138657300) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 59064991) (lf 26894727240) (lf 59064991) (lf 59064991)) (node (lf 14112033289) (lf 8953344424468510) (lf 14112033289) (lf 14112033289)) (node (lf 61196997) (lf 34423815796) (lf 61196997) (lf 61196997)) (node (lf 200975) (lf 15967656661048) (lf 200975) (lf 200975)))) (node (node (node (lf 9293627408781830) (lf 207763) (lf 6486041923969066) (lf 9293627408781830)) (node (lf 8175442375036068) (lf 14180677622838) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 13040392777) (lf 16520084232256) (lf 13040392777) (lf 13040392777)) (node (lf 31871060172) (lf 7328538688497676) (lf 31871060172) (lf 31871060172))) (node (node (lf 19499129481) (lf 26216570920) (lf 19499129481) (lf 19499129481)) (node (lf 94885) (lf 7189177199251480) (lf 94885) (lf 94885)) (node (lf 114375) (lf 33341634680) (lf 114375) (lf 114375)) (node (lf 16808995429) (lf 8177086793555980) (lf 16808995429) (lf 16808995429))) (node (node (lf 7656974857) (lf 17480961031198) (lf 7656974857) (lf 7656974857)) (node (lf 17062723103) (lf 11566111019038) (lf 17062723103) (lf 17062723103)) (node (lf 12391577405141072) (lf 15347303339044) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 13449173917031518) (lf 13491071125540) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 91811) (lf 30120429152) (lf 91811) (lf 91811)) (node (lf 31325522569) (lf 22581116968) (lf 31325522569) (lf 31325522569)) (node (lf 61198023) (lf 7328538151626760) (lf 61198023) (lf 61198023)) (node (lf 215327) (lf 16795511613520) (lf 215327) (lf 215327))))) (node (node (node (node (lf 99979) (lf 213303) (lf 6274522567693348) (lf 99979)) (node (lf 60649127) (lf 17487010528368) (lf 60649127) (lf 60649127)) (node (lf 54367883) (lf 17477328762920) (lf 54367883) (lf 54367883)) (node (lf 33481412297) (lf 17614233421832) (lf 33481412297) (lf 33481412297))) (node (node (lf 7048439726935172) (lf 197999) (lf 7331017421516848) (lf 7048439726935172)) (node (lf 46487183) (lf 16519555768392) (lf 46487183) (lf 46487183)) (node (lf 30253882001) (lf 33318563904) (lf 30253882001) (lf 30253882001)) (node (lf 66969323) (lf 6696319497816076) (lf 66969323) (lf 66969323))) (node (node (lf 75283) (lf 34142494846) (lf 75283) (lf 75283)) (node (lf 25683650215) (lf 16513104904216) (lf 25683650215) (lf 25683650215)) (node (lf 59093657) (lf 29972568076) (lf 59093657) (lf 59093657)) (node (lf 65400551) (lf 8314800894396430) (lf 65400551) (lf 65400551))) (node (node (lf 79507) (lf 17068650459190) (lf 79507) (lf 79507)) (node (lf 101059) (lf 14595414069278) (lf 101059) (lf 101059)) (node (lf 118501) (lf 15349185540144) (lf 118501) (lf 118501)) (node (lf 34559353569) (lf 12667242704938) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 43324037) (lf 202053) (lf 8316178236731428) (lf 43324037)) (node (lf 14105727525) (lf 16513113317400) (lf 14105727525) (lf 14105727525)) (node (lf 29717011085) (lf 8950873744513078) (lf 29717011085) (lf 29717011085)) (node (lf 120427) (lf 7330599735944200) (lf 120427) (lf 120427))) (node (node (lf 18427023725572) (lf 213369) (lf 8601228238968880) (lf 18427023725572)) (node (lf 13080367549582) (lf 32267903088) (lf 13080367549582) (lf 13080367549582)) (node (lf 124627) (lf 15421670473804) (lf 124627) (lf 124627)) (node (lf 32409246441) (lf 6274519346467852) (lf 32409246441) (lf 32409246441))) (node (node (lf 55913107) (lf 17068642594840) (lf 55913107) (lf 55913107)) (node (lf 8739115545) (lf 14596217805848) (lf 8739115545) (lf 8739115545)) (node (lf 114379) (lf 15347297571854) (lf 114379) (lf 114379)) (node (lf 34559356601) (lf 11428946791444) (lf 34559356601) (lf 34559356601))) (node (node (lf 10069194215795726) (lf 32255041600) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8036082504795268) (lf 14177451154462) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28627557) (lf 15972897443896) (lf 28627557) (lf 28627557)) (node (lf 208131) (lf 16791216646192) (lf 208131) (lf 208131)))) (node (node (node (lf 39654023) (lf 218447) (lf 8315628749348902) (lf 39654023)) (node (lf 31317118601) (lf 22586359848) (lf 31317118601) (lf 31317118601)) (node (lf 8389164252632262) (lf 8953897401511990) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16806894157) (lf 5991120222297100) (lf 16806894157) (lf 16806894157))) (node (node (lf 27821153931) (lf 211867) (lf 17624179727422) (lf 27821153931)) (node (lf 91699) (lf 10878095211544) (lf 91699) (lf 91699)) (node (lf 60999) (lf 8741145121177678) (lf 60999) (lf 60999)) (node (lf 9023792654438608) (lf 17615845089292) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 14433815) (lf 14182426123294) (lf 14433815) (lf 14433815)) (node (lf 16541227) (lf 17062863892504) (lf 16541227) (lf 16541227)) (node (lf 113365) (lf 28366684210) (lf 113365) (lf 113365)) (node (lf 64123) (lf 7330463907602452) (lf 64123) (lf 64123))) (node (node (lf 42283665) (lf 28507674691) (lf 42283665) (lf 42283665)) (node (lf 5912387942937561096) (lf 12529510149160) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 62245541) (lf 5850244757067784) (lf 62245541) (lf 62245541)) (node (lf 198933) (lf 34408054840) (lf 198933) (lf 198933)))) (node (node (node (lf 27015844487) (lf 217441) (lf 8174891796815914) (lf 27015844487)) (node (lf 8175442375035016) (lf 17066895667254) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 11829656495364168) (lf 28508200000) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 15195754063) (lf 11428944694284) (lf 15195754063) (lf 15195754063))) (node (node (lf 28089589385) (lf 37781539) (lf 28089589385) (lf 28089589385)) (node (lf 84629) (lf 8737289582694424) (lf 84629) (lf 84629)) (node (lf 102039) (lf 16522771751008) (lf 102039) (lf 102039)) (node (lf 25580319861348) (lf 8390117173024780) (lf 25580319861348) (lf 25580319861348))) (node (node (lf 9857679021583368) (lf 28505362472) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 17062194719) (lf 7190140077239326) (lf 17062194719) (lf 17062194719)) (node (lf 34553051857) (lf 15349182394404) (lf 34553051857) (lf 34553051857)) (node (lf 34560931575) (lf 16377289169956) (lf 34560931575) (lf 34560931575))) (node (node (lf 10280713976038404) (lf 55658108) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 31329718921) (lf 7895340694935592) (lf 31329718921) (lf 31329718921)) (node (lf 60657319) (lf 12116138418184) (lf 60657319) (lf 60657319)) (node (lf 198949) (lf 16798732839016) (lf 198949) (lf 198949)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x722802a71f8bb68ac86be716441b0f483fd0fec88670c841a716851e726850e71a84b61519c461169c9636785567278be232285526f8815202c851a6f383fa0fd802a71f83d213d9ca2374861a2ce911e41690223df84261708011186cba61cd9c8e2228cf113dc4b62219c321519c4611485f672044b72219c3212d9c46151855e71a850e71644b72219c321069c5a12d851e72644b71069c5a00a9c7e2219c320f4850e1469c6a6f385521559be27278c8a2f8a27a4039012465919a3ff911212d9ca22e78dd20ff800a2ce44b72219c320f49a2e68c87862ed83fe2e88cee2229c8d106c88670c83ea14e9c6a149852a8a89bcd00ac02a8b29c6900ac02a2219c328b49bce14e851a716402b00a844a2219c32722841a7258b8a12d900643b908617584f68ad9c9a14d9c5a1469bce7298da633a8846222a26912dc88670c83d2228441b11285d672084b6711861a8c4888670c83d210684162f880b28bc402b8b585d6720888670c845271184867258bf200a83ee68b9a328c29c9a8c38d9e2e98c6e29085e23a98e7a16e86423398cea1f28c962b08192224402b0fb8dda191802a11162d72219c328b5a2ea71662d71759c828b5a31340391963ff888670c83d217885de7289bee2e7806a0ff630f3678ba62fc84b631a630b2219c321759c821149c468adc88670c851e8ad48a322883fd2c1c9d62768b058c1ce428c0ca423188ea98b5c88670c853614e9c4672284528b562ff1cd885e1d5626b89a9c8d8bed0ee42162f74058ffd8bcdc9e1569be18bbc8722a762eb146a2d26f362e72fa8b758b8c79201147531cd875100ac02a17462cb0fb888670c8526143852a6f39c5a8a8dc9a45cc15e8a848a301a80622289bed1e1cbb62219c32012807201a80627239bee6f3873e26287853e0ca2a28140d303484453accf8245c4ea33a889da3ac512b45d91293e8cd823394f634668fa13d5cf560044f5f3d78011221cf6271a83e28b288858b5c3d6186841a1058be202c9c9e15a9be1221cf6271a83e268b9a3217f9bee221805e01b9bce723a2d672685168b862d7222a2d5221cf6271a83e268b9a322219c9a14b85166f3a2e3716a2df05783720d681721428caa2a7488717f9bee2219bce18085da17b9ca271f9c828b588462229c8e2e6a2db3d68fc58b5da2e68c8ced459d166466912533bc3720d68c9233b62d30d99c118b3c73e1e1c88a1e14fc71cd8b9a1d5488717f9bee3d89c6a1449c5a0f88c9a1769c7e0918cee211850a052826a05f8fc645d8fa521bc88621b8a9d8b2cb422ef9c9a14b85166f39c5a409c15e1424fe346590253e2c2fe3e28fe18b1ca9222662c337e826a3a3cf7a45b4e7b2fc844631a80ce0348e8e39e8a058afc73e1e162bb0348a0545ad0823dcd14a45a4f5b0918dd20f790764208f5a3dc90263f2916a1718df68a7c67a0995017465900d3dacf6a40562932ce8f824474c933248c962a74f633d8a2923d8a2b61afa29d8adc5367164f633d8860272862b37298c9a3698ce540bcf7240b5047409919641162af1cf809a2f2877d8aacb6233962a71cf809a2f287818a8cc9a1424f633d89c453f3c3d61064f7b3de8fcd3d8cf628a7c5da71f4f630f585fe6fb85ee7208246374861617190263d690764588f6232b9c8e1cd8b9a01b8df61d48e5a397879e7259ca636c8c753d8c5ee72086160f58dd217f9bee09185c640a8f62404844a1329c962f584198a6d0128a5d19a40a62931519c89205c3de11b861620548a36f3835e7044817205800e17148972288a72225628f20d88998a2ca2a8a1cabe26562833e9907f45d907d32bc3e20268bca103417332b817214251173da91162ce627f2ab8a262c54ceb33a8b4233c627b0f680b2107627746f8fe5578c68219b8686578627319d868a582626f02a8bd6107626b1cd80721d5626713e84ea2ec8c65898c72a894d18246190652c1cad62c28b063c78a9222f574789496d25d28c165d1625f46290934569091896cad628d894a2c5625757095d230495d5070c1c2806625389496ea30496e5894cc1a30797a531ecdae31dcc7a2cf8c75888cad625d8a262815c37119844e70d601b0ce83916d2cada88847e70f583d20f6a0191f2c7e61f28a056d1db4a6d18a05695da566968a05893e24235261ff87f83a2892c34a01148172f58421202c8162758809891cf0e3d362433288c9e2a7623f291832130dc33e0d0804530ccc362c98c3105dc34a05d623b46990f588dc83e23362330f883e613d50bf2b78a063bf8a9d3c5cade2818f162a74f873e190bd88bc6aa0a5832126ec9c626e8ef188acada1e3882e24288c1889cad6246a2231e388c9887cad624c8ab22c4621b0bfa2173f991be3f562131a98a4a0c9620f2b483323b08386882cef20cacff644191cd0c5c32a2778315881c16e14262032f48c8a34361ff0b483460e861fb2ea8c6587dca2219e8e6987cc6e687a61ef0ce839587ac2be0e061e72858ae9056c15a0588a9d) (ReplayFast.packedGroup 6 0x938cac20648375937c81e21849973838995879ca162b182fe8e1a1e5936c82e22664d73158e9d8cfcade1c2a33d934c07604c64cf2a98eba38891a1932c2b218964c72af818e0a78375930c18201164bf2b6878e28164bb3ba8eba3d28eda3158de63aa64b74148fe906dcae206d644f2b58ab224c8b15423e44e42364b346c90af44190ad8e6cad68e6626b38e86b2440cea63ab8e0245c4fdb2b1a26a44090fa44191864638fda915ca221a280da307a4552bccac62bc64af25381260c689fe20451a328491a192ac67638a8e69929cebe68c642f0aba42d928cab2243888d468d1a23b6640b1a5a409927ccae182649b2b482ae0e0649723887c1886c0da88664938e082fd3f9c9aa3f9648f39e871d922d05e1c96487461908d920cfda46190661c8647f269a239915e4560bf647b0b183b204983198ffcace8ff647707382358ffcec28ff647339b917a46ed1be2b391ba3bc63132b7a31191bcec22b386f638d8ef16f8dbe226a89a6882646b1ac8ea1919ca123b086fa6f8646319da45f38a8e6d916cae2916461b2b8870a186645b1c383958fecad28fe4fe72b4872a417906646f91863f991820e0a4572718e6d1f0c78a1f0645335e9182913d186454644b19985a61ca644738e8ea590cc5b208c640f1bb8e221a08ad20ab8a2290ca40d3ddc01243b8f758e3cad28e363630ab82f987acad21bfa1e9714c78e8d85c3b27f831942cdcaa70e845a714430346f90b10bcc30226a82f1910e382419488b25d888990fd10a90ed06e1cb5157456915590dc9de2808ea590cd1be417917a3f5872a39b84960bf642f3af8e2290763732b4a37190ac69637651a339a864f19391a1909c6de0ab87223f79c69908dc7e418641f1bea20b2b3a20988ecace88e641b09e829a01164170a9a375904cd363d463bf2b18aa63aea3bd903cfe646e83822998ef1193d1a645f464b1928a02193620b8828381902c28a0b3a40728c831d900ca3e8e7c2ce1a5a39d8ffce221b8a2398fec3828fdcfde1ca63f339e87258fbcc360dd63eb04380f60115a332b18a122a99a318a2c9768a263e7291831d40fc6221b2903e414d1a641463e301d819940ed1be40e63df34fa3d58bae2ea0c563db8ac9179434d1be43489c98f5ce463938b758f4c6e6403a3458a1c9768a1627f299a27d8f3c9760a28a3226563cb3798e698f1cad62518a362c450733578e6d41bd07241b63c347290bb45690b98decad21bfa3798efcef28ad8af18eec9522c763b7286a3b33048e6d8ebc0c604e63a72b583ae8e94aeb28388fa2ba63ab05680458e9c2de1c0a1ed8e8ca4a3a98a028e7c2860c7639b2ac893a2c4637b3aea37a87a63971b285be194639333d85898c8d05e41a91be4418fe6440a3220e0638f89a82ae44283823fed0723fe638b2ac893e2c5504346190418e1d0fa8e0d1863f6637f2ada34d8dec32a89f637709f80458dcd00e0e0636f46991a23b7636b417906a46f91063f991020e08a5a2bc63671ba9ca28a84e7b39e91b98d8cd3222f635f0ac86f28d762f38bc8fe58d7ca162b183328cc83818d6ceca3b18b758b4c97e3b18de13fdcff68b487258d5c706194635325d8aba265634f25d89958d2c1922b0891620b88918d1c2be71a4d6b2a98ac641790f246787262bd8d6a3b763432e98ce58cfc2de8ca498f25d898d8ced10644063370f18b198cce2160be632f0ab9c698cac3aa87b63272b7870e051cd363ca41430508016051517331191718c8c9aa2bc631f16f86a61c18dd98c6cd3e3508b758c5ce023828b758c4cd363c74d273af8ed9346cd1a3498b758c2ca4a0c75be32b39be18bcd1be43c5be32bc90f246f8fe646e9be18bac0f60438c35727ca4a447434b2b39c9d070c2da07041b70d281b60e462d71c891028b4d10641a62cb2908c563ab62b743ca2b346f91b98a8cace38d86ea3bc627f2b38e361bf8ef189aca162bc623b3bc9ca346e91be4178721727caa633b9c4646889a646990f62bc5c8f38d86ea71142830a082720115c8b1e38811720da2e3b65c7f46991a171acad21b783320e05c5b1788651711cace3ae8cee3bc9bef46891a64705be30e089c63bc5bcf0b1831d68cceda2bc9a2f88e91a145cce3a2b78c3a2dd8eca3468f1d447c2ce0c750873798ed940ad1063fd50274409106463500f1c88fdf3f98e7b46f905d376c2ce394865133cc6e619b9fa133bceba3b64c972b5a27d2ffce3a3838a2e3a948a328a8abe264488b2ae875a26447cb1a18a220bf4787039864740391963e346432ff8bfa281461b3948f21034c3e62ff80d1001c88670c800671a850e14a85267169c9a6f384f70fa917112dd18e0ffd1063f743fb2e98c690f4cbae1f28c7100ac3ea40940070fe9c8a00a9c7e2219c320f484b67288b9e37486be716853e14d85426f89c4672780b21878be2109900e40491964668ffe40a85c600182460ff9bee11485f272044b712d9c9a2219c3268b9a321479c5a0faa2de14c9bcd12dc3fa)) (q (ReplayFast.packedGroup 6 0xcca5cd9a3c47a853668b3168ea1947c2be94766874678ed19a0cebe436518f3df918d911cf36911667f3fe919199ec18a0dd66778ce8af199cc6aa0c5666f0b2813999ac7b630185ae13f666723489fa20466631e388bd997c102996c2ca0c6636b2aea3522648de61d2a369995d0ee921a369994c3be049831598bc94298b664f2768a020c6664b280831d991e4e225081922a58899990c78a8c846b72928c5a1ad8ead98fcac2064a34a20ba63b1e08bba22666370e8a63307681e2011662f064889998acc1e9186627244a55720ba555988cf3238e8ead987d122309510338e9101986c1220c566170b181b60708281984ce3a3c7660f27589fe0c8660b38da539981cc522dd66032f2a2bd97fc2c60c965ef0a1a5ed97ec6f297dc33294164fb0b2a4f997ccc0639849e72798a9d97bc6b20c565eb03084ed979c74a379898d978c9fa23365df1c28395976c9762a789920dd808e21ca1e9975d0ba4728ef9974c07a0dd65cf1bea499972c08e1df48ab22aa3c23bb65c70558199970c9462ad8a362c565bf0ce82de1c0839596ec2de806658f0b78e521c286511f1ca1e379899e1d287c696387b996dca9222765b3020813596bce521c28f2d8f2e3ca8d3651f0cca51d96aca2a0a88889969c9c639a65a31a4a42d967c70290b659b39285ce378627f0e08a663bc61eb056819970de2768aca27e87a4d1f2899c3520ec83a34788bd965cd1e2dd44b795d84b6917652f01e81350b5c2d694b657b062a579964e57612da1f5963c9c239782fd962cec2961ce223bc645f19ea45d960c78e230657f062804595ec83622465770ac867a0bf6573388a3bd95bc78a22b656b30990df4379125959cbb63aa656328e8f3e2c851bf0b891bd957c1d6231655b07582358ddc5b6064823a03e81128dd655734e88c58ddc82e2b081928d28c3622682320dd8cde06fa3761e063ef2b081928fb62b78ad8af1951c1c207d8182063a545945e516806654b0708abe9524f8722a8d6e3e1915d954c20e953cab68fb654b931837607d8182951e01a950c2d2011653f388a53b3ae8ef194dc19e16a822594cc9de806652f172825194acbc21df652720b88bd22cc19e1e288b1948cab62c5651f3b086f2882651b0b48251945c19e22b65133dd90e1939cbae1df642f10a86598dae42e398633743ba3368da874a379899d92bcf563ef646740985c590bc9be1ed636b3048e718cde48643b8c121ed89be39b632320788a98bfc98e8d382a61df627310a864989bcd0222a626b3d78f9188bc78e200620f01e808226461ff0b89c530318a0570dcaae2c451bf0b58045440cf3244051a70eaa4e5468ca4a89a519b2a991a1465cac68da51872b1a321460cae287f5177291a4ad45cc33290b515b0cca465453cf3245c514b1bea20d44fc91e714513b2b5a33544dcb928bf511b1a0a271444c46270d510711ca26d2beca3288b43872b48385105c3d610545c72b18af90f7c3de171441f0f5841d109c3d6109474f1cd874d1d5c7361d548af2b288ad2bdcac62bd4ef32b38ef10e3cad20e3437f2b4837d0e2cad20e24ef72b38ef53bbcace3bb48b32b288b122acaca22a4a6b4418a693dfd1063df509744190953d9d1763d94f9745d8f95437d19a437482b46688293d7d19a3d7507b46690793f0d19a3f0510f466913942ad15a42a509f461909d43bd18646050d746990d5429d1a642950db46f90d9413d1be413505b416914d43ad05a44d50cf41690cd422d05a4224fb743b8fb53e6d0ee3e6504b45290493f2d14a3f24b3b4658b393d5d1963d550e7465913d3ead1963ea4b3b4438b39438d11a2ce50df4448b3929ad0ea29a50db4388a69435d0e629a49cb43789c9427d0d62724f7f43689c920ad09e20a40133df80113dbcf6e0044f673d98011943ce22907cec20cca41d942cbd6108c3d61084aeb2b18ae9941c2be0e0cad20e04aef2b18aed940c33a0e982c60e54efb2b38ef987dce2a87d61f32b4a1f18e2cad68e2647b291a479900c3c29005c9f1a99c9d228c9762284fc701b8fc58c1c6a28c141c32b881c1806cae280662372b6a2351ddc73e1dd47831cf8781378c97e37862070faa205094c982094440f0f8840d111c3e61114b1f2b58b1d2c6cad62c64b172b58b152c4cad62c4499f25d899d264c976264499b25d8999210c746210477b1cf87791dfc73e1df48c32b688c12c8cad62c8450b0fa8509231cada23148bf2b688bd232cada23248cf2b688cd3cbcade3cb4f1f2b78f1d3c9cade3c95c332219c31174c3ee17462130b3a2110e7cae20e761ef2b8a1ed0e4cae20e443972b883950e6cae20e64f232b78f213cacade3ca644f28da44d8b4ce468b441730fa8171887ca3688764ff0ef818e060a4fb01182820b083198eecab62b583c68ee64f7020889193cca423158ea993bc2560dd43a32b883a1051cade1b581458cacae20b787028ca64eb2b8a329265ca2e2af89760a88995939cae2070818207b80460b4a019) (ReplayFast.packedGroup 6 0x57a95fa238a7b16c1cade2b58ae253794e2523a8165345a6f2ec9a6d6a6c9f62749a9a0d883216a6cade2b58ae20f3822e36b8f4969bc4d601f840d69ac4bea0b5a67311a8361789a6327c8ade27d8ae29ff4c473119a5a69487166939a726948ade2b58f463d2a832a09a8363968d4e3648db26989a6a1809a6e6999a422f48c822298b8a1218c2634390e64484c47a0f8c466e38fa76d887166e14c47a0fa842a12814e29f89f22b78ad627d8a6e2748f463d28eaa36b8d9a3168c46315889a8bf87760d89b22a0186521769b060199b0e05f8fa641f859a6a68fc66d6684b27c89f6178a8471949b21a10e83e6d0a84218085266c0684327c8ade2b589d23d18f4a3aa8d9a14b9b89a0fc9f227da83ea09a83617886021949b226e285326c0683f6e389f227d9b226c7865214d85daa0edb161469b3968fda3e2a18a6e0dd85fe17c86066a99ae6a0d85266ae683727c8ade2b589d23d18f4a36c8ea9a0ccade2b58dba3d268272b78ad63698f49a04cd9e16e5b7b2fd84456dbdb6e11d9b016dccad62b7a82568ac44a2b78ae21c49b426db845e1239a29110cb5a11080456d3cbf21115b4703080ba1615b0f6c39b4611d9b4e2159a4d6d1da522159b796c3da422159b0d6c1c9ee27c89f62749b066d184766dc5b232b78ae2a049b221bd9b271bc97356c8e8122b78ae25bd86fa6185b1f27c89f619785d61965aff18f862e1825aeb6ba9b3e6be84526c75aeb6bf9aea11d9b216bfc45e1139afd68adb2668aa82f2fca82b0308445a09cf466b96823229a201a07c0a6037651f38da51da06e2f69fd68172a9a69da04c6e22b78ae21b686de5c5680f2b58ae20a183cda02c55e19568072b78ae2a0196ce1be97f1a01cade2b886de1b896f1a00c9f22b789f62b8871215b86559fac0aa9fa67ff1c48546195442302a84219fecada2b8815607b9b7d9fdc0b29fa67f303080459fbc0b210767eb2f8841d9f9c6929a567e32f5841d9f7c41e9f6cc2a9f5d0ea4085b7f02e81e96c4db126df9b3e11f9afd9f4ca3e2c65b532928ead6c4db126d484866be5b1311d84926c46283019874e8a0817d9f3c7e28ab67cb28f83ca8e267c71e288e222b4d2b4f093ba011479734a879622f67c32ae882e2448cde1da888d9efc7ee2eb80821e067bb0f0a5c1312c12645d831a31289fe8af88059edca0e2388aed9deca0e9de67b328385c59ebca1a304a6550a4ca3204382920c667ab0a28abe28c89928d38bc2931837693881821df812693e83197deca0e23ea6d575fc0822eb87ee1df5c438009f7a3599ff970bc28a2645c2b70b847e119849670a5c2f70b848a1169c4170bdd7e70b67a701e813d73adee27c4845a7e44bbf5058c124e840732ef840d018c06a01c806273a610f2438b11829e072755852e829607705c8ca68818a9d409d02639b603f1479e9d75fc4728075d3775f9d36147851a7705d3781d852274d5d7f843a03e14c9d7d9e8caae2898b199e7cbea395679b2848af19e5c9da8c967932a88aed9e3cebe466678b2a888f62bb44f30f983e213c6787024809a26467832af898d9dfccd280266e30af8e2a28486fe9b8a6c39b08af1919cebe9c463b328488fa919a3b19decaa62bb677728882f99dcd1ca42ea26d8f2d0163ef633338a8a2297e83323fba33243b82568f24963259888a258676f20f80459dac8ca23189fe2a583a1222ca2a222624b021808e26440fb03e81c608942db9ce839e0e682da89267678f58f2906ec1ba07180459d8cabe87ba73a0ce89de0b6839a0dd8992055808e011675f0d0833e9d6c11203e80458f7cf228f78f259d5ca162bc675308c8236469c18e46940130048c299d3cec29b5674b27789fe203674741e8fad072c79a07288c19d0c52a811670f04aa70d9cfe4b61b264c3063a4c1946c94e08e43470d1a5193b9ce6a1938ee59cec2d287b67372a48f25950c2da950626f23c881e1e2a26d9ccc1ce0e6671f2aca71d9cbca1a595672b073839d463d18e39b67272768f219b7cab29b7672328d894a2c8671f24f8b1d9c6ccbe3af8edd9c5ca362518b21941c6f28ccc2be8cca50515ac50a15a8eca3cb67133348edd9c3cc5e25388099c2c9de2c647f328487f19c1c2ae8cca4999c0ca562bc47f3288968d1f4c7f21f48a052fbcbee2fa8a059bfd69628599d59b5e6d62bb66fb0ac82f99bdcaaa66166f38ce8aed9bbce6a409d0262bb66eb28890ee8e08e6e27182f99b9c9262c766e32968a56882513b2ad91399b7c93a2c766db28d8b198f6e1f6247e3da91b48a31e3891e20447671b982be4658721179c64a17984e90a7c7660a788a19b5d1ba43c66d32908c5620066cf71f8fe99b2c01a04d66c707988cd437d0de30b66c370d90f19afc91223164d3030a4d19aec7462a766b734d8f29004d0ea00466b334c88bd9abceae3c88f2a3828be68d666ab28083a19a9e35a3c766a31bc833243ca276941669f0cc86fa3b09be19a6ce2239a669710a84ed9a4c40613b65cf))) (q (q (ReplayFast.packedGroup 6 0x89d8ad23af9c6a0cc89b64365b730f1a2596dbc3a66f35b671cf8abe6d8c2a22645b5b207a7c56d5c97a1d08a4a38e8a056d0c3aa0cea7316cfca164fc5b236c893d233194356cecb5a2d28c724448c696b2cb662d29aca3399b371cf87462b0819225088916cce6f246c5b2b28ba7816c8ccd233093c96b2cac26b25b1f0a19c9d6c5d1c271f8ed169dcabe69d5b131cf87469285b072898aae2635b031d1874224a81d62305aff1cf87462ac893e2235a571cf87422d68b4a28d894a200880604a8c6942cda5642c8472122a0316bec73e69d5aef3b38a9d6baca1a4fe5acb1cf8746064889d6b1ce229d35aab24d88916a7cc124235a9b131840d6a3c0d60895a8b49f8c124965a5772aa0e2115a09d2efcbbe50351132539a7111edc2a695911280a847a7125a871cf8742291880d6a0c33269fc6fa3bc9a7b271838168fce5268f5a7728c9c2d69cc73e1d081262918805699c92e6964c4b2918c49698dda277485167605a5b1d187429ac5a5770a9c6e819845682e5a531cf87429b45a4713289ed690ca4a25e87423909a3f0b38a0568ec2de1965a371a1a775423c8e61f0908e35e41bf06f883e2305a2b3cca611688c92a0f18b1d370ccf63018dc1262caae26446c726287811b0c6c629986c15b6cc4298155f32f98c9e2dd531328e8f3638ea6ae91151072ada7d13e9c6f219ea33134bca56299a38d247ca22247a45d348cd2e3488b7532cc42a1954c471e0889113dc08a13d4a830f5910529fc2460148dd28b04a6f8bd841927dc20a93449f30fa850a2d9804513dcbc6103421b2ec840d01cc4f601c8ade2b88a6e2748a7e08685da17885de8d383666b2871218f860e6a59aa66aa806a27c841a3ff901610580aa02c9a229fe9a7527ccb7a2e88b9e2e59b926e7808e8b3421b13d80720d99aca27d80720d9821a27c8ade2b89a621c486561579ae66ae9ab214385166a98c466b64a7f13d821a01c89f227483666dc8a7e17685e23a98eaaa0d9a2a6ba863e6db9b4129fc21a01c836613d9aca698859a6ae49ef2ec808a10344f7086807227c89f61b59b22196865210a85dea0189ee13d867e0d99ac527bc9f627483660c7421b29b89d217c85f68d3821a1b786e22b78ae25e444f71b78ade2b886e2577421b08680720d99ac9086c5ee01c8ade2b58ae21c4869a08684f627b8f466c59b3a1439b6127bcae22b7871218b869a086860e17d85f21758552155a8266a79b666eb9b2a6a39baa0918dd202c8be20f7a29a109421b17b821a6c59ba614a851e6d8853a6ce421b2b78ad63d140730868a8201c8a7e27b9a82149852e69e9a8a6a38c471808c4527bca7e01c8a8208689f227d89ee32c8fa6a128c464c487166d585326be85daa1153136cf852e6e04c4727c8ade2b589d23114cb327c8ade2b589d26d0852614b9b026e29b8e1808c473d18f4a3668ea929fc0722a0821a68e9a52693871669689ef29f85daa00407308689ee27c89f6274807268e85521529a566c79b2101cda3e2a08ada2b589f62b889d231182020f3a80e154854a14f83226c780ba6c881ea6cd801a14685226c09b8a1318071311ca8208689f227d8c466a19a8e6c89c5aa0d4c47311931269e4a830868a8217b8cb26a19a7a68e9b226a18692a01859a1469a8269f85366c74cb32a085ee57c86921a596daa01859a6c785621528cb15b6c9ee27c8ad627d8ae22749aca6959b020f382021499b4157cc5ee2a089ee27c89f62749b226959b0214685266cd853e6d04a8317b821a29f8a821549a792a0c21a29f8a8268e8c47146853a69f4a83086855229fca7e2a09a7a6be85121599aed2a0c5261469a821599b3129fda3a6939a421438566691421b2b78ad629f821a3d18f4a1a689ee27c8ade27d8ae227487126c89a5617b9b021499b4236985326e2421b69c8a7e68f8a826d8821a68d804e31185ee17c85d617d9b166a79b666eb8dd20918b9e57c860e18b83de6ca8fe21158ffe10655f32b78ae21c44c476e39a7217b9b166c89b1e14685366ce421b2b58ae20c3821a0f34a8329f9a7217b85266c54a7f68f89f22b789f62b88c4629f95f26d89a725b685266c58a821c456db6d89a721449b3957cda3e29f8c464c4853aa0e9a714c4c5da6984cb36939afa1469b312a0c5daa024a7f68f8c4669995f25b686d62a08a7e27c8ade2b589f62b889d21c48f463d28eaa2658de617886021959b120f98572157843e6a69b060ef95f66bf8cb632ca3164c48cd24be5aff2b89afe5b79b0f0cca4996bfcfea71f98163b5cebe3b55a9b2a08a7e29b9afe3688cb26a6889d6bfca7e29b889a2248cda6a6c73e8c556db27c8ade2b58ae22748f463aa86029f9871157cd5f22b78ad63d18c5a3d255f32b78ad63d28a7e36b8a6e366889a3619a3e3118ae22b7819e6999a9a0d89a6e1c486d62b58f463a18c561829afe16f9aea16185026c183be57c8ada2b896da5bb96d65b48cd22359b9557ccada2b583321b090568ce902a92695f2) (ReplayFast.packedGroup 6 0xa3169331b7990da4bc6de58e692b1a1a425a49ccd267946431908445a48cb5a2db8e56a035aef2db8b661d19aed319cb4a2d68c658f8c2869aba3e1a47cb4e2d783e60f88c6613b691b00d8199a45c4c613d6913060a3e9946c12694640fb03e8c35709c142709690f3888ec21bea471a42ccc635e479b1e68045a41c7fa31d655b248a55913fcb422d18ecd042e54a04284fda40e07e1499dd1a3fc79a28168fb289a37e94a8989a3dc7e2883877da3cccc6a37667f3268509939e1f699fa5f987ec4fe13a8bf287e4f273c991ad1f7c7de93968ef234a1ada3ac43a197688313aa88213f68e73758ecda38c0ba04c5b173ae9b15a37e8da7ec58b738a98b5a36de9e0bb9c19a35c2d639491be011843a19668d33948f299a1cebe9a0a6856c5db1694f68cf2748a9d057cade05c815e2a7a8cb3b28509a31ce523cb8eca9ff842a00a85819a0cad29a068c32869959a2fc8da9e4683ba0e8e69a2ec15e06668b724b88c5a2ccabea1fe28aa1f68af71fa711a2ace22a1b655f24b8d3a957689f2aaa89da29caaa91968a305a858da27dbee91966f32af899d952e54a13f669b10a858197ad0ee9a64e47391a6b5952e5ea04d42d70cf82d5877c6fa9625ac79bca1de64882869408aa29529ac66158e2a2848aee43e90eea288e6a198a8a66db654b23b98d291e951d877e8ae9bc9922a2798d254783aa23b93824df833a2118e5a3d4993633a8cd2644a54a877689f648963ea279856a2aa8af0a89911a2aca122a88af243e90ee87d8de68a29911a27e89e64d5ac728486d61c29ac664e689f9bc82de6488a120cea89e6e4a1ee64e86d695c689f9bca89b0ea951d62dce2262d688b4cd933a01166f364da89a6488a122a88846a28a89e61582ce9bc98d223b8aee64490fa69d8abe28c828a93e874a883a6560c88c1e1a797e59bce6f264ea8a23ae8a122a88af243d9c7ea2266f30b38ade39499129bc83be54768a3a28a8a728c9911a28cde69609911a27d9222a8972a6488a129a88af1a26d63e64d9922a25caa2a1d90f671fa465a24c0c204e688f3348ed5179c42a179688b3348ed1a21c43e8d6688310da1f9a1fe2ae26767fb2918126981a7fa0c6687b379a76f28ca5811e4c7929db68772a8a7558e1e3628e1a755a1cc28a93ea20e0c6686f0aba41d530cc1230594c1a1ac71e9088ed5a19e4221c95c8b28d891a7224fe70cc86de3f9a859914e45239b6857a15a181a14e2768aca851a18c6ee8dc8a6688e685f8c68f1da16c3321b7a3f9a15df762c3a16d86be1ae7ec51bb38886ee1caa3fa4178a6646e68531bba84f9618a66926684b1b8a48e6e362171b782ae6c3a2161f261af86b8b0e867684789da2b20e18a669615b632ad8a266d86843288868639b683f0cc86de6e2683b1938ed122ac81e1e288a9a0dc3ea953815e011683334d8706163682f2498d3a2c589d6232682738a8e2261865930a1a591a03c74225e8a0535dccc635d64fb69d8a3294aa581852c9de93e612327389ea0c660f783d852e144a12183de166148a0f584fe13e79588a6852680b2d08b5231c68070b08251a00c9ce27a831d992c9da992444311084459ffca762a683759fedb3a2918126063a4fe2d38b5e8af8c6a9d267ab0fb83e61955c3b2759c396cec1266ce9a85838c6de838676f20488062eba2bd977cabe28ca5dd9d3c0ba01d81399ccc28669d8abe28ca5822f0877e9cbe20e9c2c5f60c563e30d082861aaa3e20c566f39bc8f819bfc33e0fb85d22db8c359bcca4669d828a1f3831903cc2969ab40ef03b800203c4e6739989a639c66830cca6810a4da76960829294a66d30b381221a7832590bc70639482ce1a7a42d985c6de98566af1aaa61998bc19a0dd41df077a235985dcaa46d92a341ba4a14a7d29e4a88045981c2ca0418319977da760a2a5822f08376892877d954ca3e2ad8b1604380f6954659304ba671960c28a8a1657b0a186aa0c765770e6839e29ea709951ce221bb9c45934c92296048ab3888ec234088a9928c5a21c7645f28d891a2c56447379a2f72ada2f58ccc39e0e689de29e8b158c5c92a8bf89d62c562ff0758d46232625f8d3898a379874a39ca25e1ed62f728982a28d362df24a8b1627589de2308a960e462cf2d783e60fa8b6a3528581843cc1630495e9838c6da1b8971503ec5aa03e60330efa7a972acaaa9c6456b05a856971bca229644213084a545716c3aa98544b728884b5468cf324685c4b0faa2dd110c3e611047f31fca6fd70bca229175c2b2b0a62d6f3ca2295d482b1ce88296d5cade6d55a232ad9a211b1cbc21b15baf3aea2a127dc4b227d5bab2aca10d6e9ca229cb5b9f2b0a5796e5ca3a9115b930b7a5dd44fcade44f513701991356dccab66dc498b2898989441c3c244141c30ea81c16e3cec21b8a5856a0ceba1bb9be1415c6ca415905240a91c26a05b8b3fd83856e1c8ca231879a9db50ff2ba88fa43f8f274558d79391ce4e391a35a3468f253e0c9763e05b83)) (q (ReplayFast.packedGroup 6 0x33f95960efa6ae609859a1a0871d33fe89e6e349af21189ae0cca7320ef95965668cfb8de94f526bca322afa4fa883828a268c2ce1a5832122bc79e211951a0ef88679cc990d141c1a2141473b1688d75068c3fe068873a521483f3948706209473b0ff81a21ce8de68bd96991cec1a20ffa8f220f96b61ce8682580969a5ad873a1989b7259788f23048a1a0f18ab62118e5a2898c968bd9b620a88dea1d2a2aea3da65687e9152165a9091cedb7259788f23048a1a2ad969a289a9760a8873a5a2483f06883fe396a966a5e9699069e2b26e341a347f9b720ff947647f9b72a3c83fe20f94729119b72477947e47691e22378cbe2078aaa2b483323af8d269a1919e46c91aa26889ae26c896e25c8302a4e90ae43b8e6222b8cfe33e88622198c0a06881a643880663dd51df6dc8aaa2ada982a64483f47f829e25d83fe6dc91e64778a36a3c8e5a2468d1ea658f4220fa96251869972ad9b722aa8822a64d48a8bd8de63349b15a63c6ee94f5ba743ba5a56c5c6ee6c5568314086cd47fc3fe5a091fe51da98e59583c66e98c1232f8aaa9c6817a59f698fa638ab639683c6688a3163d051ff5a0a8f20ff91fe0f18c96234a97632f8aaa9c691b242ba996594881ea6469979118c122868aaa9c691aa43b919e89d8e622719c6947fccbe2aa946a23ca71a51a8c1246b915647f69770f1a9755a0e98e0ff947e0f1969232588d224a96822078cd23af8aaa3b791b242ba993218874a6d8698fa3c83fea639476a598cd2a65698fa668aaaa3c83fea64a96651c881e6e0919ea63699b0ff8ab6208a99251d8ab60f1884da65caaa5a786ee3aea53e8db91c1a64caaaa3c83fe396a97a52286ee94f91c271fa98f8bda98b3798d25a61e6ce97e68f30ff9466a32c3fe5918aaa2ad9b720f1962a286a8f258f8cbe304a8ca8c5963258d817a3afa4463b4417b1e2881e23c919e46c91ae0c090ae425915622b88661f08d7a067817a035859608968cb396a8c9a3cc3fe396a966a32e97a58d68633049c2da0bca268df62e31d0a2e19b9c67a53965e7289a24aa3e5ad343ba48639ca5e61ed535f388a8610ffe92a0ff51ff1688d79389dfe67ea869231d4e1f39487063cb4c0f3048d792c1ce521c1a6b5213c1d6a0b484b10a869213a48273cea6b51cec78a89743ff0ff991a39695260f18ab6211a2f66d88a260a8a7a2325a97a3848f3aa3d8cea64d85f6a3c43ff0ff873a54548233ce8d32249a6e62c18b111cec3fe0f1873aa62867a198a9660f19b722aa884633a8cd2a299ad2467a2769a09b0e20786d62089fda212884e7fa9d1e24a8182063836e612935e4d8a8d5208c77a0258082a36473b0ff82ae943991d0ffce5a8bd9b623848e060ff868a19e873a2088cd21d2873e28989762aa82ae0cca8a646791b289d90ae6c3837e1b5819e209829e2ada98248094e6547883e544881e2378861209c73e211a52a007801a53994be394a31a10a8f2ea328591208c2aea63473b0a88a266d8a2f62ad88466dc83c6a5ea52aa59a20e33a8cd2a3643ff8bd8e5aa618de63348aaa0ab8a220cc8ebea29a83a46791b246a89b23898e1e89d83fe43ba6820df82fe399873a207882220980d60298c0647f951206a9c8a3ec950a3039115a63e50e54a69870f1a97aa59a985a62cab66dca966632a8a646a90ee4678aaa644a3b626ca682207a31663f6987211a2f633a8cd217d9fb120fce522ad8ad692f878e24682e246f8b1230d883e2a78f0222f69833cea3c5a5fc74a3799b05a5ec3c6a5b697724a8c95a5cce521c18f29a5be7a2325a96b2548f41a59cf3a8ee443710d8655a58c66e1b982be37b695f38a866e39a695b304a451a55d61aa54c66e8f4694319b82be8dc4507141963aa4ba9525aa83323afa8a646791b689d903a413906e1b386ca14085bea50961a38a866e0af8626928871e0e384125a885960678d3616169431c1a9561988682a508649a55c706928871e5a885961668d369a695f9a54c50658e96ae6e391c271fa8a65aa694f1bb86e662a68af0a88de9141e92a141641341b9377166872d37bcaaa37b536f4188a668db4def1c8a94e8dc4507141867a614868a5f8866210a992a45c992e1c18e5219689de19285e2177a2866434a6ba4da53e64b450764a8a6a141985137ace128a1450738a8aaa4dd936e0ab8a220cc8ebe1bc8cd29198ee646791aa3798dee37aa27640e904e43b990e0e386261b39c2e0a88bd6141a28a8a498ce4088c1e89e4a6b64a8aaa3af917264b8e521c18a6a6c3a8ae3fa59033c8a4123cb4a6b64a917264b8ebe2aa82ae2888e5a334a46646c91aa0ff90ee0be82fe0958a6a640951929ad0ae0cc8ad229a89b2a4c8e6a39b8abe379a28a26798ce1d287b22185903206881e6408d460758f2aa2d8f51a53d062299a8ada52cf76407684f89da2b2a13694710a85aa15f49232489b49a50c42a57e693f8be8751a4ec81e0c090da26ba321a4dc6de1be992da2dcd32a2d68c716b8d36) (ReplayFast.packedGroup 6 0x3fb52a35938a3e948964e9008ae60cc86dea5492a205e986d4a8ca3e2ab8296262a34e2f0a8f60c683160aa92a1619ca3e948a952252a7ca9b798662aa986d9cbcebe1b38726951c5163b758839b38d25619c94a24aa6de61b988e619a54662066df28f8aae0a5a8fa9cba34d907cab224e8b158b8cfbe096610f16e94fa1688cc27dd54d716685a2535511f1a5911d593d64e45c964e3ae86ee3888eea396a10e2aca2e29b7961624e83328ffa41e4158b1619886820aa85be2768cb257d610f5938eea2b98e5a843a96e9d7c17a51b66df3968eea8b88f429c79475843d7c6599564f593a10e24ea6de3258f3aa4a969d8d5c19216da4e29d78239843d64e396a10e3d0a71e8c5e92a522610fa4aa10e9e19475843e92a9e1a10e585e952585610f9e1893e5a4a38a06483321b78ebe84386621a095f68c5838606785aa08c631727789da3fa90521b285be8d5610f913893e2aca10e8c59656239967d843ce5a3899faa1a4a10d910e4421cb68f32aca3159e1cc969e18686a3c6787325893ea5e86621a0866e9e19461a5ecc96a3cdb628bd887a21d85f61809d0e7ec85327b96787289945e1c1842a19285e2177a37d896c76e883a785593d64e896a92a59e566fa5b9565593e25a5938f3a59ba8831b7a88d593e25a593966fa5e866e1a19611593e25aa5f86621a0868657b86dea3c96662ad9b628bd8c9628982a237aa8f62348de61d2966e396964e8aba7aea2090661658725a5fe25aa5ee4260cc86de1d9a37241990ee9698de68bd9665a58c862a5f8ed19e1e7860274ff73fd838134cc82234c892629c8a7622f89fa3c76643235a641a56e73e71a694f10a8e521c18659a14ca121bb8e220aba85234ba71b43ca71a882693b284a711996cab2996692721e8375a42c75a69d665b9f4a0322c562e3325a7a280cc93a3d0594f80c8a320a29a760d0833e1db80468faa659600c75a28aa2e203f88055fdd7f66538c1e60068f36dc946d5fdcc1630497f5a27c6869c1688f1c19fcda19cebea198ed99ecc90e2c563771da9b05465c79e284906641a919643ba33a27182ae9eca3b239b928a4a088d223896b6307968a521a37658067fb141872262591969db82ae5895b9b1c890666e691959c6ca5a2bc67132a98af19bbca129bb670b34d8e1d90ee43a46466873cea6dd985d46a2399471969c9aa969625b2b997c56e9caaa3b78a622185b9b26a9ba56b4cc1228690ee6b489be8ed59bb169872d658c9523ce8b21657c66e1a196251d9c6de1c84507284866e1d9417b141862605e8a3e0a283c22119a762ad8b168df8bc2a3da70905ed7c614186260f08ab628f8b166468aaa65798ca28699626448cbe304951624a817a63f59632549515657c3c22ada25a54557c7141862628f8ab60f08b1621182865f19a768dfa7321f8a7095f1c50618983c22ada4020a18a3e2c588d24418e5a9a1894a24a89529ab8c7a5f18ad29c48e2a0af995e168a6163319961657c84633a995e60399baa498a1a307878a6e6918d9c4d896985988d5f1c68219b97c59a1c506189a4029a1866e53c66878f494f1951ccbe2868c1205e5963658a546625665738aa451951ce2a88fca1aa565b1769da4fa0a280820c5417b05ea7194a8c6628dc4f83207990939cd2a24644c4b0a18f8269d48af2af8a3293ea20e0c848671698c161a08fe5189c86655e88665658aaa1418e72291951a22b9a760a2a5823798c4a5348f8253d86e60af8e2a1a08d2646791aa46d903a43b906e1898e66119871d3e0cade0b38e521a58f821f3a23d312c50639c828a21995965468c4aa5894f554ecbba1dd4e73219953a5468506565a5465348682307957a54e8a1a28ca5823799b1639c6547219959655e886654e8a1a54685062118abe28c828a960a4fa379a20e47f94f638a866e39a9b1745f9c7ea2351ff0b3869e0c849af29183be0a2829e9819a761cf89ad476c59a1c74867141886647f91da198828699451db141828614191da6c551ff21985060ef91fe95186621a0980a0a1a619951c5060a185066c5c3be676a6ae602859aa4ca8a6656e4221c751ff211a731219c5060ef82862198a4699485f6960990d219c84621951df166a48d39edb8e33fce7a9284c4b0b3812e1a7a23d26bcc3680c48af26b957a1418cfe22b89ae6568a460a18c4a3968f460de88460efa652964a39e33aa7faa5385ee1c4a1ba778853282349af22b8c4a1418a3296089ae37991da565959a5638aaa32f9b15476ca32960828617da65122bcc4a3968f46141837a211992a546992e22b9ac60a198ce32fa6521a58cea61486fe1c4a1b9312c50633f91de656957a0a18a4621183be049894e70e8c4a201808e47651df1418e5a3d18cfe4778a329608de647f95965668aaa95151ff0de83be902a94e478c7127f351df4dc937a54698ce0ef81262918286981a4fe476c5b29464cff141879e22b89ae33f50e34708f7771f8d772aaa71133fc5060a186de6779b8e474906e)))) (q (q (q (ReplayFast.packedGroup 6 0x6b497d258b5ad30a88a2a0488e5a6b4a0160a8819239697c58dfe4b61b3601727798ea2a98fda5f69fb71a4a94d6b4d8c65f4c1925f1e7fea20564f04891e32aa8626a25915358a88ee5938aed403e38a276893e32581926dc8ab6403a4e29ffa9662a588922268bba339878232380823cb823a1548229403db722ada96e064893e9c7a4e23d08a9670a88923378da61e0808208e4fe795fa54d33cca1a98a48271b3819e1048502161472b2b082861aa83160a3810230d8376a01a57d105c9ae9cc42bb6b49151068c5de19241230ae8ae6068872a2098eea0488e5a0de87123f986aa1058cf25f14fe7068900d0aec1a239688263ba8f460de86ee47841a3068a4020ae441728fa6590aece5a2098eea3d1872a1bb842a7cc81a20b38692183844a0cca50e3b082b60ae905610585be40486568a5a64a0f78606374a015068cfe65f486861ca869220986ee04883329438ec20aa905616f842a19589da5218686048a38a06896755f4c8265f486ee61ee3f296257d30488fe61a196aa20986ee1658a12388a58a473914a456a33a0678aa21719676234948606482313f9e3fe209472b3f98826048872a41ce51e5f4472b1ca812220986ee3f9a40e41c8a3e2b98eea396837a1c49fce3d0a41e94797c75f1987941cceea3969486a5b96991cacfe6209812241c868204888263f990721bb859a1ca91ba417906a26a82be8aca33a62991979c0a58541cd7d29b898253f9c1223f986821a191965804fe73f9a84a2094fe70488fe641c86821a1a40258050733f9a4023f98826048a50e26a82ae9fea90e580a5c2307965d3f9c82604890721a08fe6465e40a605507320986ee3968eea3d19fce0489fbe1a5862e7cc8fe690384665aa8a12a434fe7609a85258048270489196a5591968df8a3e41c88261b78726417a27671a82aa95e482720981223f9986b1a0866e5f44fe741c88260cc91960488fe68fe97d23058c1e62c986a3cea71541cd196209812241c866ea5e85a262c50738df88261b78332465812298e86aa7ef9fa23ce8f127ed87228dc906626a89c60af90ee41c98b198ed1968df81224418f3a9fe637f209900d6e6e63a2244827465812220986866e6a4025b15b9b465a40220986861a0919604896021988e521c1842a192865a17785e2277a37e5a648274658122209a402a3148271b79b9a1b79196048a97e3f9a85a0ab8e521c19fa22098692a35698316896b5a5fce521b7919604887067e888261a4a7f9a5ecf3a9e898950a3c11a0a38315a56ccc67dd695739695b2a5b99f58fec6e60afa3f9a35d6b63059601458c93e3254b3b2ce91619fec5a21669831986c8e638951970489196986a952629661b0489196683a61a1a08686609a42e5aa661b048919668386de90996aa6e6c696a355197465900e0489b9a198868219b97d20a1a61a5405b9b048983f1b78a126e68de69fe500f048995e1b7900e60ac6de0cca1f26c39625465c12239691961a5982a3d19fbe1a0983e0a1a6ae56c69331c1a88290a8eb6a3ac5be1b2582b048982a1a0a40a90b981560ac69660a51970489196a31e92a5b1667b10aa831465d196048a67a1a1969999ed196048a4265a664134618721465c2a2465582b1b7a8d54a8ca9aa2051970488e5a46586821a196021b7a88e3d48706a31519728481220cc86de9099b9a1c88de6461a28a2a8965e465967543fe4124424123396837a4a881223ba86ee3d19fce1c490fe0a186eea6391ce8cea93a43fa40a1a59fbe1a0980a10a82ce992865616f8eba0cc905543fe98e473a33aa4e91d241b91c24148eba1bb8332a4a86ce1c9817a59a851251e819274947672508895048d0fe0a1982a61990fe4a88766198868219b83165f2812253d47671d9a95262247671b783321d9a372419a76e43b8de6969582b61990fe4a88e5a1a5a8ea3d19fbe1a0982a50994221a5828605e82d60c5999e046810299e68eb43f98664a8a8ea1a0a93199ec04630da679a4ce40a90b9809a3ad0fe1a5a40a61992a2a4ca8d71c19fa199ecac299e6883394870664050ff43f92a2619a92aa556787250a35543fe92a43f56179c2870639482d69ff818a065a8d646f8046175a8e9346caba5858d1a9cbce121da899d585ce0637850ff43f92a261996165ab5867284a712442906e43d9c7e43c904e2a983321b7a72d585d68e05e966a0a8a70a2a6a4e251e560f2508231090c242091a95943fd2a2619a786a4a96160a8888aa54961a58790fe5836787a4a8e5a4a88f529e1a882284a712442906ea4bc6dea22c5a21c950ff3048aa633085a243f68835aba92ea236787a2096b99b7c8fa8cd610f095a6e9619e10e619a92aa549611843ce5a4a88f52619a92aa209679619c17a284a712593d0f64c7dc7ea2952a34c7964e28fa52224e92a14c7d64e90098664a8a95253ca9525938a3e2ac8b16234a44e0a5a3526be898a379874a1db887a21d837617d83420cfa10e0c7a65e0aa8c36a229c6a4c7a7ae) (ReplayFast.packedGroup 6 0xbe80fa9a18952325812245c991d0bec0fa0489172a5983fe63e41a33968ae63468f52048841664d8f8206482ea068985e19e8e2a7efa3b21ae98da04a893616a8239068c41604882ae94399463968ae63468f5264d8f822888e5206882fa3f5a38289d90fa6c385c61b588ea3ca8d4664241a310581220aba50e6518e5a2b98d1a3d48f82198868a5fba88e39481921b58f229ff842a06842fb0648d6e0be4d1b3e089420488416064938e4e48a220ab82ea396a50e65191763fba3826468f1e0be915a34682567ef8e529e186b93c7c9424e393921a297ee0a8a355346c1920be915a0959fbe9ff85d63468f1d45dc3320ab837e067a431456c9420648ac20be82fe09580d6938823a2a58da62264f83105812263da87643ea38243b90f289d90f62a88ae60ab81223968ad297e9b0e0cc915a61786d60df9946394819e6408eb62a491763d49ade3ca90da3518f8145dcaa216ca8b699e990a5fb88da207a45643598da2539acd105cae610551531bc8a69189d62e3f697d903ec122105862603e98ea4dc937a653990d398e35a2a74b532d48ce5311c1922b0a4e20c58e622a5810e2d38c45398e2ea938464f47190ee398441710580fa0489aca193511f326a205193d11e0a1a4e20cf83429ab8aa628493665f78ebe8fa831619886966138e2a45499123308c163b7864e39b5153064894216c8239447c2869aba76e902994e37993164bc8e2a19da78d105c0fa04884160a1a6ae2a98a1263997de91991b246aa33a43b8aee23d88ee6b198ca45d8a46301911e918984d44fce2a9bb44179db8de60a284169cca40a99493163af86625934de346ca33aa4e48a32b08a9693d8c35187ccb6698852214ba0ed03fcac22a58c361db889103ec0fa187812203f9252495963a58b8ebe2a996360a8888a378a4e258a911a2a595e6228a7863b7963e46ca33a2ba4de30648ac22a9925649482a2222a4e29ff962a2a588a23b791b28cea77a2baa7b6234963e58c889a9f087963368b76381a599228ccb63309c2a58f40ff03e861e04886262848aaa58d80fe4469152579a46604a91b28ce85aa2bba55a236963103fd2564948a122aa89760a882d6454a4668a2829e28a91b246a8de68ce90ee2bb88d223d88da6b196321e381be46f804692f80fe386a5f222840fb1878de203e4a6b2a9a38d03ec12203e8a6a6434d6f09597c529ac0fa19e81226138aa69d590fa8e090f289d80fa1a2812228882ae63991e25f7819209583320bd837e035a53503ec68a19e812239682a235b98ea61493724de97e2064a7869ff992233080fa3798ed6467a2b2a208a6903ec1929388abe267876e03e4d6f04882a21a2867a2a9a75643d9c7e35b98464c693165ef8ebe9e18ede330985535be4a62a9a75643d9c7e43c904e89d82a21988e5a3798e5e8a189da27783323af9b0e3b786d619485be17686d2145851e7b79f067bd8a8736c8f51187c61e35b812244f963a3af963658b8ac22a9925649489760a8a286264888a9388de61db962a2a1834230d8eda46691b23868e2a8ce960a9ed91bea3f963144fc61e35b812258d8ebe1898a122aa82a28a18de64548cd2919a83a46791b293389b28ce964a9a08aee206881e23d963244f9ac5187cd6e0488de2187990e6b481220a8a28637998ea61483323af81921bca1f645e917e18085f64139c7e1b38ed6147852274e461f35b8de26b48a220ab81223968aa69d5961643c90f643e825689d9c7e8e082fe0359f7a6398192938832e926837e067822a08989423d49fbe1ae85d612b9f9e7cc861e6135f7b2a9a98a8a15ad30489f7a6439f7a288812225d82a22af9b668a1899263a9372222a4e21db9ad22a1834230d91be17d85e2394a2ba1955f7b28881222a9a75658590f60959c7ea62a286478c2ae39698e6064a50e9ffa8826474d6f0488d6e4789635593ce2a46651e34788d6e048990e2a9a75643ca27697e984d478d1e235b812258d51e335b8a0a0488de2478825664396172a9a385478d90e0ab8aa69d590f671f8ebe9438ede33093664da98e664796166444de3a25862535bc1220a88a2a28291e25938d6e58a8abe2768e5a494925658e962e5829f7a0cc8ebe0648e2a0af86f2466a7fe40f8de616f899e378a49e1da8f52a174d6f0ab8a0a28a82a2478964e2768122396a57e63a98ce4dc937a61481920cc8ebe38a86f29ff903e16fa49e3d49922330a3b6304917a462a2b24558a6a3c78f2233d857a15582322348d6d927c2a29388a960648abe250a78622486ba261a49d95fcabe2a9a75643c90fa89d97d29b78fda97e931a4c59846615a7865ef57d397e9841454caaa45451e30a88a2a28281225f491e26b4962a7ded252495963a58b8ebe5928aa638886faa439f7a307963e9e195e56b4c1226b482a20488e5a3d1a0166b2a57e4dc992ea438c1e30497e29e1992195fcaa69d58fda7ef90f21a4a27697397f1805c2ae94398f96b4d17263757d30a88a2a2828122396964e)) (q (ReplayFast.packedGroup 6 0xde8ae60f380fa28480fe5f480fa0de8ae60f380fe0648ac239690f243ea2768ac90ee8e087a21e78332877876a58f993a0ab9b0e915837e1b597e6067869210aa94616a858e329850a05c8d420069b9a087a2651dac9421da47a303e837a2b983ce03f81922848c0a24d99121dad0f28aca1de0648a120cc90fa8e090f289d963664782ae0df819e16ca67a08b87a25f740ff6388a121daa71217188d244688e264d897606496464e3990a0ab8ada8d2882e1e5a7c2072a50e70a80fe651a35a21b511b0a8888a636476b0a8888a06498e228490f243ea2768ac90ee921a3823028332877876a4df993a58f82ae9159b0e0df97e61b5819e1a485aa10aa94e192858e27785ce37aa3191dac2a22b08a12446a4a6379a35226789d6277874a1da964a83596321e288e21ed8c1e7ed95e51dac3320aba4566c3837e1b5819e1da511b0cc96460aba4560df819e446476b379a35226789da277876a35b97d65fc85b29c2a886a0c57d7379a35227789da968511b65197ee16ca679302d0fa8e090f289d98d258a89420cca5ce0ab837e637819e16ca67a08b97d61e8c0d61a282fd03ed11a141911a1e880fa0ef8c0a5458286284888a9a8983f9c4917a6364c0b28499369c490f289d9ad103ed11a1e88ae60de83ce30282560a8991258da6e238a8a1219ea3628eca38243e85c664798ca23488ea03e98fd302cac260f8c0a284a6a25f4e7126464c0b284888a302962a97ea2f245e4c0b38a82be19ea10e5f4833293986f28d78fee29a90ee8e0904270b9bce1888c0a29f583f38a82be2849ad258f8fee19e833293986f243ba382410a35e39b8b8229a9bce29f862160ac2ae68d511b60f83be1e88a12446995ea4b905e41aa2768cea71260a5b0b68b8edd6b3cfca420583f1e8983e697d866540595f61998b160fca12446d85e6158aa69c490d343d9c7e297cebe3308edd1e8c7a229783be43496261419645434d866284a71243ca27697e9609297ca5e54985065404ed32b089768bb9a75297c37a2b983ce6198a129c490f289da5fa6138ebe206e76e3799a311f1c0d60c847a32b9837a0ba83ce0ba87a238a87c6617995e90947c71e88e2a1f1a92a61347c70a8a92a2228a129c490fa8e0a48643b90f671f90f289d8aa638a89b225081920ab8ac2a09984291583323afa6825ef837e20685b60679c2a08ba8b632d80d66128ed223887c51e8c2ea1e88a5e4349919297c7a20ba82a22228a5e434d95e60f4a5f284985e636a5fa3fba27643ba38243c9c2e6f387b217147a3284a71243ca2761e8a92a6b39b0d1e8ca129c490fa8e090ee43d9c7e43c8aa625081920a8888aa4aa2760ab8ad25f4911a39b82fe1ec87a24348a5e6979b763b7853217b9b09446c2ae0ba911a19e85b60cc91723af9b0e0df98623b786d60678cb634d822e37184be163480328a88018e3cc5e200633720ba6bd0d7c82e242835d896c196896610f2848c1245e88fa43ea10e8cd638787796c58d5d07a44942d709e82d58bac82e242a6618aece5210a858e89ac56a160435f2b0875a222835e22460d720b89129ac5c97725a092115a0d50a3c6aa0a3625f27a82ca8ea61f7340a5d68c85f7b0a183156c5cc169185adf0b082760c65ad397e98556b3c6f261358e36cd93815f8dac663b564f8d8a38243e964e639511b44695e619e97bd5f1c66e1a196191b1c0d613e409702586c5593e87605e56179ba9065478e26a037519714c9f7545fd1861c9517b23e85c545dcbca1e0515b416902144fc99294aa34d403e67641a4f83388a4713c7c0da8854e27284905e41aa2b28ce919535bc3ee0f9865d346c98e43c4bbb118a7e92edc5a2166981d263e27671a40fb1e3a2fd03cc12203c80fa646494b1548f2d068c2869ab40fb068812203c964603e8ae69f2867705e98f503ec1a204880f2591992a28c938e4e48abe653a58226ba87263d8de66369b160b38aa223b866244f985d03cc0f219da7ca03e467703c81a2048963645880f903cc12203c898e63940f303e81a2048898e58b8c9625298c624a98e21e28a1a25498ee30488d22ab8a2603ca40a0a597da6118676897498f03e8ae605e40cb03284450becbba2ed898d068c1220be81a264a8d1a35ba38a2778e26198867a1a2985ea5397ed389c1220be81a264a8d1a91398da9c78d6e3ce99363048a22396833264da44e636a38a289893e40382560a6a70698f86f2642a61a6174d6f0be8122a2a9945346c2fa04882ea068992aa3298f5105c8e61f043ff2ee8ce50bec0fa0be81220ff8e5a9c78f428e28a262778416198867a1a2984ea5397dd105c3328e28a26644a44e6328c122888e5a105900e613825694144178e28a2691398ca644893e389900e239829a98f98fd0ffc122068841603e8d6e24a894a234812206882fa3468a262ab83fe8bd9b620a88e12a3d8cea330a8d90ffcaae2898a220ff98c66388c121e282a28974d6f04881a203e8c961054d1b05e98ed105c17a63942fb) (ReplayFast.packedGroup 6 0xcca2b289d8ec269f435f0d78af5312c3be5484c0b9ef80821e08bc23aa4adb36b8d9a2254a6734d9a29270cc5a3ab497389da2b23bd8efa2999a7925bc7461cf889d245ceba3b7476b3518769244e33a9c448fb03586d316c86d122be22a156a2e921bcaa667b483b8ce902a9d58a5a92646ff28582ae1bf8e369b08d2e296a2091f1e2ca290a4b91e6ca2e8d446d306e822d1a2c2ae0e24627285a711179cd2e0ab8a12388a84e9c644371a1868257b41cb6d3858d03ec43618981ca09580fa28482860a886d243ea38260a969910dc62628480fa10d90f289da5fa61790fa8e0833207282562b9837a0a182a20f3964659382ae92686621a282f61b597ee03585aa17946d32bc8aa2662462761981ca2a98a129c490f671f80fa0a8a46663941cb072862614186d20ef80fa284879a59d96262a883321b7a69e2bc91865b187c6a6087251e6e92a18946d3619862707283be18996460ab80fa63d8aa2284843643ea38243b90f2413a2763968ae62b4833297ea69e6c3837e61799461b5819ea208eb62a486d25fb868a3f682fe8d898da014a4d2642881e43689b225b897239a8e6e2e0a2c11b4c44a16aa67a1b446271898a1203e843643d9c7e2a9a465189c1ca28480fa10d90f671f83be1e68aa643ca2762b9962e0cc8ebe0aba0160df819e68c8ede3798cc25f885b299e8626631a28a639479b284843643d90f289d931e97e98451e5c66219441cb0de8ae60f380fa07286de0cc8a123968ae61e5879a2a88af243ca276413a5faa4c9a5d1e6d866558479707298665588aa29a795b1072ca1210d90f289d90f6072952697e9c7e2a9a466611879663941cb28481ca10d47971a582ce31288ad10de7122bc8aa263d435f23a956903fc97a9ae40fb0d780fe03e87960ef843661995851e5c79603f8a120cc86de619879a61986de284a92a5ada88a41aa33a45e969a222965d206c2ae1a1a8591e5c35e03f80fa61987960ef8436561479703f98661b783320d780fa2848ae60de83ce1e5879b09582a2a2796991e5db3625098662b08a121e687c6171a92a4a08ade5a6881a25d882e9f08796398481b5a6968a22288e259747c71b7833243c910a89d906e6c383861c887260678682165a67a580479b3968ae64a8476370a8a92a2044370b38e521a5a7aa0a182d62b78ac225da76e28c9a76a428dea6be83221dba1fe04e8c3601188362a785e210da3590e0d06ea22435f0e080fe0d783be1d8986656c47632848e221bba3be56143830d783be03f8382a428a121d8879a1f1a71245e9a191f1e90a9db8de669d874a1d890fa1f1986668647c723ea7ad1e6e90a55287632848e221bba3be069954645e95a1069c1a643c43830d783be03f80fa28483821d8a71256c476303f835e0efa90a9db80fa0e0954a25d8ac21e687622068ada20b89122268cdaa3983522a7476369d874a0a287611e6d0fa92180fe0d783bea42a76e69d873e03e8382552876e284834e062887a1f1881a2b68ed20b58e063b38b6a1e68839206d866673476343ea48628c8a12238878a1d887ba30780d647f94e11f1da761d2828a28c82ce238878a1ee86961f1438369d874a1cfa76e2f08de60a28a320b38a1238886ee8ef881a0e08af21718a5a29588d22388ef248d9572473882e1e5902a0e1819e8cd8e0696543832848e228ef90f243ea2768aca84643ba4869618efa0678e6a2998cf619883828cd832227080d61ee88e255c481b2848e221bba3bea4295450d7c0fe0d7881a5a78ca6284a712302481b2848e221bba3be302435f03f89160d798665b1435f245886e03f8ac2284868633ba7121719a1a23aa10e673835e2064cef03f8ca70ab8d19245c86e0de8ae60f380fe284a85238886ee8ef96b62458efa473a33a171917a23a881a0d79689245ccf6340876a5a2486f03f8a1221ba7122458c0b5a6a85267d4917284886e171a7120de8ae60f380fea318942a148e22452819e0a8888a20688e2955968921bd0f203f886e8aca2768cba38521bd86603f481b65da852597478f1e395091a7c2ce1a78cb11e3c8fa547475f2a98ced03fc75e03f83be549475f03f83be1d7476392190ee28ca3691d7cebe2069515072d0f28aca1de54a41bf43d9c7e1e840ff03e82d62848ae60de83ce03f886e1d785c645e93664da98ca23488ea63fa34a20b878e07281be1d880451d7c0fa0de8ae60f380fe43c90fa43ba382302875e591a2b28778332413a2760aba4566c3837e1b5819e3538e5a2b999461b4ce523d497ee2458f221a4a9461928eb614085be1b4475f302964630290f28aca1de89d80fa0de8ae60f380fe35381922b08e5a6c386d63d498da4e4938e65189363948f2aa208d422a4a35a1d78891302d0f671f87a203f486f28482a2222983e2b082a228490f243d90fa89d9c7e43ba4868e0886e30488fa9b7a36a19889da27787a25919b0e91586d6196891710a97ed21bc2a222298da1e8caa6297476b0758916087c82e23140ff))) (q (q (ReplayFast.packedGroup 6 0x5488a606aa7461d4454317b9a966a49e7a7a29e7e18a8bf203385423a6a30e7a7411703485ee0459e7a79f85427a785fa8c349233558a79150c5361479e81045c4e61f980d217b8542045892227e8bf22ea8c6a36c893529ec8a623f49230458a7a14d89211f4cdb61f48c7529ec1162e38dd227e8bf2091854614d8a7a1479ab26ab86360f49f422de860e899903240da2fa3ac8fc63348df92dedaae6ac8bf20339f5a36c8f5228f86b92d4cdd2091a2c118dc9de18d80cd29edeea1af9ed927ece9224dc53660a49237c0851e7d541170458ba61518921045cbf2045893631a8db280249376b69ad62fc8e9a033862e248dfc614d86be7d341173678ceaa048bf23678c6e24d854a0f98ce62d9819208a80c2045a3ed150c4e603485420fedf2627e8ba63678b520fe454313980d217b9ed627e85427ca851e7c2853273f9f3236c8c7616e853e08589227849f1e35588a667080f25dda47a96e86b927ece927cc45432f9854117ece927a9421b18a9f9d034c7e61399e867c380d2086862a17e9f5d086cbf2111801608645fb2ec8bf227e8c721e79aba6ad860e18d83d27da806e09185fa7dfa2662e6a93e40c49fb2fc9aba6ad8e9a1a680cd034c9fa3a49f81033c0d211180ce28149fb7a19ede01a9f0e2fc9aba6ad87e613989fa11186ba03382ea37a83d231c8c762de8ba629e85d67d74a7b7a19f6a7dd82467e09cda36b88527db49fb2fc9aba6ad860e18d862a0f49f5e7da89fa17d9f7d27ecba2091806a374a26640c90368be8eb23f1875237e879e3348c722e99f751f9c7e68cd84e618e8e822768a020c686b91f9c4e67c387e629e8bea3a083fa7c989fa2768c7631a8bb22eb9ed6201853273f8b6308585b9150c3fa7c98d8e1508c6a7c28bb21479ed51f9c4e67c387e616e9f0e29ecdb27cc47e73a08bea0fe9f260829cfe69b85327b543fb36783f9018c5521558061139c4de12e9f0d0a7c7ee0a74393a068419018c6328cd8e822fa84e61ae830a0c385ee17d839229e806231d8c6a0fea2461fe87ee2d087e614e802a225a3611f9c5ba161406329e84e63a0a33618c86ba0c2830e17b85f617580621fe87ee2d88586a04a34a31e84e6161a8123269f0601b87361f98ba2395a0067e59f4e7c9a0027888dd209180b22f88c8a054a511395c51e7d64c9b3959e792d8c53a3268b623724e571619e82a04a03d018ca7a18c8e8213985d617b86ba0c3830a0ba8beaa028c720a7a35e2d18b7a2e98e563c3806201d802a066884631e99627a09e9e1479e79658c06e60a9f960919cd960adf5a1479f0531edeee2c8dfda1479f41018c0627449eee14c9fd9018dd260188b2214e8db674d8c7a0919cda2159ff131ede821489e9d2c8cb227e04a7b1398e828cd86321ae830e17b8bea0498a7aa028c721618ba62d8802a7e09d262c8c52660a43932fa89da0e4812631c8c762d199623954393a0ba7be2768b221618c9a0e487faa028c7631e802a907a3638d89f818dadcd63a39d098d8df068029fe27cc9d26217844e5314b2327e89da8d2a7d22c88a722ac87fa36d88ce257634b2fa8f0e36ca34929ec12616c8c750e4ca022768b222c58f0e29e83921c44b632808f0e9e787122d8a2060e4635f009801a04e4c9b0fa8a022e98c9a142a20600f83928f587118d4c02600681318d2e79e2d18c698cdc63a69a62f3a3880ba94081e98b7c3121ff8141899cdd20f74b9f2e7806a10661bf1859a8186cc4521065fcb86c9fca2c3a1bd3bec2de3bea22f2a683a188ac70e35181e69da5b9f19a92a1600c66a9be429f2eb8c7109fc9360a7888a1d69b9e09f980290561ff0eaa01987dc2de079a0d70ce83a1074c92a07460170c7a66e0c55eab17da76d0a4ca3226b83be6538291750c7029404e8f0918dd20998e8e37e5cdb0999ace1d55c2f09182596ddc03a00781996b4c8de87d57e75bb96e632f96d5409ca124095087421a82d5f5d7d65f95a834058fe21088b2e0f75a7f7e89f3e1af9f8569ec3320af86f20e3560f064960d697c3c69e8594f0ef994d68dc04e0395a2b2df8bd61ec8d6230a59cf2e18a821d3907a404595fa288509642ccaa14258d32b8833a03f41a706998c91e5d0f2442904e41b86ca1c885be1e558cb28485c50cac6ee3ae8ef60caa499619ca221a18e692c4ca3a2ad8b1160fca4a3a9582b7b797e27be4063018982a736806e750582b01780667aa4467816a07a119a0215f9dede7b984927bd439b0ce83995f8c52e73e57d75f5847e11d9fad5f5df721219f615f4c59a533425f92b825d242c90a88b4efb3948f2d074c1d23be83ba29c8a7a23089fe0e4564f0eba5c157bc3ae87b53670138b7e21787ae1d3531f1baa3f26eb52a31b6872147fc952958514b28e8f362c646b738e8f321ad43870cc86de0e1511b0b38e421a9a7a930fcc4e30fa3593bec3ba8b74ed3284a8c1398c1ee9d34deb291a605350cabe9764d2f2a99a810ffc3fe2244d1b9788f2933bc1be1714ca7) (ReplayFast.packedGroup 6 0x3ce80822b78a9a0d694a62fe947554dc51e7cd547751d9edd545cf121619b461104bfb2a68a8e0a1a4022ad8ade81da2062fe8b6648754a70a183c228f83e217b840e0c78b4a43f40830a1a20e047808201f807631da7fe0dd9f725299edd53cc52280e54a72a58a8e2b794a62279f7614c851e75ea07676d8d526798cd266054a744794777cd851a7414bfb28f910651d83c23a08ade486a5521638f0e28187d68eb458f3cb858e2fea82951dcade00c8b5aa0384464c4cf0e3c2858d487d1062b7921e43f8f12486521f0b082ca0f090fea0d83e615f50ff2ad83c20b290fe953521b0f983ea16151932208ce943fc2c289748b789088b621050b70f09e19415ca3e0f2a6d1193ce22193a1dd12ec4ba6d350471a39046899502f0148b821eb87528d58c2d406c3028aca32226f8eed3decab60f18b153b8c2ce1944dff2aca7b1378c91246c4dc392c8ee134fc05e5454b7b3788a5d23bca0e23ba8a668ba7912cecec20cc86fa4154823284a5711e5d00e1c9435f269a675090cb3a37d405f0d794a6090958a561805ea0595790d7c7961989586090958a017957a2a9835e51d8a162bc90f28ac9bae53c910a41b90fa43b90f671f8eba3b7872e32d85961a6805e090958a2de957e5618eba5608f46388a8423708eed1e5d586090958a017957a2a9835e51d8a162bc90f28ac87966e395811e5c35e51d9586090958a017957a2a98a162bc90f28ac9bae53c87020b78e42196842a533867e43f435f09095860e9a5be6b64243090957e0d79585150d0f289d83321b79c6a0aa87950d7c05e55e8aa61e891b246da33a41b835ea2286de529424309085425299586017833a2089b925dd482315094a60ce9582017957a56183a6a4e9476442868641b97760b78e521c2872e0e8859634d856a9a697d1150c05e55e8dfe090cd36150405f5618822529833201794f234f8fde87c405f017958a09094ce3dea42e51d4f7b017958a20894a6487921aa4aa42656086624c4424320894a6090947613ec67e9094243017958a20894a667095820f08121017c82252986de329905e1c886621c985963f58eea6b690b65608ebe0cca40251d82ae19fa20a53389a610a805e0bd80d613e8c5aa22957d017c82252986de3af8eea6b6860e42d958290094766c383323fa90521b38502329905e1c985960ca8cf61c8867e533842a161866241585be39086560aba20a38b8e32487921a09083de40c902e3de901a09a8fce012805e46f8156a229d763cf957d42dc822529a92a04883c251d421f243821d1ced1561ce4823208957e8e9919256148238e9958642d9ada0eba5c254d8ab63cea6862088b1a2c7955255a89de234878a207a51542dd5860eba3a653c90b642e9c7e4729bae562a686a2995516a4ca3a2c6cab60eb8b19150cf3215087066af9585464d1925549caa6b091b5464d4f26af958238a866e5dd91928ed9536913a3d26a451936b091916b6d4f26af958219ba3fe5625abf53c86da6af958a98291d26b0d06e34f5abf53c977645a8ab651d914a19aa4266a4c3ae5294d3f5dd94f24a89b9e198866e199947656094ce28f8d3e562a51e52982c60eda57934fd21e4868e3a6e58f363809b525b68eca34fa6115ddd4f21b6957a2a99a9651d9a926af92a21c9866e19995825339ac254d8a0e2bc90f28aca46e5dd95896b0ca4a2a9921e4868c6204b85a255f91a2562a60a72391ce379a33a8c0a6662bd5abf2a9921e486905e41aa2768aca33a97ea46e9c4a93a529958a2829582440835e55f5a972a98a164039b9d6a4d57a53c86624a8906a8cea712a4e8a1656086b251d53131c193110d7caf60d788d288a59c3545977745a957a292921e486828646886b26db957e56194a62a999c253c82ce0cc86de46187261699775670c6b229282866db94a6561921e48691a255f916a55e99631b9a5fa3afa27635a5777a5394cd45acf364414e9b1c3a5013a0ca3e9484e570b18e270a18d9f1aca3092ded5862de94f21ba8d9d2ded5861b88b7937fd58237ec0fa0484d9f53c83829824b7b55e8aa63aea69e5298b7a35a4c9b284a2b66e34c8b0b795ed31cc6e2389a8892dee2b22de8ef52fac70287d43830e091d12eac66a8d94b9b388868688e4b7b340870287d956929ec2de7ed49fb9aa8f2d25fc6868ff49731bb897292249373378b751f9e20e44f46372aba20ea3e45fb3828ba63a8454338e8f29139cb9a18d43fb51d94ce0369535086cbae1e0411721487aa1d340d313987e603485ee045821a0fe85fa1509b4e14d893637a86b924dcc7636c9f0614787d31759f39150c62a7b8853615045fb17e8bf23a48e9a14d9ae6033862a7b885431479f390fec5d67c4421b15085ee08683f918dc75245a8dfd0f4c75245a8df5086c3d217e821a1759ac117ec98225f9abe18a85d1086ce9a3a48bf208680cd0f4c54a2fca30e7be9f966b59ada788806a18a863669a9b4e1f483d2706853615380a27fa9fda7d3a0021ea8ba2)) (q (ReplayFast.packedGroup 6 0x4df938e4c58ce63048cc2863a1a2185a0dd3c2c3c200d91063ce85ba03380d628fa57a0b089fe0a1a65e0a3a5923a68e4e165916a3a08ae63c2895e35181de01192aa05e93593c2cab60f08e822438fe66be93924e093524d89aea3309a9d393c28690083c200d91063ce8a3e45a8ade4e1938a39385ba95e828e1ca82c243f8ec61744e4f30d8deb9cc991530de59216e4bf731d84de1388315167d8c605e9719163d8ee05e972903fc12252440834b5812250b403702091063ce8a3e0f08ab645a8ade0a180360dda7fe0ce80fe1638bf61aaa5920a3a65ea478c361689229163c2860f0a6ae168859a60b81225b940ff0a183c22b980fe9f2a6ae163859e63b972a05e9931163c58e5b340ff0a183c228f80fe1aaa59295e828ea47920643f40370a180824418f3a28f83c245a8e8200d8dea99782ca0c6820e398a01a03f8bf70f08bf6393948d00dd1063ce83c23c2a7ca3a08a3e2ad808200da402063820e6b789f20a1a1229ab835a22d90893c2ca3e0f091063a08ab63ce808200d8286900916a2b784421aaa59295e828e033a802a4782c255a804669d8b4a2db8b661d18e16174802a182835a1298a9e3c18f021604e4f0f085a2048982d2fdc5a6567812252b458f5fa817a5f640370608036964844353580ff52f859e54740370558182062834200f803a00d801a0a18ade257844288d8f0222da25e03fa121110c28627f9c3a03fe57a8d740834418f3a28f83c22ad916a3a0808211082861aaa6ae964a57a0a3a65ea0089fe0b080fe243a3e222da62e055a23503fc6aaa478ade257858e06289f2011835a56280fd163c15607d8e9a07a444302091063ce916a110858e04b811a040844a2ad83c20baa4020a186aa0dda91e2a5a6fe9538b4a2db8b661cf8c663858ce6182889e1299b2282fa17e7b0a17684da1460918e5e2a3c616411458f04b811a04083c228f9b660a2a54e1aaa91d110c0820f080cd056d49605e950d033c28699c40834418f3a0f0916a3a080820a1831617da76e03389329f28c767dc815a53394c2307953d056d59e2a394d9033c0820f082860c5815a17da76e17b8ab60dd83421988a3e0c682c60b282aa848a64e6b7a4024418f3a45a8ae62b78cea2fd9b7231d844202787762cf8b42033a20611e8f0e5d1858e3c24bf70f080820a1831617d84bb9db8d3d110cc7627c8f0e5d1858e3c2844211e415b02083c20a18a3e0c691062b784ba3c1815a0f8808a39390fd056cade0f080820a1a1227128ade0f080820a1a1222ad910612e8f06056a40228f831a0b18f120b29ade3ce916a3a0908a4878bf631d9b4e24690b5487d08a065890e11090b707a85852fdc3c23a0a4020208a3e6b782860c682ca44184ba3c48ab60b18ade8488f06056908a0c586620aa8f3a45a8bf625781ea9d29a86023921d422c1f606384421614bf72b9891a24a8cea2fd8f0e16397452fdcbf63c296e92fdcbf63c34f0ba1697e92fdc6d642d871e4189c7e5678c1a6549caa65c44bb0f0808228f82860c682c60b2a1220c5a4024418f3a45a8e822b98ade4649c4a17b85f69db8f0a5f7908a0f9844612e8b5a2fda4fe162815685281ea065891a3c3974616390b76358c1a64c508b45a83c244180820a1831617da76e3c28ade8489c4a3a08f3a17b97de0d68ab611e908a31d4f0b02083c20a18ade8489c4a0d68a3e0c682ca9008ab64418f3a45a8e823c28c766d3908b91388b61604f0b02083c20a18ade8489c4a3a08a3e441835a0c682c60b28ab63c2a7ca243818a21a81ea5618a9d3c2c0820f082860c585f69db85ee2b7a1227128e8228f91063ce91920d6831a0b182ca2ad916a22d858a05581f607a891a3c28f0e5d186de719848a8174f0f819957a85d4f0b6038f0a1b797465f9a17522dcade3c0815a22d8a9d3c2e1528568d528554e4f2d2840d2fed08a3e780e10cfcade68f40830f08e825548256020811e55fa44e4418f3a33a9535020c3c23a0833e07f808242d4a8f306954122ec2ca714458f05e97f50cfd55209583c23c28ab60dd833a0cba7fe3a0916a4418f3aa419d067dc97460209e1a02e816604e88ba387807e7b7833e3cb8e4e111858244791950cfde1a1b5856e6e29f0e11694bd020c3c255482562ad8f0a0dd833e0d091063ce8a3e45a819e163a4020208bfa545458f55482560f08f0a9ff910645a8f3a1638f2e2ad83762a38a3e2b78082529a07651d458f067858d3c2c3c23a0910628f80760838e6204e82ca03180c22b79ab64c48a05163cf0e3948f0a163557f07f80ba2ad813a913891a0598376055a62d059c1660ce81e9554c3c20a19e8554dc3c23a0916a4418f3a28f8ab602082862b795520dd820e54d957e1f5a44e066a8ba0589582a00a1ea562cf06561cf02162557f083a35e805813a066830617b80c621a957d560c30617b957f6bd90bd55ec51e83f55375548ab60f0828654d837555ac87a1f8a7321de55376ad9f760579535554ca3e0f0910645a8ab6) (ReplayFast.packedGroup 6 0x4d80a2107410312c9f0a2f580760ba810231e81569fb9e1531edc2e0969f3a08f800e0fb80469428b6e18385d12fdc20a01d813a02880c29f89f090e4cb96147852a7cd853274080566fe83f2601841a401a2fa082807632d84e26278c7a04e8e6280580c27858a4a7c28bf611483923639f5131ec51e0159bfa2e583f232d879e1fb87fa31e9f46214874d627c076050a3521e787ee0668c7a1ffc8461d3441b0828076106a1b211284867c29f4a69a80c227d82ce04e87fe0c7588f9ef84e21fba76e050587f02c8c351f4cc2a2f58bd27c2854e7d440571478532740852a32d988e61f836e5f782ee7cf805617d9f55015c52a1478cb614c9d02623987e0db97de0bb9f3e1f48cb614a851e14c9d02623836e5f78b9e4008fca015824609a588f0db988d61fc51e14c9d025dd8b96015987e106588f12284821159f4a0349f3d61fd0023f2826d615c0ea0038259601dee61479f3d5fdd07a43a874e3318c295f9daae1479ad55f7e03e7a057db7d2851e7fd57d32eb877f023877e8a2a2bd5ddc36e7a051377a09f3a7cf80663d691355c2c07e6a6566f4058a81562c5fea1f50333979f49333dace09b4ccb56195823328cce7d3850e7be836e180a8b234f4ccf14a85167b6808a0db9e82180a8b27d58b8e1769f3a3338cd217b9f3e9809f4201ba2d9333de82a2c9f56587a6027d04ccb56195827cd9f766ae9ab61479ede022836e0dc9e8687a8cca40c8cce17686027d79f7ea2c958a587c06e2d450330db808a17685ee40c98f67d79f62185866a1999f0e59d98061298315332c36e7a1808a3348cca176860217b90327d7a8b27d8861618482467c39f667e08f0613f840e8af84a67da9bfe01b82ee73650337a185da1809f5e7dfa8b2091a26640ca2fa3f1958b9809f69561d58614b85227cd55877d385127dd55837419d1e1459d0155ed98e0a2899666c556b0f280f14c5c3ba530518398c91810a2d98e55a828a6678e5a0f090b6048a7ba5da833a977428b37e976a4c5967a28c828a7aa9b6d55ad67a4c5d98e4c5956a66780fa55e976955ad3160eb956a5da5317396966e048976a1a18e5a3d19fbe55985f64c58ca155fda9661f557b0ea956555ac12255980fa0f1999d4c5c9de4c5555393e877954fc3c23a049b726d89b288255374708fea3b089ba71a55172af837553ec686a1254cf94b813601d8375530c1ce96e54a70ef80f151dc6ee246538f1bb8ca692253870cc8ff54d3c6de19ba3f697e533b39883754cdc2c60e99317073a0194c4c66e4a852bb0ce8ae24abc97a6bb4d1b9cd8d191e6ce0e1e6432329286b20c8522f03e80f1487c1ce87f4e570e98e553c4cf1262c51bb0ab868646e4ca30a8a285210cca2210516b0ef81a13c4d4fa3c498560ef83aa0f1961e5c2989e0cc86de29a50ff1b59b413c4cf1262b89966234f133af8e5a43f961e42d989e68c8de63c450ff62398561a181225c28e5a01c93364ce82a29d886d643f989e8b5a93943fc33a2af82a20dda76225da7a22899b623258f42892887a0848f0687a50b7441832700d8f410a0ca4a060818e0c980f68fa82820b0a3090c9e14a0c9508b0648ac20ce9c5a0dd4f139db988d204ca422044f0b0fb83e61924e4f393a02611c9c95393c3f21229c9537ac3a68064c37107a7d63094b8b03e8179252c70e0798f2e2a48a9a23389fe0e8491b3aea3f296142770b0827636746ab10aa67a34da2690a3c6ae9a2408319ba36500dd16a4418f3a00d8dea02083c20a38c36163e73234f428f0a183c228f85ba95e828e99782c248b92323f941df3c18a9d020c1de37a858e00d91063ce83c245a8e9a04883c23c280829cc9755020c28616583c23a08a3e24385ba95e828e033a65e0b080d61aa808224692e24b98fe5020c0824b48fe5246ca1a304894a3f9891a4ae494b4af891b330908d1aad2b24ab8fe5077cdea00d91063ce83c221181de3c2a731077cf120f08e82393891a4418ae605e884637a858e00d8f3a28f8ab645aa4020a18bf63a6970219b908a112a57a0a380ce12c84c61aa89fe2808cea3348d4681fa0ca7b1a1a286a81de2e2806a0e4a62e7998a9a252508b37a80364418f3a16e4f132b9817a37a8e9a52d4f0f0ce9b91393c3c24418f3a00d8dea2118e4d3c2c3c230d4e4f3a08c362574deb163803616583c23a088d24418f3a28f8206088a7ca6dc859e37a82ce3c28e4e03c97565c0866e38a80f25e180f25e3973e32fa23d393d16a28f83c24418f3a3c28e8200d858e088a7ca081859e37a82ce1658e4e668976266b98761b9a6f63c3871e9088a5d393ce4e3c3c6627de4f0b6dca7ca0f0a731393c2ce67899ee165978a62486e66569ca937ac2860c6458f00d85960f08e8223491063ce8a3e45a8ae63938206088a7ca6dc858e167c2c687f458f0a183160c686620b38dea03c859e163971e5cc96f62868c1232fa655393ce4e0a1a40200d91063ce83c245a85ba1aaa59203384b22fd8f0a0fb8b4e2da934e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d484f617f85ee15284c20298096054854e151805a1768b921cd83da1f49f9a7eea00e091849a3548bd200447d312885ee17685fe0409a7d1d4c096128852217f860217b9cd674884e6743410339783d26fa9e8a3748101133df1679f84e67cb44c37899e061399e1d128c00e02585220159cfa1309ed6128854a783854e7bf84ce2149ef2085874f16e8dba7c144cf2e4874e2f48d5232190768be90e644c8d0a8808c227c18eea2298e5a3d08dba7bc44c301584c26fc849711c8495130c4c22f58056025852273e800e301820a1339ee608285ea78385ba01d87da1049aa66a88b920dc835a0dba01a79e875221188520669ef2058a35e36587f61f58592281863318c8f161c4475302c815210487360f6874e41d90163d5a27a09185d673a45eb01d820a0558e6215687d28ba8199133c52273e80762f58c061d2866211b841e89e9e0e0558e6202ea8e20668a460db9b6e24281e9130c056025852273e84a301b8bc5003c0961488056003805a01b8bf6128852214584c617a44a314885161339bfd003c09614580560038b2e2f584c27b79f0e12884a61809f626ff81027df44c30038bd62cb80562058752130849e7c586020409f2d1d4c0560038bd62f48b21003c44a025852214580561d4800e1ff9ede74184ce7c385ea12886027d89f7e397902e0db9e851ffc752003844a2e480961488c7a1278a8e73f9e1230b808a05581f2449819a41e87fd31ec0561d4800e7838b971529ed51d4c44a1078b920258516015a27a2e5912641e87512fddcfa2f1c36e79e4b971128b9230b8c2a3548b967b79f0e12886027d88e5e7df4b972a38b237b5854e7bf4a8f130849e7c58e5e1809f2d205c8166fd849e6fc481712c84c67b5441f2e490125fd9021003c44a1258b920258522145805617a84ce13184da18a9cfa60188461d3836e41d90828be9e7a4058fca44c841e3f38c2e003a29d133dede74184ce1809f620db9f7e1399e8518ac4c673e9e0e01d820a97145eb6fc9bfe6ed84c270186020db9c226fa84e739783d1125cbd61eb805a2e499ce2a08cc69f643d301b8b9210684e60f4a2fa3308b2e44c8c210e4c46e60441033978b92016849a040874e3348cc637c916630c4103420a2fa3dc913237c8cc230c40970409f422e480961e780560e49ed9106c06e1d4439312585fe01b9e81040c0961e780567b68bca32b844a0e49f3e0409bfa69b970a1299f4a7cd9f0a2df8d662f58c2a448860217690163f89f567ce8dd220541030e49f3e0159eda04086027d5439301585ee7b641030159eda32b844a025879e0409f0a12784aa7cd9f4a3598e5e30c85fe44991327a08fc23e680520bb9855040c0567b68cae11280961e780aa0409e8201482ee03a8f8e0e48267091a1bd040c05617f9ed9025c0567b681026fe8266106844a132849e1309f4a7c29f3e18a9f4217f80967d58e5e7a082ee1769f3a0918a8d025c09617a9e827ce8a6f01482ee09188af70ba1be3ef462b09980567b6841a1329f4a0408b7e6fe87ae016849717f86021259e81106c1026fe80567b68cae7d08b92016862a7d28bb227b840e7408092180885e7a09f561068fc518ac0567b685fe0409bfa0159eda32b9f421eb805a2e49e8218a9d024d9841b180841a7d5462b32b9f422e484f6125df561d4841b17685ee7ce8f5a7cf42670409bfa0159eda32d95867cd958209989ee32b9f4a7d085fe17b87ae1259e827cf83160bb95e9099ccb656195820db844a0159eda1809f562e381026fe9e8201485da17b9f3a7cf824637482ee0998fbe3f4a1be3ac9f0a37d84aa40c43931769f39040c0567b68cb601f9a6e7d28b7e04095867cd958235986027d5839211284a61339f0a7cf8bd63978c264489126405907a9fb9e1607b80ba33281369db836e21191767a08fc67d043931809f56561958269b9f4a32b9f4217685fe17b9f3a7a09f3e374806e3978f5a0f48fc61e988467d1820e33241030159eda69b9f4a2df807e5c284c62f18bca7d59f420409d0217685fe17b9135040c20a8d7814206682ea0a188467a08fc601b8ccd015ccb65f9852a2e5851e14c9ab27cd9d020159bfa01d820a04084da16e87da0e4813a0508e6202880c6030830a0c48a067c297de01a80625f6845a2f58a6e107406336380610e4c0767cd820a13687da16e8d4e6ac97e61e7841a066835a0db88ae18a87d27c29e160e49f4a8b783f11f6c0be0c181311f4c5528bc462b13680760f980c227d83060c4864218a863aa01a80e011441b1e79f36136820a16e8d4e6ac97e600981568d49e160c1830a0c483f25f683927c2869619043f336387da0348a06104806301885910e4c45a2f580b29f741031478532740810201a9775040c51e14c9d025dd83f2601851e0159bfa14c9d0214a9f362e58cb6095841a3ff9002401900a4058fca8be90ea0e497da12181021e787d21e7851e0159bfa2e58cb63318d621d39f461f88b21040c20a01d8bf612c9f0a2f58102) (ReplayFast.packedGroup 6 0x2f285da32b844a18085fe148970a132849e01b84a20e49bb67439d1a7489cd6742841a73f44a37f99faa7e39fee70c9e967c7841b1858e5e0bb8246411439321e877d01bccae12784ca2f2970a176844a17f806e7a69f927059fae29b9f21097cf8e037406f32b849e2f2970a176844a18085fe358806e2058a8e79f9f127c5825b1ec8c320bb8052040c2464498fc2096406f3588b7e1128bd60049c067089c023978063106a61d004c39268a400b0038096148851601585ee0048b7e6a89ede73e9eee023806e0029ef221e819a0dc835a0db816205580621d3844a12b9ed62f58a8240890ea034879e30a8c2e3538d523969f067bf88b63d040d31dea52aa0b913e25a895a2758d9623340637bc9bf21f88101002c06e0239aa66a880626fc84da1f6800a7b580c227d813a0c487ce281863a190400b13685ea78385ba02387da35888d26a99aa22df8c063218cb60978fbe448800a1e781428d7813a0c4819a03188ba0dc835a3a088720348dbe42f8e7e3d1400b02c8bd60028426408905aa0880d27bf400b2f58c2239684da0f6860e1ae82ea0c285f61759e7a7c09ee23749f063649efe229a20245191160029c2d097de0e02c8bd640590e6109825ea089efd097cd361559eea0e786f61bc86da5cd40633588b7e1ec8062783825e1529ed6128855a7bf44a32f48c2a0e4d66e448425f11c8b95018c0d60678152029806101bcb7e08281f20859bf27839ef205480a635880630189efe229a20201b81a9018dbf278387b2018854e7b540d33649f05018cbd611c8c2a9f5a279004cc8600485ee7b79cfa7bd9eee1378bae0979ef217c80d202a806207c9e0e05483920289efe2f98c6a3a49829028cd5602843933538d8e7bf80a32f888a606a8d0e01bd05a3ee406301885b9016c08e8bba1e9003c0961488516015800e028806e17b805a2e49ede73e9ef6137825e7bc88521ea811641f90ca01885ba07c9e0e2489efe1559eea1af85d67b8425f36d8b6101bc0a2035800e02580560e498067bd806e0c5825d107c0a60168b921ea8bfa045425f79e82ee1459ede016873609785e27b882468b883f30fc9e0e1529ed611aa1bd097c74a79e82ee1489cfa09785167b7969a33080625a4406f0158392025852201b43f30f681520298f550e4c0a200380961488392746836e1809ffe7eb805a7a682ee0f485da7e443d32e483d10e4c0a20168b92025852214585fe0fc9d0e73582ee18085da7489d0a8da82460e443f317f805a2e489ee18084ca1769f627a19f7e7d782ee0f4c2463a383933349cd9028c00e0258522145805600480a20e49bfe6ed9a46705439369b9fae1809ffe17f85da7a683d27e440a30159bf2015800e7bd80961459ede1489cfa138820a16e800e0159ef602585167b7806336c9f05004c5ee6a89aa67b79cfa6fc9ef6136807608287da8b785ba17a8012050813a030806222e401317c83f1003c0961488516015800e1e787ae1e980a2004810317b9aa26a99ede73e9bf27bc8102136807616e81428d7813a39887da365831206680c20318dea16488ba21a887e0d68631028c5fe01bc36e73e401300387ae1e780961488516015801279e9bea7a39cd67a184c601fa916082814204ea0161769ea299280c20b28a4a7a28e5e79f865611b86165f3401300387a61eb879e1d287360258522145805601b80127b79cfa6fc980604080760289ee21789f020978e5e107814204ea0160308a4a0e49ed5107c52273e9bf201d85167b7806e11288161079e0e18a80ba21181363f182ea333441f2f58b9202ca27a30d9012331907a3f140a36fc80760f682461079c2e0ba814204d844a20580a202e8bd6783a27a054a949107c2466fc80760f68fbe3f2841a04e8e620289e0e0548f6d106d01611288162f586163f3425f0dc899d004c06e00387ae1e78736025852214583da18085da0049f7e7089f9a74884c601f820a04e8e6209181420289e260ba815292b9c2d004c5da01b800e1eb879e1cd809614885160f680127019f627439f86131807e082813a398824605080a278782ea054825d004c5da01b800e1e987ae1e78b920258522004841a6ed9d1674284c60888f5a05087560ba8cd28da441b397808a04083d270084c604e814280580c20b2a30a28c83927c443d301b8b923d68756334961d040c20a0859c11004c06e00387a61eb8b9202585221458cb67419bfe7db9f5e0838f5a33288461d5400f0258516015800e7b7860217f85ee7df9e861399f61003c00e0258c860f684a21d4808a13d840e17f85da17b8b3e00485ea130815212584ce2f580b20409ea27e69fba01b861611b841e10941032e48736040806e10683d241d8e5e3d582467e141037a29e8e3748e5e040449708280c227d844604e82ce8f941032f5846e4374013128800e1d485ee17685fe13d801270181027084013128800e1d485ee17f84f60048496133401300384a21d484f617f85da17b80127a881027a3401300384a2)) (q (ReplayFast.packedGroup 5 0x8281f26fc9e0e029836e0649e7a0bb805201880de038849a1e79ef62eba5c9018c36e79e80520bb8f923e78fc243a9c2e7b885e27c097d27bd8d6239787b21268c31016c05602585220049cfa0039eee00298061459ede0188e5a01b9aa66a883720d6836e016808a7bd8bae0308dd63858c962a19f05030ce5a02397d27c18a86913a82e086408b3968e5e7c09f061788bc23758e167b88c963d18f061af9ee9018c01201580961459ede1489cfa00298060039eee01b9ef20239aa66a8808a7b880d27bd8b7e35883720d6836e0169e7a1828dd60309efe2f480621ec82ee014810230840c36a99aa28908ece3c09f05018dbf22f480c278385ea1128061030cbd26fc80ea2059ed6a0880c2451813a44a879e30840eb2f5846e61f40d301580960028012601800e7bb85167b7852273e808a7b8808e0db860a0349bf21fb84e29ef8142261a015034de7a091852273e808e1459ede03582ee014831670b8fbe0fc928649e8cc23838e8639d92728b28219022c06e7bc808e1cf9aa66a883ee17785e279e808a7bd8bae0dc835a623805a6fc831637782ee57c9efe3559f0636c85ba5ac8c622658219022c06e7bc8d621789f022e385de79e83ee023873e6a99aa20dc835a0168a9237780ea02280d244882ea0bb90166fc89f67b58bd689e9e0e05580baa38819a0118136093a44e1fa87ce7c190be16b8f4903adaa66a8844a126846e6fc9ed6030849627d813a10f8a46174824e19040d33588b8e79e808a449912e3f0904a1a3860e174823e098408b30c8c261ec8bce2f59bf220584967b5406f023821621e87de0669ef60dc836e058815679e80d2783879e1f89bf20bb805212680a603a8f923f0826d004c00a0038096148851601b9f6a7449fa61809fde6919fd639780127f482160db9e921769f8a091808a7f88dba16e844a13190460bb9c0d022c6121859fc21519f19004c522744836e1459f6a1489d126919fd6358808a1809fde7e98e5e2e39e92004840e1768b3e7e28dd209180ee70384967c68bd611b839103bc49a09640131489d121459f6a6919fd611284c61279c0e0049f1901bc00a0258522145805632b85fe180844a176806e7419f627df9e867d78b8e374824603b9f6e1069f7213584aa6ff9f0e0bb805222b441b0918dd22e3844a3588e5e0969bfe1299f0e2f583931858c260f7a296449425b397825903bc09a32b844a21e87de8aba7ce7dc879e6ff8e5e37d82ee03b8f9a45b406f) (ReplayFast.packedGroup 1 0xe9a01a0ce933a0c64057035a215004cba635f8ce5003e8e63b38dde182400b0158096148801273e800e7bb800a60185167b7806e7bc805a))) (ReplayFast.packedGroup 0 0x630f291fd016c2c6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,27952979976),(2,44646509),(3,8954110554491028),(4,32140285161),(10,61429389),(13,66962073),(21,9430825713177),(22,3970781262942909076),(23,55648321),(24,17143555240593),(28,114241),(32,8743779861047),(40,1025761600643371111430),(50,15829951401615),(51,22724817544),(60,21512909343),(62,21640823327),(63,3284260905296364086),(66,1097289300972125953265284),(69,5840507096467247620),(72,21506589215),(80,13766483845257),(81,17626476175935),(86,7188488942567488),(87,8987161398162573),(89,14177053777542),(92,104107),(93,7118946850904203),(94,16265550367),(104,22724817553),(105,8743639359553),(109,11016496292491),(110,6836920374337156),(111,47411683937),(112,41755271),(114,2199366597185454021766),(116,30253334161),(119,2375008111168722665114),(132,7366887130079885),(135,16385488820878),(144,1108916347364581606434),(148,12252775786643),(151,13654288373124100),(153,7009610039469812233),(157,33462235795),(159,7508385776354449),(160,2300120915566213276301),(162,8950866227009601),(163,17625670345385),(164,7507624616864913),(167,8741766837915785),(174,1744586272639686681858616),(181,93843),(182,3501489495608204420),(188,19248976242696),(190,16317309628629),(192,211791),(197,12665898739848),(200,17131724417160),(201,17694254547609),(202,2292234225090049049),(207,8986886527348377),(209,23932512403),(210,8744181219902),(215,57610650204),(223,19657937923086),(224,51435045438),(225,38403325454),(226,19662099983374),(227,10066995192540174),(229,13078217176214),(230,25543392910),(231,13078217174158),(232,13078081645710),(244,2111524470662375940),(247,21043474884114),(254,7472853366677513),(255,2217886949581218223244),(259,30645766788),(261,5912705703813616136),(263,3840672102620681),(264,10351222039006729),(265,20217230544390),(269,3680858732066013753),(272,32256368689),(273,15829951401606),(281,2143143165754999853604),(286,8174891275718697),(301,8329029759496),(302,64041616),(316,15966585308808),(318,8734916121),(319,66713317),(321,8328092872223),(322,61429386),(336,6367751110675431967),(346,17556534023823),(355,14045658821264),(359,21380801166),(369,47270113360),(372,32528492178),(377,4476743347355161),(382,17625668504248),(390,17626477194911),(391,6486041946020408),(393,47277457945),(397,4060854153686100105),(401,151305),(402,13081444705446),(403,4476745908531231),(413,7186149386780703),(418,19662099984910),(423,16929599869593),(426,4602343562395082921),(429,17556950045337),(432,42160645162),(433,8175442375035913),(436,1140012284258481949708420),(447,8740407098905),(458,3699789717421244569),(462,14961138223585857),(469,22278552193540),(471,26130479638625),(472,2356435935909907885713),(473,8495679036007052),(474,34279889553),(477,15696548434117),(478,14595962014340),(480,15696547383940),(481,10384342939601924),(483,8458012549489216),(484,1996074744839822970500),(485,3419218112707632),(486,33476156052),(488,51035562593),(496,5912387943879447048),(497,919961765460238958187051612),(498,9859947972275208),(505,3970782161138690185),(508,17072550654041),(512,8177439543233732),(514,15970888681608),(516,8776879538801800),(518,8323793436185),(520,8744182530622),(521,2900432447259251848207),(522,13834752984389130),(526,29493690908185),(527,34288812727),(528,16451657373322),(530,12599330949256),(531,8494925137920145),(537,8330240348703),(539,17070915895901),(545,14315832778760),(546,28642218644),(549,16245767637132),(552,1922161172281818157702),(554,2292093695785998921),(556,11761421947805257),(558,4439367835569164935),(559,16383207118022),(560,14321487285390),(561,16383207117966),(562,16383207115918),(571,16802683465),(574,1140012284258481949706249),(580,57612223064),(581,26130479634524),(582,4477021447289904),(583,8743641181721),(584,6056750865802366991),(589,2236405857767107429538),(594,17556546625183),(600,4331351606977702032),(603,16247378249356),(604,8742154559519),(607,17077404185),(610,30254925972),(611,55448976918),(612,15147331848340),(613,127701),(614,16796599290004),(615,16797136160916),(616,14868009003144),(619,14664268853905),(621,4476810187783706),(622,26267917777943),(624,4620463864471974057),(626,7786378383466204182),(633,8813096587072666),(635,31316855437),(636,11770662554756),(638,4602484093718705294),(663,51035562588),(665,34291184369),(666,4404720629986329),(670,34273579679),(671,4370915752946185),(672,39487557129),(694,9058976347293836),(698,24204447889481),(699,24202299093072),(700,47270115416),(701,47270115408),(702,14659971525768),(705,34426708663),(708,34425127632),(709,15491466895520),(710,34418831519),(711,17622442811552),(718,33317919),(724,4370915752946180),(734,8606204609116),(738,21640813087),(742,4476815288859673),(743,20081801185813),(746,8743765175833),(749,8459665037886001),(750,20218437193225),(751,4476030499710358112),(762,54357663),(763,8213862748890262),(767,17626476948152),(770,2301058793629967282313),(771,6633563740329513520),(783,4602520039787431074),(785,513568694146025347489278097),(786,17064079454272),(793,17074703667395),(796,8743643562561),(797,17074703667368),(802,30248890015),(804,8354875116201114),(805,30254932128),(806,8743639365697),(808,64073941),(809,108330527),(811,51728549),(812,8668024526164630),(826,63036108),(827,8605126668368),(828,25854782762537),(830,2069319032077952237082),(831,26334743264312),(838,9024754719489166),(839,34418830032),(840,8531211577296034),(841,51035564124),(842,3826240147517147212),(843,4477018226048538),(844,17626474857167),(847,108688),(848,2309849820165933967504),(858,7426338631385907774),(859,16930540701334),(861,51035567181),(871,17132664728724),(880,11725002245199964),(886,8985096327357593),(888,51169772120),(890,21380803726),(891,2254513485438270998),(894,16265806367),(895,15490927663776),(903,34291178679),(905,33462235798),(913,4620674625356528802),(915,2143575159334315774473),(917,65355417),(921,25854794059832),(924,25922426403896),(926,4476745495641144),(934,66928281),(936,17625670340792),(948,15421669438041),(949,51035564140),(952,8668436978558105),(953,1155105406568379756600),(955,26267917806702),(956,26267917806654),(957,26267917802558),(958,8988395667537550),(962,25549696675),(963,34273575071),(964,32260022326),(967,4262334279466521),(968,17626477227198),(969,13413025589534768),(970,17626476174526),(971,17557085609150),(983,7081983121665035268),(984,201485),(985,7154040715702963204),(986,203559),(989,56001623117),(990,30255718545),(991,7732335187937758230),(992,2292129433137478712),(993,1044226431070402024518),(994,15240887951174664),(997,203529),(998,207625),(1000,17693045806308),(1001,3970782149960547865),(1002,199439),(1005,207631),(1010,204565),(1014,4263987179180569),(1015,164639),(1016,199475),(1017,1064426750417419538861188),(1021,2291251243922454),(1022,221983),(1027,43109365848),(1030,7444423398232464973),(1033,2183901135422660664),(1034,219935),(1038,211767),(1039,1127379272807156823062),(1040,215863),(1041,1108914338275098898450),(1043,211771),(1044,213819),(1045,15486488490641),(1046,208751),(1051,222017),(1052,6415117670436895),(1054,201541),(1055,203589),(1057,6853402574468740188),(1058,3699788616700867217),(1059,1044190260436247273480),(1060,217929),(1061,219977),(1063,7588219999861902358),(1065,213837),(1066,217933),(1067,219981),(1068,4295601049061874729),(1069,33349026457),(1070,217935),(1075,208721),(1076,47411683932),(1077,7516303143849202714),(1078,7444245549811274778),(1080,51438220365),(1083,215929),(1087,41755199),(1088,4602449119003898018),(1089,67224217),(1091,201581),(1092,16588422853265),(1094,33468270233),(1095,62215835),(1102,34418831505),(1106,17556945877152),(1107,4602449191089046690),(1108,4404719690462233),(1109,217969),(1110,188199),(1112,15490524463249),(1114,44380817),(1116,8744182496793),(1118,24204447887433),(1119,1750638092752010778),(1120,1792762621681474276484),(1121,11300861594058266),(1123,572496579138410235064342),(1124,32274489997),(1125,8315627928308237),(1126,2256100638004920888),(1128,8989158429770905),(1129,6836922119166601),(1134,4476739048717849),(1135,6838365632402564),(1142,21998972989481),(1143,26328300023849),(1144,312045736086083322776580),(1151,17143555244177),(1158,31990040206),(1159,41757841),(1163,19493339679),(1191,1681505132091699915806),(1192,42966741047),(1195,17484601198234),(1198,34149074591),(1220,42981425719),(1221,30247042705),(1223,8744167829040),(1229,41759377),(1235,8323795279903),(1239,4476739050814998),(1243,22075757606939),(1245,42966741033),(1249,4475100085782),(1251,17062715423),(1309,4477021447282719),(1321,20573385247),(1328,24603868817),(1331,2032750367912719618694),(1333,16515260777009),(1340,3176526765560449037),(1342,8743630954521),(1349,14658763827340),(1357,28604365044767),(1358,16315023724741),(1359,59089049),(1364,14045668520580),(1370,15482455650847),(1374,17482160576577),(1375,1201365937606770841125401),(1378,16797136165029),(1400,6415121025106489),(1403,30248877718),(1411,8493544830476942),(1413,11302512470536724),(1427,32405557919),(1440,21600898939930),(1462,4494115958587740834),(1489,4476028846138249758),(1521,4041639283470139961),(1525,8175442373722153),(1528,5781250957926948),(1536,9857680237408788),(1551,9024343486066841),(1561,13237654830219801),(1562,6415117267010105),(1566,8743630961712),(1568,38553315420),(1581,8953347644386928),(1586,47276409424),(1588,33612203679),(1592,14113703256128),(1600,8989228102435006),(1602,65885834),(1619,7508384828437137),(1622,26190861070384),(1623,8389986462291622),(1624,4405824848162335),(1646,22005416226857),(1672,34418826897),(1675,195425),(1676,8606340933729),(1677,9293627405898246),(1678,8668436978551967),(1680,17140997254809),(1684,17143550808771),(1685,8742247204226705),(1686,17555867672259),(1687,34418829969),(1688,4257884090183741452),(1689,17555867403921),(1690,31320526473),(1691,61164169),(1692,14320680120977),(1693,55937177),(1694,38400704014),(1695,6697699015999544),(1696,7009504486353544201),(1698,4474621125498032664),(1699,6203464102778889),(1700,34425127583),(1701,8602970779161),(1706,3970394376727765644),(1713,8459658733853248),(1714,53839505),(1716,2291988142534986814),(1719,14864921994888),(1723,8952115817449114),(1726,29583836825),(1727,16248049338001),(1728,30253352593),(1729,32808217284),(1730,24274784540764),(1731,38402539033),(1732,16248049867459),(1733,13237654151786025),(1735,33468268697),(1737,8947705116130871),(1738,33484286660),(1740,26195163918416),(1741,32400311953),(1742,8739563109429905),(1743,15421668110873),(1744,49888913),(1745,16378902418055),(1746,16383207117454),(1748,9024343482921113),(1749,17556937978518),(1750,11758256690336270),(1752,59091652),(1753,56732355),(1755,14868144796308),(1756,59085457),(1757,27423219853),(1758,16448426692230),(1759,7258857692533897),(1760,14539747974742559),(1761,2198916836179791387780),(1763,51304526401),(1764,17548070436506),(1766,2032968233056112547972),(1769,6857161249587763780),(1770,17622441762509),(1771,26267918565943),(1779,19257708261896),(1784,2292127782252592666),(1787,196477),(1801,4618734459232002056),(1802,16593123120273),(1803,18973426985476),(1805,55465242143),(1808,4295746323652600430),(1809,4477021058021438),(1810,29851473549),(1818,38403325462),(1819,8330640372232),(1823,213885),(1824,24274784544860),(1826,15973171958408),(1827,4477020783280695),(1831,17135753573012),(1832,51422460984),(1834,51035562573),(1872,48053913),(1887,31326309001),(2029,34273579670),(2034,8389367969652798),(2053,1021879155278530267390084),(2054,21516594318),(2060,9059871719006925),(2089,9023440716634148),(2101,25543126158),(2104,17479216169535),(2109,8317004497324045),(2115,2032983180077932245017),(2120,14521324611720),(2127,2198916025699580801072),(2155,8318998419644472),(2167,51304526367),(2169,1750639122732821512),(2170,2309849960703166847620),(2171,25543392918),(2172,19662508932634),(2174,1173410944405886176938120),(2175,21380014734),(2179,15147331818117),(2180,17135753573000),(2182,5173233621013901846),(2183,34418825929),(2184,16935246204054),(2185,16385488818830),(2187,17274131786894),(2188,15967659050632),(2189,16383070510219),(2190,4476814886206520),(2192,8425243860378778),(2195,1201699009486669683989658),(2196,193345),(2197,2291726768534783802392),(2198,7755433908709509),(2200,25915983163440),(2201,21043877537298),(2203,11760322838567497),(2204,13081444705449),(2205,211743),(2207,6891571704267030038),(2208,3523669570886154),(2209,32805857940),(2210,32805065364),(2211,8318658068945035),(2212,7335878509758284834),(2214,157479),(2216,26267917779511),(2217,28506688165),(2218,32677944036),(2219,27432946341),(2220,211839),(2222,8988395667546281),(2225,8847524773337740),(2226,9024343485289144),(2227,8953350883729571),(2228,34289608370),(2233,4458087161577702562),(2234,31998188233),(2237,64078549),(2239,17551438220433),(2241,17143951617705),(2244,17626477227249),(2245,4581015158513762847),(2246,8988677133927586),(2247,17556934832691),(2249,17626476176031),(2250,48053905),(2251,38403325465),(2252,7930802914541198),(2254,220001),(2255,34273574545),(2256,32274502889),(2257,38403337759),(2259,16797136956052),(2260,11565311006345),(2262,8989294401258658),(2263,13766481745545),(2267,28672831051868),(2268,2291252317664278),(2269,16798347274957),(2270,8744165195290),(2271,19738880660506),(2272,215833),(2274,15490927116433),(2275,4349084185837275305),(2276,13080367537263),(2277,1485095454364371966786586),(2278,17624591610061),(2279,29039083673),(2280,9024343201890457),(2281,59076255),(2286,34423030417),(2287,4477021053038654),(2288,196431),(2289,17624591612105),(2290,151317),(2291,32806906521),(2292,8738860575),(2293,8989020060222626),(2294,8743644327449),(2295,4620675243831819426),(2299,1894291771749365517444),(2300,51422460976),(2302,2290839871045146),(2303,17077404216),(2304,59076249),(2305,7506937153662100),(2306,28636430489),(2307,4476739046882841),(2308,1750638092754107930),(2310,13353360888966),(2311,16591649610400),(2312,195393),(2313,8738848281),(2314,17549015999641),(2315,34273579673),(2317,17625670316183),(2318,50617151536),(2319,47395926064),(2320,37732249648),(2321,59091573),(2322,11266773109730857),(2323,30252831392),(2324,572496741761678349201456),(2325,13248581618389529),(2326,17544983164054),(2327,15491464532640),(2330,17625670340761),(2331,100204087),(2333,7330465538974344),(2335,4476810993892408),(2336,37732252728),(2337,215881),(2339,26328300023856),(2340,14818675486108680),(2341,5912388563428479496),(2342,19662099985433),(2344,22005416229944),(2346,13237654554439209),(2349,161567),(2352,6836920374336134),(2353,14658763825797),(2354,5588619561984085017),(2357,4620463864881197257),(2358,8318658069502604),(2359,5984586550283639364),(2360,14109008013457),(2361,8330640375321),(2362,25543126161),(2363,15139800160277),(2364,8777846453801656),(2367,1995748863673328013446),(2368,49888921),(2371,17077386774),(2374,4348554215717937804),(2375,33320479),(2377,16383207119558),(2378,16863704746628),(2380,29167271566),(2382,26267918593086),(2383,26267918594622),(2384,6836922120737924),(2385,13378667727053355),(2386,1097437019286539520254084),(2387,2078759212486459722884),(2388,2078759212487132914313),(2391,32400839825),(2393,4494256902109507768),(2394,290681581417453893118873634),(2395,11757088458445326),(2397,9022686680399502),(2398,14866131792534),(2402,51304526398),(2403,17548210693279),(2404,27022147737),(2406,33618519735),(2407,8668024523800214),(2409,25854794035223),(2410,55941833),(2411,17557083483807),(2412,7050432593597062),(2413,8847524772546700),(2415,48054431),(2416,32405557920),(2419,38419578393),(2420,7751577682121349),(2425,4060994891174455437),(2426,14821364293742648),(2427,33462235784),(2429,38402551327),(2430,75001375),(2431,7612490271502984),(2434,26267918564407),(2435,13699912116360),(2436,17626477228782),(2437,3718013432088535576),(2440,8989158439760056),(2441,32400841358),(2444,6836922119429764),(2445,1792762621682012202116),(2448,22967089928777),(2449,4349788698439657617),(2450,16998448837268),(2452,13837351069841),(2458,406627905607800856160527223876),(2463,62215818),(2464,14539747976844319),(2467,4618172045046598153),(2468,8178535827067558),(2469,8175443316396708),(2471,17071126559),(2473,2365785584796439774370),(2475,11635106588817),(2477,17626476176062),(2481,16383071587487),(2482,7047339142091398),(2483,195359),(2485,1173570163732780195902),(2486,17622442807968),(2488,8743639346719),(2489,6413467581968921),(2492,32805062804),(2493,8740320220344413),(2499,16588423123601),(2500,47277458008),(2503,17622438854801),(2504,17622437806225),(2505,17626477212350),(2506,13078217174161),(2507,15766344014484),(2508,14664681472153),(2510,25543392915),(2511,19738880664602),(2512,3428728344696873514),(2514,15969947823752),(2516,1921962380580192330382),(2517,47270115353),(2518,3500750621911618697),(2519,3680295232362003992),(2520,3843905729190772372),(2521,2365785303046307806370),(2523,64072345),(2524,13484357070920265),(2525,9859946764315668),(2526,24206058496073),(2527,17623903435341),(2528,32805857988),(2529,2226532449980006869137),(2530,24204447887437),(2533,17626474853023),(2534,47276409436),(2535,8953906156130998),(2536,34418829984),(2537,7048439730082438),(2538,16929735394966),(2541,24202299088457),(2542,32405557913),(2545,11758256689549838),(2546,30252806801),(2553,15967526671012),(2556,3500680253165605508),(2557,20218434833935),(2558,16515255534129),(2559,33730668684),(2560,14524547674772),(2563,16934844335766),(2567,9291426235683332),(2570,15829951401609),(2571,32808217236),(2573,2078759529145810095236),(2575,8736751118),(2576,13237654827074073),(2581,8318997345902640),(2584,13237654147853849),(2585,4406030335507504),(2586,2255888631291473968),(2587,17076600345),(2589,47270107673),(2590,55915125),(2592,17557086126263),(2593,4602518591439195810),(2594,42979328574),(2596,7048441742037636),(2598,16514325209152),(2601,99678797),(2602,17077386777),(2603,60141781),(2607,24202298039885),(2611,8811240487490714),(2612,17626474052791),(2615,4257882987718301721),(2617,34157226730),(2618,21601972681754),(2619,8319001795024952),(2620,8987504601809041),(2622,7931148401453188),(2624,4257883261515100209),(2627,4476744293707807),(2628,3500503712831707785),(2630,14038541081220),(2631,4476028848290484899),(2632,4584398230452530326),(2633,3970535319828247700),(2634,16257400345),(2637,17484837060127),(2638,47277470305),(2640,4261784124669466),(2641,6697629222511246),(2643,17548210688662),(2644,16257412639),(2646,8315627945368112),(2647,13237654554444343),(2648,471221006171961607495065049674),(2649,34288812689),(2650,9059871719006865),(2652,34426707127),(2653,30254931601),(2657,99905055),(2658,51067026012),(2659,13449174320448031)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33399,get4 s33399 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33399 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b93911f4d8e24d646c725483ba325412b017938a1f4931a19e82b238a812a288920618a8aca1cf86c64d4878a239918e293936a4099b624de46c7353805e4e2862a695937a23a86c640947d3481805e4e2a32a4aa80f24aa80fa0f1937904ad206017938a1cf87423018c124d4812a2038a2a4da47cf1c28ef91eed22e4aa47a72899b651e6c73e1d08a36251a38d1dfe7962c646c72a9939118cc70a18682de88b405f01789964da44e71cf87462b09aa9138cae225e8ac26bb42e7138a05e811851274f40e30eea389022cf3644e405f01780e24a2808a03884e62b59a424d1408b03884e60b986c6017808a00da51e515408b1838a3a2b5808a38ea51e4a440e31398a3a2b582e61b18332017862a1df80e2493808a38ea37a4a440e328e80e249787ae47940e32d98b4a211881e2aa80e249d8ce20829caa32f92924678f366e8a681038d1e61b7833218c82aa00880323cf80e20868952496924a04f88d64e1a3721239ca51dfc4e61df8ad6690873e69d93291dfc4e62b59a420b986c60cc862a2d98b5a1df910600d8f3e1c48d4a1e9a37a1e647a725e8ad62ad80366bb91063cf86de2d98b4a3308ce686d835a340896e4f5479b3cd8f3e50f477f1cf91063cd8f3e69d8aaa501820a4fd46136cd9221139c4e6017926e0b986c618493320af83321b7a372199930645a92211cccece2ad98d11b1c62a13992ce01792461b192d600c803e00880422b59a424a786da2d98b5a54f803623492ee35287123409fc91b1cf3e441454f1b884f5139c62a0b984e6153873e69d9401153cebe2a987321b186de0cc9be215382be18493491b1c732008804200f80321b192ee43ca2b291b86124a747336d582aa2a9873e15386c643d9c7e3498de609892c51b1caa69ed8af64ac88d269c91e9153caa63af86de0cc9c6a4e18fea4149c7e150e5461b344e70b9805e18a92460cc84e63af8aa634b929238e854e43c854289da1f2493454f9ed854e2bd45431c18541139c05e4a242e701784e60b98996499454f49688d223a9a5249d44e70178b662db8ece39598d22af92650b9c2c66d540e32519a51017c05e18a877e03887a61b88ebe2ea82e61e684e60cc8a6a15344e71ee867e1988ebe2ea82e61b88e5a1cc91d64b3929a285a7128ef834a43c90fa44289c638c8e2e379a2b2921a38241ba3063bd84f61c992b234192d616584e610a8c5a1b147bb1b88ebe909872288e92ce41a89a6244479b25e877e0178ad618a8ab66bb832e28e80e21e98ebe2b287ba2078aaa08287ce4b58f3e1e647cf1b8953626d90d51eec97a1df805e2b5862a2ad9aee0cb8a3a03887a61cf87ba4b1835626447bb909832a19f8d021ee89964fd47bb08687ba4be42e7008804200f80320b9929e386a86d1eeca3a3cfa3991ebc3c68e247a72659405038cb6e0178b663b398d22af94060178b6e2d9877e3b398d22ad8ebe0388baa4cc836a96f40e31b88b6e2d98ece6348abe2ad9b3e2b0a7126a590f671f80e2a299321038d10a41b872219f910a41b872219887020389b4247b44e71e288e213982fe1ee8b8619fa5691a8c6a203844f73b08d023bd405f1df84f61b7833229a805e153c9964fc405f28e8f3644e899601744f713d877e15392ce3cd8a3a1e6d13a47a454f1cf8aa6285a71243d9c7e3498de66ca92c50b9c2ea008804200f80320b9854e1e6929e6a592cd1e6c6de0cca42629a866a4cc477f26594011d4ca42259474f48a9caa484468f1cf87462b0888d18ece3a18e44f713d862918ecf328c944f71a39a921a3863a50093f26cf8e3a6a5a7124ca90f20b784f6186870a0c08a422a6a8d24e783a233d88e222c468f18e8e3a3cc8f3650093f64fc9b3e6a5a7124ca910a13d906e3a580e24bf864319f99b918eca2e6d94633390854d18ad3da1cf9b624f686324fa862a49893624f7863a4af86ee17989964f8463b4d8807218c93ea4f9862a49893de285a71243ca2b26eb93262a982de18e8c9a4f8463b28b8e42a0346334f7862a498936218c92be4f99a964c9a33e485463318a92624d883321b78a6a4f9462b1cf9a764f6461301c9a4117ace0e098455b2ab9af9155caa62de426328c8261153cad628ea80d13dcae20b7a80d139ca0e92544e31388526146a0f1138dda61439d85137c42a16e44db74e9d821479dd1135cd122ca8d15028cc8202844cf324a341132ca3a3cd8e9d131c87a55444c37689d3a1439d8112bc29690144a79c489a694e44a3340a011127c50a162449b11da0c1125cc123e0447f079895d106c452850421b39086a208643f30f180f10e4c70e6d0426f3ce8d31098c296266405b95e8059096c2961e6424f26b994e9cc423f3cc8b05086ca3a3cf89c1082c8de32f8eba2458d0207cd01a46741eb0b18de9058e7ba42d410315685560e640ef8fc8ef503ac3ba47f40e30b78e4296740d31c2a8d1030c3e60f884ed00ec02e00e81ea486409738f8c3a3ab408b00c80420b9a80d01be0c611fa0b1) (ReplayFast.packedGroup 6 0x4a81a201780ce069c7de4ca92666a59401033c1260ef80ce6ce41330698131139c8ea48a413304c9239069c1320d3922e06983aa4b941a718a812a068834e07781a648b8132139a33e4b944e796f92ed077c19213941330d380420688ebe1cfa93a68c90f63799c7e16787a24fd404318a812a068834e0108132077873e48e8ebe68c8de61678d3d077db3644481a6077a33e48b87de4b141df6cd8a12077828aa2f90f289da32e8ca92ed069ca121b88e22069a3be23693d1077c1de4a488da0694133010834e068855a04c926e1a39b364f18732509a33e05e92cd1ccce22a1ba32a4b3468f068855a04c9221156c68e06840430d381a204a8042156868f9ee911248846132b882c6940870ea48455b04c933249b8a221cf931241990eea578de616793f104cdb7204c40430d381a204a862a284804218485c643d9c7e4d18ebe2a98eda3798559184c8da47e9b364c8459f28aa781010c0421f78d3d010c66e38a8a121cf8022010874200f80326cd894e4c4906641a90ee8ce8e6ea2f8c062008d2904cc73e008874200c8a361e6894604c42630ec82c6098434f01781a21f793f903bcec21b88d0203b42631c3a72906fc3b29ca41a30d3805e068812a18a8f5206f93f609894164ea886e51188ea434a779098c34e017812a0688f5206f93f20d3805e04a81a23d481be500862a017812a068834e3d481be4fd88ea3b48ced06fc05e18a873e06f93a650b940e50d88e22a9a77a43c90f68ac9c7e6e38d2650f8de60989276a4a9a963f692d63c48a7a4c241bf017862a16794164ea944623a81be9de459f2af859e0178c6618a9afa49b925a6a288e287589566b28965167c05e319873e1a18abe1678ebe0a8899e379861217da1a5184da322ef459f1a1941e84393ad0d3cad625e8ab60d3859e0ce9aed167c34e2b981a204a805e16792d650b943e6e3817a47393ca40aa5ce49da7ca48a459f0d3812a017862a16793aa51392de15391ca47390ba40aa26e97393ce49fa7ca48c459f2d981a22d6834e352805e319862a16792b24bb88e63048d0222aa1d24ad893e47a459f04a8b660688b5a0d38d4a0178c661678a1a30483f21848686a43923d184c62a4798c120f09ffa340923d167cae605e93b24e69b8e473902a973925a9f292090d3c05e18483c60d387a6167434f2ad98d2073834d184c7a634f434f0eba01a0e689de3c18b19068c12a01781a2184834e1a380364799232a4a91e91a3cf3a1df434f2ad805e2d98b6e1e98ece634834e48c868e2ad8b6e2d98ece63492c62b9817a04883c2497434f2ad8b6e2d98ece634897a2b59aee1e9873e1d1893a224953e0d3873249f8122491473348c868fa4a92c5184e9662548ad625e8ab60f19aee325833a167d3fa03c92c5077db3649741a306893a201793aa4eb8ebe1cf9a3237984e24e741a306881de18a8a0ea2f90f20c09b5a067a2762a8881e04a805e1a386121cc933e1b6859e97d92dd167c59e49f9a9651147331cc92de0b7a1fd1ccdb825114613283a8be43c83026d6819e2db8b4a184a1fe16789de0b79b6638594021569a964994613283a8be43ca2b26e383029908cf66d6819e442906e43d9c7e1cc80f218447332e286134bb92e62a88ebe3b6931237986111a3c1a207788ee48e46131cf855a1f384e24b1455b1cf84e24ca41df18a81a2156921218a805e04a81a215686122d9803e142862a2388a0e01785c6442906e1cc81de165868e1c98b061b691f9077c1de18a88e228385c643d9c7e43c830234d8ac2162819e9f18a62294923a3b78cb60d9896d1ccc6d61c1872248c866e47e468f36e8da61a341df18a88e228385c643d9c7e43c83020028732077819e9f18a622948ede48e41df34d8ade2b0874625e87ba1a3896e36e81dd1eecd362b78ac21cf874625e8da23698892077c58a0d681dd1ccc00a7fc9f5a8028daa2209f821449d25184cb6600f850a2b0873e1d1897a3d180726bb835a0d4889e2249d267d68daa1449f81156c8e26cd93d23af8aa69de90f671f8eda379873e4f084e30a8a6f1068c1a218493c5127c6da5a041a301781a2488433f25e874228c833d068d41605e92ce48789de6d993f104cc132201412b481812a01781a24de849e13892aa0fc9389138d2f64e2862a0ee84e23ce938269594c230593524c68a1a2398cf246290921f080da495855a4da44e30ee87d9127c05e4e281a24de93961278b662db8731127ce224aa956aa1b9255068c05e4e2862a06887d21ee84e212747d323a88da1f444e32a8935a0ce84e1127d38a4e58e223b08a122d9803e9b58aee1b590f28ac81ce3bb8cf6340938216c849d068c05e04a862a06892aa48b9389068c1a24d4936a1f7ca2a6d941a34bd938a23893929de90fa43b8cf28cf931904ac05e4e2920604a925652992aa0ec81a11f6e7a24da412b481805e04a93821f6937a254938a1f792aa0ee8c964da47df25482ae94393963ce8d1e4da47db4e098e24d6873e9c39352)) (q (ReplayFast.packedGroup 6 0x2d80ae039811605f9141045c85a3208d0e1358bda045814a431817f3d8817d052c90228388fd045cad22728f7e3fe91ce89f40e76bc9a6e68940df3208fae3ee910e4168d0e1358b262f6a53a33540a32298c8202c8be20ec8d0e4518f6a41f842618380a211280de2ec9a6e32b840e6f19daa0128115037da4a693844a74c845211583f67689bc63a486ba0ba83120c2830617585f62fb9ce67679dba0a783d276a409336c8d863668dae0978c0635380921578266052852a037845a72d9d5274a8c8222980b22f881720ec8d0e231859a118841a45195126ee8e923da823264184260c384b658c40df36b8d8669b80e62219df675a846202a8bba17f901e73b8f9a01480de0bb85ee77240e769b8dae3668d860f59cba6ec9cd217f846202a8bba72c8172404901e014907a3e681160399cc61e7861d0f5cdb236b9a6e08b8d9a36183d675c9bd617f846273d81721118c5e1349dd60bb841e77a861f8a986178ab8aba22644473618cae2b69dea21494c50f5da6e2ec8c820f5844a32b840e0128446118845e17b9bc9111dbbe75983df214877d0f5c8a636c8dae69b822e3618d4e0ec9bbe17f9cde05c88c654494ca3178c5a134953255b9d621ea866e0bb9d6653b94728a982ce2be43b32f8a7f64568d0d052ddf277f9d6e73388a602c8be20ec9a6e6f4814a2ee43b32f880b2753844e9fd814b40790223ed905a06a8d0e0528c7e1424267024855e36c8d863668dae0978d4e149852e099a02e78fa09682880b22f8814e229817206a88c63ec8fba3da905a9fd8426135844a166841a1838eea5448e921ae87120ec8231099c5fe69b8bb21578dae3668d860f5840e11284d20f7804e11180a60999ece876a0da867a7f6108c2ee10844477999e4a7829e760bb80aa2ee842319180dd099c04e029842286aa0e67b482ee17680de86482663e34423029814e22981aa3ec8f6a3e58bba18d9eae0bba0c90f7c00672b9c4e6f9814e02c88a60f6c3da9fd43d736c8dae69b822e1578d9a361809a2b683d60019cae7249be621588a6553817223143d70f5848e11885ee83243d7026804a0f79e6e7b3a1c6876a0da05380b29fd85da1cd83d6404a18a0918f5d0f7c152872a0d279a8bba02a814e22983db4078fb606a41531ea88565318c5e54b409336c8d863668dae09785861f48bf22ec9a6e12a822e32b840e2b680160128092111862e18f87de054852e144a0f684a9c5e215848e5314153187848e0f782ee054851672f9d8e1079d89054dd927799cce77083da0548736029824647843df1f487ea73c425f159856e09787d269b83de185861e10887ea17f9cf11fac51617f9ce1187dbc21459bd1108c4621084617756851675b442301487d202a84221459d962ee901e3e680de0bb85ee187442302a80521f49dfe2ee901e3e680de0bb85ee69843df09787d269b852e144a12a717a0ae84c804e02a8bba11885fe4079eb63e69a3603787aa0bba0f61f784d232b425f0f79db282f848681a9a6e17f9c727b080aa0149db2121a06a17685ee097a1350f7c3de121852280ea0aa69b85fe7159eb201480aa17685ee83a825f1f68616091846a0bb9a8209743df76d9d7a757851e2f89d3269b85fe6f19ce6176860217b9d9e76e87da1858246374846a108a29a0f747df1879a62144a1151f6c61e85147d31f4852614b851281347d31f39d4e1439d911f3c51614a9d2d1f0c68219b96c91eecac26e6428b0a299b11e6deba71882ee84640a302c80a11dfc1161ea907e4328921028c14e028474f392a2e5130c4c21d3a05a144a0411d3c526146a0ed1cfcab69b647331aca3a118dc04ea07427f2898635045cb9204541df077827d132ce3a132401332380111a3db02010462b6968041184da6601045c76c48041042c016042459f0eaa7510f2c3ca954455b985947d139ca0e45e44a32aba5e5124c3322a9917d121c532146a10111bc52a5f844672aea259116e06214b9d45106c45e81f852e74e406f01b841a119845e11ba06501bc45a01b8476121a0b9116e022807849280a441b113845a106401b0faa73a00689f200c81e20b6401b0fa801a00f816a0b6434f2d0801a14241bf71081be3568d5e7fd41bf7dd8d527dc41a73518949068c70e35181e6346894a3bf89f904acb662d2812904cc2c606f412b3399afd038d05ea2240cf0029f75017ca3a038405730687c1010c13203380420d381a204a805e18a8b662d681a601584e64b392228cf83aa35294263d384a1139da568e991e9015c73e1d0817a1398a36695921291389320f0880601591e504cc0ce010834e068812a017813205e84e6695a95247e44e748881de4f141330338042068805e04c933269591f904cc05e04a81a201080ce06981324b39a5647a413304c906271f84e648883ae913874e48e44e769581de4f19caa50741a748a9a5650341331b6a889033c0420d381a204a805e18a8a1204c80ce13981a6291861217190f247aa27697e91f9033c132) (ReplayFast.packedGroup 6 0x90c66a09047df243a5251f6e51e62947bf379988271a47ab33a85a2a56479f168982d1d5c59a1d54793243a4d91e1c66a91098011c5df821c59fcd197c5d6197439f394870a68e42db1c3839e9ce80420b6439f1c381a60798a020e7477f3d48f291dedc829c445b700b83e600783e288c84ee16d81351ddcd46010a3191d5c6661c6473726a898d1b9c6e60af8ff51bfceca5b6461b1868a9a6e446bb297a422a2246a710ba359191cf1218fc66a920980118dcf52034462f41989c6924405701580da3e29099187c1d605c8589185e5fa5e0460f2848aa63af871e418906641a9c7e43ba33a3b78e6e3588aed14ac6a6390983d149c00a8db450f113806d136ccda24d44d728089de1ab8c5a3aa42431ba8a161c88baa295900d018c062639421b2ad83ae2c7408b1549f81018c08a5d5806266381330e48d3d018c06261b81323ae998904cc08a5d580822ea99863959665022d98a022986e0868131022c08a65f821a66386ee1bfa6e238d966666182861ac998a8ef8a0e652a65234f421b662821a660808a65f8242658986d090c08a65f821a66086de0cc849229a85a61359665086c08a65f821a37e9985086c21a59993ba4f091a1086c08a65f8a168cba27643ca712662408b022998208699863cfa3ba34f421b0229982086998e0908f3a2c1986d022c08a1369985135e42e5fe408b135998e0228d3d136c3f234f44d7018986e1bb9c3603840630189989022ca3a022424334f85060fc997d086e8aa599956a34f413366380631b8821a04c966634f97564e3824265f905655a97fa66185a60189981090caa604ca69e5d541331c086e2086966604c8d3d086cd3e4ef93b6090997e3b08b9a66193165d5938e90995360cc859619f90520ca86ce5fe8cf6140821a10a858666081d63409979090ceba2e68aa6285834a9c4a3be43c90f638b8e328ac9c7e3bd89162e38c8209044d38a884b719aa48d12ae33a189449b3408eba2aa8cbe207901a428919ea58448f1be84f5015ca1e03680550edca3e0ed82c60c644772da8b4e3e843070c1a116136851a81f445f0638126291a4fe26b8791108c74610840cb12a8bf2032445311a8581113c45e11d9a6a114a14e113a0cd114c452126445f820a072123845e70f9a6a80d44a711da08281c848e70f44771299c8611d9c79129c4829a3448707b921911bc7421d188be01044231d08422010446b34e8042348442324b88c10b6e6320b6441b1068421118c46211b9efa1499d1d118dede4659d050f4c7d20f4445b1f787d9109c42681c43d30f4844b112853253c444b74c851e75e4423108a05d111cec20cc86fa9cfa5cd109e10a1469dbd108e156147a0f1107c3328dfa5f9106c41a822850e847441b145a7410ffc596829852a1499e010fdcab62c741b70ea833a07081b690683750f7cb162c78a3a3d043db4389bad0f5c33a93143d31f4a06a840851a76c435f1c9905e41a834f8aca33a129431316694d90c3c6de1b6970d0c2c66e90e8e6d0a7c29e0c2a0461489d3d0c2c5321479d850a7ddde822851a84741af06b95e20a74307136852214ca0410bfc36287b429f19f866658842670cc86de904425f2908e3a3cca4d5092c2de1c0a63508be4420bf41af06b95e657895fd06bc1ae5ef867a5fa41af19a95e25f341ab8b28a4217d8e9d05fcf2e3648f21054c00a7479f4e1469ef902ac0aa2a087b20148785053ce128d3414b3b18eca8c6a765045c3e60fa8581039d11a4cb40df0cc915102dd11a4d040b30b183b60e540af0ff8ce9028c2de07383a1026ccbe3c99ca9024cec21b8872288e835e41a40671de834e1dd404f40da265012c9cea33400336b8d9a3618db209780920009db285ea16e798814e229804a859804e019a06a12181722b08899019da6e32b9c7211284aa02983da82f404f0539d7e71c80a606a8fb23da804e81a8cae317a2ad013c486157a0be115a7f5012cdb23618d9a36b825e0248002798a16e85e88a676c814e1d280662158ada0129a6e81a84862e8855e82f80b206a8fb241f8755012ddb285b8856798a17a229822e71c954e1ea9b4a54b40030248db23618d9a36b825e000a1727979dae148853283ea062157817269b85fe221a0b6231804a08b9ebe01380aa2b6a162217954e026844a134a7f6108a13d026c5ee531846a84f40030248db23618d9a36b825e0009cc214885327939e32157817269b9e4208b9bde0129e5a2b6815211a85ee795404b2ec8099000c09236c8d863668dae353800276d852214ca10681b81722ec9a6e71d804a85a809b32b809a31786161e0404b053885a2e487aa8a040030288002757855e75e851e74c8bb269b84aa32b840e6f19daa01283dd000c8a63208c061b5852214c885a05380023ec8fae3ee80de443882a433905a47091c624088fe0528d0e135a4862b18b262cc8b362f78bda3358aa63ae80b642790d602b824a3d9806601387bd02ddb1a1579b2d000c14e21688a606a81ae00080a6))) (q (q (ReplayFast.packedGroup 6 0x2983ae54f85b28898482165853700194b256b86ee25c8726417a27655b94822298689120c0a60eb953e16c85961a0872e41790668aca3821a083b211ce3fe52e43b30ec948a0ab87c90ece40ea639485029cab654f8d4e97080a62c589de806848211c80067079c1a6f68c8200283b214d9bf5120c0067079c1a6f688a6672977a00286ee14e9c0911cc0067079c166f688a63079956594a40e5ce40a702988c90fecdba3cf8f3a16c952211583ae0fe44573258d3d0fed53e0c7d52654a949645c946506cc0f2307973d029c8c62758a722c5408736e8db2021860216c8cae20285fe54fa82e0fe40870218dba36c8da636485963ce8f3e06c85b20c785460d980a624da091029c5460eb953e1658d4e2b984562b4848211c80a608780da1d1c98e51644838898481151cab654fa5c22c589d6232874611cc45627088a642ca1e282785362b141b30218dba1658f3a3cf81b216c831f11c83ae0c7448b51d91ba58044732ad8b16277a01a0c7d4de53694e251d948d06cc08636e8db23698d921658f3a3cf848a16c81b21ec831e42c8536151a0522a384725519542552836651da33252644730d9a5c106cc5b21228dba36c8f3a22f8afe151a08611c81b21229ef111ccdba369a5c20d98aed0c7c5b212284720218dba3698d921658f3a3cf8d4e2b987b21d680a678a854678d9e0e06cd53e0eb831d029c0a62299546550954a241947606c90c11d6c596889848278f9e2a14d9e2e97083661489cb5120c8a655b957255d964e51d94a1021c08618085fea0b85b234f408716c875a36e8db23698d923ce8f3e21694be12084560218747873a09222f851e14da125115de3a79c84561479e4614d9e51021c8a61d1808e021898a34f485b3cf8f3a3648da636c8dba1d6848252f848a2168366783485b1228ada0d99ef1120cafa21689362c194be12088b92c1dcca14c9e7124de1ce14c9ded22ec8a6548952654a95120879c8a5438d3e54288ba2aa8a1a0a58935216de3a8249d4a82688a62169512087950d2bed4be12284722be8afe2b69e2e14d9e292bfe04a14d88bd2becaee2b69cb61489e3d2bbdd46148a0952b6c8a61ec951272295091d6c5b21d64ad3878a09e14c9df92a3ca8e147851a77f475b1d6860217f8acba0b8d3d1d6cf3e3648da636c8dba52f952254990b214d875a878a09e2b1c51e84b475b1228c1e828950a34f8cd2202875a5434a8f82885227544a8758e867a6144027009a6c91d1d2025448746989a91929bca768b14a6329da5b5293c076a24459307a87121644a439d2895d28de5428064a2f46f865527ee2a622747df1f789d66ea49f70f1a71d27bc9d62768c029a949cb28e9139270d4ca51c80da54c443b10e82d601143bb0ee81ce1c3a57526dc6e21b698a926bc66a909428b0ab817a1a1935e0a249a716694d1266c6668f4445f253845e94644330cc8431264d62e05e9641263e75e520498772aa6ce8cb46ff3b186fd255caaa24548bb24c94650c7c31e22e86e252e48bb24c95bd0c7c6de24c86fa59242c30b086fa1b799390b0d72a1b897ad05bc95667f8cc6666416b28f8ad6a00a64a0c5831e22e82c22b583d205c89f205a816e08c8afe2a78caa003488f180958900ac172223889a02387822d0802921dc8766c1497b262887721d8c9525bcb468aa496b32a8ecd259d93e03c9731225ccae27b8895256cca646749573308cd2664489322588922a588050bec2fa201494b2528cc233198f5252d93633498ed24dcebaa0b9086379a5ea46a448f89ba3c2123493352f80da542449b237849924bc52e776439f0b7870a394839d248e8625d0491338a866e39b480316897ad075c19e07588025dc433f2aea3cd053ceca29d833e28c8296053490b16f8cb1240c5a256948ff90b9501236db16894a449235c8e6303483719ba262a57465f20d9b990e7c65e0e7485f38a866e90e8e691f3c7228949865124c6de12444c702384c5082caaa082474711b9b85061c186217444b112852e1f3456b15985691d0c7421d143d70ea83d5028c70202848cf0ef8c451aac7061aa42830ef8281230db369e148bf0358e4d22dc6fa54d48b30e9908922bc12251644af8f385f612b48ab19b868656e43b322983b1190c686305961619048871c38149220c5de178a82d21fce128dd487306e8589119c5f221c42a70a9846521cc5f6a0b479f166879d21accb260d414f0538b75217c9428a348032078801215c6668fe415317f81511d1cb4a2db8745214d6be19a98b9052c14a8f744331b78ff50b8c2e210c8655200c8d695b41270498c569838801096c6b2383825915cc0c211a85729a445eb1c18e1e3c28775096e436383829617a86b2096832275f8ea1211c6e220ae77213d481719f9375204ce421a68ea9203c66a19f97c9201cc923394803049894e20447573f787551d1c46a1d1a6c601041cb3168d8607247ff3908ee11fdc6a211047eb413a395172c702194865a172843a46041b33ea81b1) (ReplayFast.packedGroup 6 0x2b68aef3308d3e0a8897a2b44adb33a8cc234f8ad30a8a2f617da8dd2b1c06627890b651f80662788f422b5922a489959ea4a94ae0eb833a34f8a260a88d423c1a761229cab60a89b62a498c9520bc6e21ae47932b5882e1e480ae32388a63244a8f168938d278c99634f49bf1d290a671f9ba522bc8ae52049bb57481225ac46eb66a975e3cd812266844b76eb86ea12d495732f8955264c3c2884487b53b820a53a44570f883d10b8db8e5c340e303883c2019a5ee42d40e30b8887a11589920388f36153c39256a40e32ad833a2b592ae01983ae0f789ba6dc81d243f80e251499760848a1e0dd825618f89e1038c9be038a2b215349e38e998c1270c6ae16e49bf3b08baa8e9988526ed5b20c6cec22ea8319264c2e221e84560199a123cd9a1a3b0884b2eaa3a63c442e321e84560b8884a3cd898f25c97b1229c9e2949484b115887a0b8884a25c97b9212c0663d08a3a115887a0b88ab622983de2129b721eb892a20ac6e225c974e5d9882a5df49730ab895b1688431229c45621e82e20f1884b16883b252d42e301997aa6848f36686943650ca86e909938e9478b3a386866219f85963c485be60c82d60b895a221283c693085fe100a54d21ec45601996be3cd848f5b18a3a5ad848e0eb887a59d88a647290ba5219b72074965e89b9689229e46e96f962521eca3a1eb9485123d5da5219b721eb8f7a597967624a848e5a244571158e5a0198f42229895a6dc83f221e85a22068a221a183921edd7665d38cc630488f235ea45245789be42587b61d29b625e3481b2b98392206487b6dc8ae621e833a20299e5256c06611588a63968f422b5846e0ce8d3e1e98a260a88d4254589373c19b769d848a70f183ae11b487b5ea817a669481b59d817a57646771b88e79128c6e261e44571158a260a89b621eb846e0eb833a325887a5454457115806612883ae91383923c3948656885c71a19546540a8621b68e71128c4a211b80f25e344a30f1846f20694b5115c0663968f410ecc2ae10c408724e85c6360846d019c0660218f3e11580860198f3e0ec972e0eb8c96645445725495210eccf3e0198f3a021994264f83b263c83b7256a8a50ecc93a6458a263de9521021c066021953e0f0893a25483b22b9815908dc6765cc408701980860ed89520f1823632581ce1d643b70ed84560ce964e0eb8971115c3ae24e84550edc3b6019cf3a3cf806612888a656b895232599f1229cf3a3cf83c656b44a324d80663cf84a254f893a254892654f868b2348eba55b955e2078aaa35d8cd246c90ae218874a69d8d3d128c98e02184a222984a20198f3e52089363ae80663cf8baa8e994fd128c98e970893601980863cf868a325893a36884a22ad888e118468b34f89523de823a08d89ce064819e5a5978a9bd8ad61bb868a3fa9c7e2459c4a002498f24d80660218f3e0d883ae0f183c2262a82e3ae94b25208baa53f86024e3884a0c4498b0f18d3d24dc0663cf898a24d953d262c0663cf8f3a120897e24d822e07395a925fc86a24dc95256a486b5af97b26878ab62c589da277938e9098446166866221485be21a44830f195a9019c0660ce8482970893624e895225ccd3e202cab620249372ad8c962c589de241d21e34f44a30db84a1232c952231cf7a277921d229c95291d480b0a884a20dd431b8e99501019c48297080863ce880a54f8a3e0a1a39e6b7893a2498da20c683168488712838a73201082ca17b841a2b59c4a019809ea0d480b12080863ce880a04888a6254823a32581925e488bf3ae9b8e4708f7601848a71208f3a04894ba12088a522eceba1b88b9a57248a738888ae6e38d3e4718a2632890ee3799865202c80a216895203c8c965e3485b206897e576481ba4a9485202d7ba03c95b1122caaa01844832c3953e0eb83c62c280863ce848225f8489120d4861209489122e92a52e44833ae80825169462029859a5178d3e2128602328438b1a194b656c82ae4d740873cf838a02185b254842032ad81b62778f79021c08636e848236e838a021848a0808c961d6c0f25c845475cd817a63e453726495bd122cdba54f838a0edcf3a0c743b328f83b617ca5fd0e2c08636e8f3a3cf83b20e2848315483f90e2d53e067859616b85b20e2983a5b084fa5ed438b56a8eba0e2848219fa83e5ba44830e2872e417a2761b8868a52c438b57586ee1c9905e89da2b226e83890eccf3a1658dba02185ae15483fa16c83b10fecab60eb95ee2778b150ecd53e0ec83fa522881a52e43fb1b889190ecd5b252d94de9039485021c5ae021422f2ad83ae94c8b15087ca221a182ae08b40a746e86ee2469485021cdba36c8da636485963ce8f3e02183fa54f80a60eb821e0ec983a4e396e90ecc3b25bc94fa56d43b3122a92a581421f16c953e02983ae16584820ec8536087948256a95ae52c955e19f82ae1bb8ded0ecc0a60eb85b216586821cb90668e090ee54f83b2526a45651643b31a0872e419a382417a2b20ec4483)) (q (ReplayFast.packedGroup 6 0x2528cea0f190b63d081e22b48215079c3f264541e36dc83c62b985360ce880a58d40070f18ab624f87ae9f291620f78a3a0e481e2079800502cc0b2038806654740b302c83ae03885aa3cd82ba2b989350aec0b22c28b0e00680e201983620d483660f08ab62b5879251995265448cc234fa5aa0be950a2399c9a0bb9ecd02cc01a03887a602c8f3619882ba3c394669b9952102cc7a602c80e2019952a547950e5498956467a2b291ba3a653947a702c80e22b985aa3cd893516ac066157c9e23d041f334081f225540b31578f3601980b115bc00a24540b32658ab602c83dd157c01a19880663d0855e34f887e229a2f62a68e0617a455f01980e2157801a42d856d14ec53a58f456f9b99465157c0e2548453b19e8f1113ce886192447b56f80f2590435791b96090d1c2cea5342bb28fa5fd015e51e5ea401b03880660068f3601583c66dc82ba64c83f25ca833a644916220242bb015801a3cd80e201982ba0e483c6458803625981e22648cbe21d8ad10aec0560068f3603882170e481e664540076dc83c624f8192a3c800608e41e70fc9721001d8d664188e616a800603697e9078d6420fc95bd015c056006819734f80cf0ce83ae22987a5015c0e2019951e00680363cd80e2015836603340570068f3603880660658b0e2c283620d480362ad8ae65499496548946624d8cc20ab879254481e25428056239859623582ba34f41e32228d3d015d522288950a239805652f8d3e23ca2f5065c01a3cd80e200d80cf2b995265198aee24d401b03880660068f42023c996644401b2ad80e2019801a0d583ae13a8e920f7808e1a3855e08582120f983e213c8539023c0660d584ea0068e92038855e27083ae2ad83de464836e0ce8ad61ab85d617b92ae0d1808e110a01a27a9c4a033408f0eb8ab60f7808e15b847a52f408f07981e205595ee8b38046065808e290455f0d583ae2ad801a0ce85f20dd454715785620e6453b11e92f113ac0663d044cf15199410d5c01a0198f423a283560f183622b2435700680663d0869a01980e22ad83de0d5801a3d084ea46484ce1ba9fc513ac0660068f420388ab60f784ce1a686ae17b85f20d586ea0dd9fc633a911e24f85ba0b944cf1a687110d5c94a3308989006c35600680e20198f420eb8a3a97f8ab60f792ba0ce84ea133836e14e805e084894aa37925114ed5265198cc2a3744eb28e8ad633a82fa0178d3d133c3ae0ce8ab60dd8a3a2b58b2617f860605c856680689ea2808a9e3aa84fe25a84ce157853a2d5894a13aa44e31b499363c83f25c7493705695210d5c0663d083560f189e10d5c01a1c480663d08ab603883de0d589922ad8936591898a33a894a133836ea37493726589922ad8cc202c8cea133836ea379635133c3762c9893614ea1450d5c0662ad83de00687123d080e20d5899226584ce591898a33a894aa37498b24f9525133ccc2a3b8cea02cc93e34f401b26295ee28089ea0fe8b020ce80b20eb8ab603880662b58f421339946592801a330836e464a8dd133d5ee28089ea0eb839a32283fa2ad8ad600681f67e886f6539401b0ce83760a685fe181801a0c184ce3aa4b2f1bd96092c9c37617f8305262c0663d089962628b251bac6ea6c998612cac4ce95988052c9c0663d08996038991e0198f4226580e22c99fa10bec9760be4b271be97211bac6fa1ba49370db89352c8c6fa56f497b58ba5aa58a493717fa90121dccea25e860621d48f317d860287e46eb1bd96f508ace2a932415333085a2a228ff6296936d038c0e201989360548f421ba90b60f188f2458a8f20e4822a5a583f2572422b0f1893e064822a067823a1eb8a0a4588cc21689b722c883f25db973e304908e03685aa5b74b23168a83e5e248f30e4884b33085a242d9b7221288f22c58b1f5a583f202695c12c5d6720fc95c523cd0b66dc83c66d8a2f6a5d8c961d28de62348ed646c91ae42b915635ea2560fc96725a18aaa937484b33a8cc21689b720f18ad221280622618b165cf809b30488f20264b175d288f27fa484b16888d20188986026978a304973d1bac06605490b63d089360f186ea24f8192458823a0e489ba16583b25e146eb019815242d8f4224d83c61ba839226e46eb01981523d089360e4806603889360f181523d08cea3ba86ea334a8a62b4919e89da32e5e1415324d80e20198f362128ab60f183de24a8a3a1eba5ee26581522c1c062082d69e082967d054ccc21688cea2658b060ce9f7608182160e6837614e81512c1c0622619792082976d212c3c697b89965a4899628e87ae3af8afe21299e92bfc2c25e18ac76c38fea71fa8a6018493703880662788f4242d8ac624d83ae2bf948251685a221984324d3945e0aa9fb65184aff0d883ae2bec5a23308ada1a1872e4189c7e3b58de62b24adb0ec94b124dcac6038806627890b63d08ada52088ae1688cc20ce9b92518866e1b6a86a9118d3d1e9c33a2ad8ad61e98a260a88d4224d83752b6cac60388066) (ReplayFast.packedGroup 6 0x30485a21ed872ea3c90665dfa486105413745887e5044c1126848f3668641130fc97aa02ec6860f18ab6035833a01986d61c890668e082f21f282560aa837607ba019011cab60018ae60118f3600d80ba044948222b87465168b0a0d886de0cca9425188e520318d3d044c00603580463cd80ba04481362be813f0a88d3d04dd5aa52d85a208740c7883888a0318135044c03202e804600d8f3603ad47e52ba92a56740bb0658045021c736467405711f81e9011c55e00ccf3a3cf800e00c83c2058805a67c81225e4403301189520f18c9600c8f3a3cf800e001805a5e483c62548c960fc96c2512944e90986de0ec867e19a85962b1983a62f960e04482d606e404b2ad83ae5938025011c00e3cf8f3a01694ba56b8f3a8c540333ce8f3e0039a1e5b1a92a00c97b900bd74e5df976621197a9003ceea021800e1a383c62ad80063d083de088820e24f8cea00b810e0a186b20f283e205a402f03a800e0218eea2ad83c60f7893e1b88cea00182223d0899600b8712011804a0fea51e3c4404b0fe9785011c02e021800e3ba8ab60f183de24f892a3d080ea6dc848e20a80563c4402f0038eea0018f4228e8e421a6819a00380863ba8ab60f183de24f8cea001820e055400f02185b202183c62ad884e3ba80ea003871200b8f3e02189523de89ce0f1953e21a8eba3259b722ad80062b5804607b8192712a6f601291c271f856d012c6e28e48ef5011c0421b88eba01198928a891c27289c7e19a8d7659c404708c80ba0a7807a09e85fe19789f20b9400f00b80ea3cf80862548f7a0f1953e3ba886a3259b722ad80062b5884e0b586e227789da2738eba3ba804206280760db835a0648182712804633d88428908ef60129ca213f8ece1988b72003a75a103404704fa7aa6d18045062c0420b586e208c819e02e818a0a783769bd832e0ae905e467891632d8722198a7aa06e807e118413f1a49b4604f42bb3ae8ace89da2b294e89c626c838e436977a20797610a7e4e22a588a200787b9062e7a617785f232c40eb0ce80860f18ab600182ba3ba80ea0f7820e0dd85fe0178cea055c222118413b54f81fe07a411b3b086cd02fc5a256740873ba80860bb831a0628ad60018ab628f83c23d0a45e8e787128388dfe389828609d86b233a89ea27f8a0202f81560dd8342066829e27c811a16e8139066c60210d413b04e94d601f9da68558532817415701d819a87a815688d8c9ea39800e10dda6e3aa418b0218286021953e001831a062895e1fe8106047812e0108eea3d082ee0f09c9e8388712006c3c228f8e2609d86b233a85ba280a8360068ea9062ceea0c682ee02181670f0a44e0108f4228f8ab60018ad6389a4020a1899609d86b227a8a0202f8712302816601d835a0629c4a3f99b7e2d783e68938591059cf4238980be09d828601083762a58342059889e99f896e174843616e84b21ca84761644437010a2ce162857e1ca9b790fec5a2330a1550c6c02e3cf808654f893a249868a56a42730b1898209c8a0639f9b6d0bbc0863ba82ee3ba8f3e01642ef3958f4109fc5a251f41b30d983521e440873ba8086157408f0ec8ca622d919e4148541021c0860238f3e00b948200180d600b8f3e1b88eba02c867e1988ab606c802e0018d3e52c9b62a1ba5b238680c506cceba2ea81b234f94fe2b694da2238596317a69506ce5aa34f408f3cf802e3ba848225f408702180062ad83ae009a5c2917a44e3ba8f4206c9bae26591c271f808d06ce5be21e8f11021c3ae2ad80060098eea9708f420c6848d00bceea396802e54fa96a021416354f8a3e2ad80069db9a7688387e280ca529021c02e0f08a3e3968eea3d08162907858d00bc02e0fc9b720f182ee3888e5a3ba80063d08952325827e22f80866e386e247191d243b906e4b095caa10868606c871e5b7859604488c258382fb09e81b909fc02e3ba8e5a3d089520f18c960fc82ee5e3402f00b8eea3968f420bb80e2216812222e402f3ba8ab62b583524ab83620d98b0a2c382ee001885a34fa8ae88382ee34fa2f6381860237988821199b623ae80823888e5a3ba8ab600182fa94f891a88e8b9a71191c21658aaa71f8ed632d83fa050813609fa54a00b80c6226a79e20c874d0fee5aa1fb84369f996110bec6d6838864a89c8f0a8d48439031c0be031a2210bbce5a0aeceea016403323283ae3968ab600180269708f41009c33a0098032533405b0ce83ae2ad80062b58f424aba5c2232802628f82c60a18059009c33a5338026005802e02e8a3502ce47e02c40e32898c969078aae2238a26001a20e2518dba36b80e1085d63e3cf9641038c27e05085f295240b31c8862e88e408f3ae8d7601840670e681fe0fe401b1808419001c066038801a02c80060238f3600d99320fc853a8cf9729023c0e2019800602384e9078d64a591962e58c849a58d400702c83c62ad80e201980060788f3626583de234892a64681f33af991e01881f263f41e3038806602c8006)))) (q (q (q (ReplayFast.packedGroup 6 0x806856634f83ae2c689de806821a2ada3ba08181f633a845606d40570eba7a1005c006441800627d89e2005952251980060168006015949648192022ac8d3e21f80325398a263e9405b54880560c7404700c8f11005c9e2001a21e011946a5209486016945a019948a00594720cc86de1e2a942518883ea5c855a51f8cf63048cc21ae8a523e1406700180a634f8d1e24e827d011c046019800601d406711b95a9011c0460168006019807734f8d1e9e8893a0d88afa03a40670e295a9016c006015cb1a2898d3d011c0062c683ae0ce89de91640371a989ed00cc706052402738e8a3a00184ca17d8ead005c006005401b00184662ff401735187dd003c0d218c85760e74007001800e005801a00c802654f8952088820e011810e00d8a3e0f1828638986b233a8a020668169011c01a00580060038032009953e2548325009c3c62ad802639691fe3cd82160f7892a07840276dc962a58b83c62b98536590806607486d658c878a0e481d258c964a3889ad258f86c658d401b00580320038ab60018ae60068f3600d853649483ae0ce82da01da5d1006c02654f83c228f801600380463cf801a015a39e1ba871233a894a7f1401b2b5800600380160098a3e54f83c20118f3e04b811e2ada45e1fe87d60168042041a4020a187121ba8019016c04207aa50209c857a154a6322d38b6a4df8ce206f404b94fa60a6164047005800e2b9805a24d402700c800e519401700c800e00583c69f287ae24f8a3a2318479005c032003801600d9465005c0160de804600380323d08a3a0098166519401700c800e001801600d8049005c01656f404b011800e0018f425258e560054047003803224e953e519403300380323cd804601283f200180ba645404b011800e00180ba5c880460e480330268f42265804600c8ab60f1809a0f7892a234804a00381f2644409b01280460f180320038ae63cf8952325809a26484ce0ed805d026c8ca011405f1d6972d012c0460f1800e1eb916228e81e62ad80460f1893e0f7916200388ca5c8404701280460038ae634f89963d080ce24d404b2788049009c02637f404b00380460ba8ab600180d63d08d3e28982a28bd80c63798e525489c6e539404700182ea0128f3e0038ae624d800e00182ea0128f3a2ad80d60118a260a8a2f66d880e2119888296a80c6379860296c83660508e1a54aa86e3cf82ea5cb9c6e5bd85ae89c8002042404700380323cf8f3a00182ea012952a5c891726454033003803200180ba64640330039525009c90e2ad81b1005cab60eba44e009400f01780460f180320038ab600180ba0058f3628e868e0f7a38a088892a33a8112026812a04da4021c4a0e20fe4137082967904ac3c628ea38a02e813a2c1409b5b1945202641131a396ba50e809b0a183c9005c00601180ba0179b7200c90b63d0801601e81120268b161688b1d044c03242d805e01183c602689b901ec81a5af401700c8f4242d800601180ba0179b720f18ab60358ad61eb819224f812a0558016a3c89ce27689de28289ba01e827a17c85fe17787ba197818a04481722d3a75a16881ae0658cc204d83f2596968657f8c1a423419757683f25af418b1e0889104dcc765d1a112773851a81e41139eaa7f228b40bb6dc83c62ad8135026c0323d08392011405f001804600c83c62ad81120268f360f782222348a3a8e2805e02e800e265819633a976a2008cbea15409b04480323d0805e02e80466dc8ab6001809a06281ee28982a21f941ef5e281972618061062db720f18ab603587ae064893e04a9162a3c8a0a005825601e827a197818a0ab82f63f5a2768cb418b5d292da5dea75a2398c765d19fe5026c05e02e81120119b720f1803200183f21a1818a33a8cc27ec84665cf80621688099062db720f18ab6064893e04a9162005825601e827a190865e5b792c29d64017064a4e20a78a9600587b9017c0460e4805d055c0460748042070833a6dc83c600c8006064893e938822e080a7a617c81faa47405f00180460f1833a00c800e2ad8f420f7805e08381fe55e837687f82de02e811232f803201183c62ad83de2348f42003899617c8cea626866a86b40bb04480466dc83c600c800e2ad800602e8f3628e996e0f7a38a287820e07f81562658afd055c3c62ad833a019a1fe0dd86d60b7825619140bb044804600c80063d080ba05581635e9a4263af83b28cb86de0cc866219a879e3fa8f124148706a3aa271055c00600c80463d080ba01183f26dc83c600c8ab6001978604dca260a8813502edb720f18ab60ce806607480ba8cf86d6010942a65a8f124698a1e93b863d044c0460f180320038ab600181120558f3628e83de8e282221ea99b5055c16205580060038032011898e04441630119b720f180320038ab6001833a01986d60588f360f7997608381fe287837687f82560b7863e6304163055854e0164157001800e00c8046044868628880ba01183f23969b720f1803200180d63d0974e) (ReplayFast.packedGroup 6 0xbc0064b292cea2082d61c18a762a28a9a00b81120dd402f063815e21c401703280060358122573868603f8f525e585a2330811200597061b6a4a2a1a97824198de643ba28a00b4017a208706a3480162a68cf65dca4e20419759044c2a25e04107a2988de1ce91ad035c0fe044861216c8366032800603595ce49a817a0cc86de59aa942250961aa2081063378a6d035c0fe044861216c8d360d983620d480ca0018686a4a92ca04b96e203697061b68e2a0ac92a21f3905e4189066379978240e9c7e8e08ca21388622a299bce27785be5d680d609489421db86d104be92a1a18006166872e418906671f90ee8e0a8a691597825d6a5aa5d041130d880ca0018f52001811257396a20cc86de2198152a5095fa0aa9fb658641130018686a4a92ce4b29796168872e418906671f90eea2997825d6a5aa006803200b40ff03280060f38122042a93a442906e04488aa1c886da03f411303280060f381220428aa62b7a88229d8a8a3ad8a9a017800a712813e0dd410b00194a903ac942583823a07188a20dd829a0be40cf2a987a223a9b31032c0ea033839204281923af8aa6001805e32d8cc20448d3616c894270a8a6e3728dc605ca88200083d216280ca16041134df8111042c3923af8aa6017894a334810a03e971d03ac0ea04b81363af80ce2a9805e68c8de634f813b32d8d360ce81a2010870e2b082a232884e200689da277a3263cb83960e88a920d9856a2268dba045844a160a35a10b8cad038c33a06880421c38e520b78d6e03841373af812e03a80ce0018f520ce81a20108aa60178cc24df991222182a2006412f0338006a4e90f671f90f241383ce03a8ac22a98ebe2978d260178de600283ea0448d3634f812b1408ade25d82a23289c4a9ff8376276832e3cb86d61b3411f002817232d8ac26b89c4a749889e14b85327e09f0616b8cad044cf525ca938258f991203782a2011c01a01140eb03380ea044833a0688a12543a8a646ca33aa2f9511044c0060f3810ba4e90f671f90f289d8aa62b78ebea298d26017962e5c78de632d800a0189b0e25d8abe0a88ca222386d6712a7fe276817e11840eb2528aa63af805d033c0d20018ebe58e937a4dc83925c983320ab817a03c98ea0d483620d9836a03a8d3616c8942643801a04198522a18e2a1bca4e60338fa640f8de63f589de16f84e26f382521db88f9041cd36a2087063b18eca8d6843e657845103ac00603483925c980f20d8817a63a963a3d4992203a9852939a5fa3798fee643a28a43ba86263340eb001937a4dc8032006990d038c33a001a8820b58f0e0e7824a3b1836610f84da8d6877229840db1c1a2b9034c00654640cf1bc833289d903a4139a7a2098229031cde69db990d02ecde60cf972102cc29600640a7a6187a1026c7a22a9807b68ba75501dccc2017db0aa4e403b173877500bc9225c1402701b9301006caba9cb4017351a971001c076006802600180160f1a3ba33a89ca697a77e67b4027001802e0ee9a5e2b9809a001801600b83ba0f183f68ee8cea44e8a0a9c889ca69791060098cd200e884a1688222860403b0489785009c07a1a199e60fc85a21ed401b00e80760018026017801600b8ae60eb815a548801a34f409b05e9721009c006017802600191060eb809a27880ea52c8986520409b0d883ae00191060058ae639680ea2be8745009d5262ad802e009914a001873e4418ae656a95a2521817a52d861a171402754983ae001910600b809a52d923648e95aa56894860098b1233185a21b7a32e30188d23fca276455905e35c871a33d867e98486fe537409b0eb8ae605e94b500ec076001803a017e7a234f403b00b826e01080060eb805e28e80262c4803a026405f02c80a600b826e0018cd234f8d1e8bd9b622348de61d28b8a55b8ebe207805d02cc0a60eb800600b826e34f8d1e8bd9b622348de61d28cd202c90aa46b8ed502cccd22aa886220794a1029c3620eb802e09b80420018ab68f191060058d3e3478a262238466a2b9b621f9a8fa234874a0078e461b594b60299572549878a5219b0e3fba48656a8a1a3c7a66a53740a72e2997101dc076001a7a2005806101dc3c600b801600180760298a3a009801a543921248395621b7809a12286ba55640a7441950e557a92a51b409b440914e17d85d68b4407700583ae527405b5fb8672617402f00b8a3a001913a016406703680b100ecdb63628039017caaa3708861016c9e200b40571689f8100bc02e00580064418056016805e8ee83c66978cea5a5a00a3308afd017c0060058056016955e54894b256b8d3e3479b6233488b623489bd016c00644195aa5ec96be64fa3ba25c9a11015cab62b58b1a0eb833a2778a26019402f01580160018ae600b91060179a5e01687461a1828a11c405f0058d3e0f180f25e488be017402f0158016001910600b846e016402f8ee9a226dc8ae60fc823600b97b9015c00601580160018ad62ad8b1a0eb833a27780674aba1ee)) (q (ReplayFast.packedGroup 6 0x8a289126f398ca1ec9545014c686284872e41aa33a2bc8a5a2958aa255880e254086861cb90668e0905e4138e2a1b687860c2885e6f386ca0148b822d4414b0038006565413f006800e11b412f5e3976696a974d00bc0065aaa92a5e7401b00b8392006402f003800664a973203e8966006d526003c02e3a6802e0e4802e006800e3af80061c3a1ee0e68a0215a95922a9800a3b791b28cea7122859481044c2864b792da8e7869629183165d280f604388ee8fb976100bc13e04b916a00b8112006800e001814a5ba859a05781060c3415f2a9816aa19414b04f812e45a811200b8aa6006800e0018492055859a04197cd04bc13e044802e003812d04fc14a044802e006800e00180ca04f414b044802e00394b21b78492058814900bc00e5cb81122a9801a00181566169522041802d055cebe97e86f21078fea1408525044c006003979a649801a0448286057a6ae041982226698a1006c00e05583a60d983aa059816e2a994822859a963af8af253f90f671f801a3b7416f05583aa05740e31c282de835839e00180e215d8635059c1560ea800e548415700381560ef8c4a057800e059813f0c3813e52c416b379a76e5e2413f3af8aa6124813e53f4167057800e058849252c416316580be0408311057c00e056c006564415700380060f3802e044812f04b830e052caa63af813a124833229a962204fe3461078fea71fa54504ed5d66a5970d04bc00e00b81122a9800604ba71228289aa28587f232887be575412f43d9c7e43ca276003802e0448aa60018ebe297a8a63b78cb604a876205896b104ad7628cb9671044c0065a9979a90983b219f866a16585a260898a267e810339486a900bc006649972e5908aa69d58ebe03790f66169c7ea208a5ea298ede2a4993263c8cb670a400f0038e9a04b802e2848aa6003828604a812204081123af813a35d8ede3b68a5e32d8de69db80625e18ac2991413b45a87c20a191aa46d90ee41b81369db8de617da95e399a6525b28c1e5be41375c096de1b691d9044c00e040812e00181070a186960c5a39e27582ce394a7aaa2081069ff8042083a2fd040c12e04a812200b800e0408aa6044a93904ac12e00b8a122a9800e04a916a03c96ce02e91aa43b81365bda4aa379a76e5c84137902972104ac102003802e2a9a93a43c90f689d9c7e02ea5fa04a984d04bc00e0e9802ea4e90f671f8aa600383be03e80ba0408113442906e43d9c7e044812ba62a76d044d3125c0410300386961c18dda17884b902ee8a634980ba5c7402f0038e9a00b40472af84ad00bc00600b800e01181224b392ca040916a5b8868216681065c186da1c790625e09c7e653a8a65d641070a1a8820b586969ffa9120c54103001802e01180ff04894a9032c286a20a39e39482ce1a5870690ba7fe29183162938659011c0065c9800603c951900bc00e0e9800e0d983be00380d200b80063af80ca011905e418906689d904e71f90ee035a76e37985f61808d263b5a5a62968cb671a83061279705035c61662240cb001866e53d402f0038006a20870690ba42a3ad85be178a76e00194d21a0859a1cb905e41397821b783321b240171cb85961f485ee116400f0038016001870e00ba1ee0e68a0215a99023ad8aa6002805d00bc00ea4e910a41b90f671f836600583922a980ca3af87a2a298d264c4805e379801a3c48d3e04e94e9006c33a06880421c38006a208e520b582de0e78d6e0e8856210f854a98ca35a1028449003c0161c3800e87b8a020e6856a27780ca0018f0e9ce83920068d363cb8ec617480065f19a7e17d8ca234f401b1c3a1ee2808f0e0e48f521df810256394f616886da857400f0058392001947a005839203280061a1800e006a8a646d906e1cb80461668a7a534400f0328686288800e005839200180e2011905e419903a43ba38253d86da38a82b218f89126f3862208a80521708a828f28269006c3920019555003c01603280063d480060e4833a068800e0da83660d880421c380464189c7ea29802e0358cc23b58de634f8ade25d801a2588ca22018a6e9c940d750299d20068885011d31253d402f61c8cea05b86da86e401700580ca03f804600b8dfa34d85b204180d503ac5b22b0819203a40d73af8d362a9a93a0179a3203590f2334800a37981920dc904e04a806100bc01603280063d48dfa155802e0a89785011c0160328dfa03f83660118d3616c8106035e93a442906e43d9c7e2a98dfa3afa8a64c4805e32d80d5041c6861a088aa03695b5035c61216c8d361cb872216686d604580d62509c2a1d98a6e37188323cb8bae8f540d75bf80da5b5404700583620328dfa0018f5200be93a442906e43d9c7e1e8a8a64c4975e4b492d60119785005c0fe032800603581224b392ca57386860058d3616c802e5c186da5e082a2041975a064a4e2250960e08e81c622841070a88abe38a8a220018ebe334a8a62aa8ee64678de640e904e0c0a28a04a822a5d084120758585) (ReplayFast.packedGroup 6 0x2bc00662280061b68726417a276035408700e800e00d801a001899602b80865e584fa60740af00180865039796502807a26b8f11021c5a200183b25e0403b0038036001803a2658e565a3403b003899600d8006674803a006800e26580360e4870e16e80ae1688ebe02186da19aa88a1ae9f6684e905e296836617b904e5a082e5021c006622403b29e800e2658036006800600e988a003899600d8006674801a19a8722417904e00386ae0ce8ebe2b7870e7e89b6a0d8836a16886ba3308a5aa1aa1961b28de620185be101860900ec6da0e494f500dc01a003813200e808626580ca03680361ad9402468930e26680b500dd2824a28036580899a08f962504fc7568d140db006800e04c803a02180ca265a32e89d905e03641033cc8e3a1ab8c5a00da2ca16d40db20593fe500803660540cb006800e04c803a021815d00dcf3238e86ae00b8c5a00d40872a98f322658e3a036813e0998662040983e3798d2602180c9040caa60998662040849216695f5040c02e3168de6040a62104fc0da04f81621668aa63cc899638e814e1ac983e3798146a19414f3cc8e3a051814d058d5b64a5929a468413f3cc8e3a1ab86b600b8c5a491924200de312382a6223918f1a00d40db2a98a166a58af203290f24428de689d906e00ba32e205823e5b240a729282860b380a68e7403b036803a0038996006813e05886de0cc87261b9905e461904e29586ca5a6a31e625416300e8132003815f265978d029c0a6268413f04c800e265801a0ec978d036c03a003899600685a267940a719683be0d984de029403b006813200380da00e40ab523a6525b4403b124803a2658e3a2b795ca29286b20a1813e1b586da5c082ce1ff9a4219685e28e789a23aa83be0d984be02a413f1248aa61ae9785036c03a26585a2166980e265969245a8d3d00ecaa62859a962bc90f243d910a89d9c7e41ba32e00e872e19f8a5e4b592d23c496e601ec13e3108c528d6807900ecaa62858af243ca2768cb90f671f9a961658a5e16692d23c487065b9869a04fa2720368c5200e414f2a98796a198a0e379825e5954133003899604c40332a9826612483321b78ebe35a85a689d904e71aa3461b289aa0ad9046032401b00680320038e3a3cca31226581064da9202468410734d828618483be16c91a297b84869ff401f0078022468410328280c9006c03200682ce1a58ade0a1800e2929a4238983220ef8366033c34602ac5ba029ce520668706040865a3aa843e02a8c6e8d78b422e9850a0f4401b0068006041800e265991a0038996033972264480a6613414b29285fe0668315033ce9a00cc00600c801a041403300c800e08f80cd04bcaa61de40cb2a980c9033c00e265963600389960339919040c69a1c18f0a38285e213c807902ac69a1c18f0a02a40cf00389962a98a169c490f671f8a5e64440af003869a3948ade001870a0b7839e8cf8f0e963833a83585ba0da8366176856215d83d296b8a8a2a48eca2ca80ae069875102acc4e30f807b1a6812d00cc00e00c805b001810100cc00e265963600c800e38e899602a807a3cc814a28580ce01697ee617973263682b205340cf0038996613800e38e803226580aa01e8f328c48ec605280ce00189320f39c25033cd3616c86123cc80de4a9971a45388ee37389425c7407b6468aa6033807a3c4414f886a5f9033c0de026972902ac00e0338a1602a414b31581a9014c3ee0f8860900cc05200c800e04fc6923949fb61c1a27227785e23aa40330148692006800600c99264dc937a3108c528d6812f17a8e02966403301486920038c52316814a04f812e00c414b1c18f0904fc00e3a18c5a3148c42014869204ba35a96685e904bd2564e4809a4e04053014801a00181076498103265990d014c05200380e32659919033c3925494053014800d01ec07a1e8405326596362a98a160148de6032cde234940ab38e839218e81a654780ce544405300b8a169c490f671f87a23c480de5ca8392547402f3cc828d006ce5a006400f00b8392006800e5ec801a0038332001993e00b80520ef916a041983662e859a21540535af83b29098972165859a2149a12040983500bc01a00395a9006c02e014801a003800609880aa28494a60ef916a4b892e6041986a5bb971216686da1c788da41997aa43b85b203a8cf2117974d02ac26200194a65e7402f014801a003802e0e4922e576868628480ca16585a216697aa5bb81025c486da18f8722417906641a903a43ba3828ce822a2449bce02a98c9032ca1257686861cb906a8ce8af26328aa25d9812e1da88e25df402f014801a003839200b40530148e9a003801a014814a032859a52d94de14188fd032ca1203280e2141885e379a76e5e340e35c480fa10c82aa0119895032c00639480ca0b38696a20870619680fa35b8ec610f814e5e3405300394860528a12003801a04f8686014859a5378a7a5408e2a1b6863e1f387220958de6419906a34f90ee8e0a33a))) (q (q (ReplayFast.packedGroup 6 0xa4d8eba3bc89c6054990d01dc006265978100dc02e3ae801a00380063d2807664896a21b880362e699f900dc006648833a3ae8baa00d8f1101dc00600680760218006168808a03b84a22fa99bd022c006168808a5a984b6628408b5f18675021c33a64980860289519021d63a2888eba64398522a182a21bda3da1258de68a298cd01ec68619d4077001800e3d2801a265805a0178006168931e622405f0ce8035012c00664340371c080a2012401b003801a00d805e5149a1a51597ba65185a20ec84325b182aa56c829267d405f00d80060038f4a006805e01d807a5ea938e9fe916a568407b168938e31c97b2096978d01dd5260ef89660969919017c036006805e5ea96b61be85e66848996679405f00d801a01585a2128938e05797b1015d6465cca8aa038993d00dc0060038f4a0068036686994616880565b183a607a808a9404057006800e00d994668685a25148a160159a1e1a1872e41aa33a9e284e656c99b667d81de65d4057006800e00d803f26599f500dc01a00d993600f96b60b183a601199e500fc33a0908f1202895a100dc0060038f4a00680360b183a607aa5020118552015991900dc01a0038ec200d803e017952631c85a21b896be13498b9017c00e006803600f8bea5498c7216880ee671403f0ce8ae20ea81c200f80a2073a01a0a88abe27782d254592ae8a1a4c237994424a0a3da4d0403700680060038f4a265803e00d98961c0804900dc6f600d404b0ce82de390869a96f86a20e8865a194836611085ba15885da109403f0eaa5be6d086d6625803791b91d241ba88a6464033234a6d5006c00e0018aa6006803200d82d63d2803e012807a0b3805d00fc0060038f4a00682d600d80322a9803e01d807b0b088229a797a501dc2de017c05e2a98c9a1b8835e8ca80bd017ceba001937e4e099326b1882268c98ee1b58de62b082fe8359912267876e98c403f2a98e421a6803e0b0805e0d7834a3798ea690d8a0a9c490f243d910a4139c7e41b89161c8805e0b0a69e574867e14596e624286c1017e69e5ca403f00f86e20d7a5be0ea87f500fe89a96f403700c801a00f8035012c69614a8de6178834a1b587fd00fcaa69a7882e0a186961e891b28cea712282a39e6db83be52540372a9882e2a987a246ca33a2baa7122bd8a1623d897a58d4033003803200f800e00c993a0069a1637e97ae00d801e75096b900de32a240403300380360128996396805e0ba8e5600c9791017c7a246c84aa5a7404b3af8aa60128cc216886ba01784921b5a5025ed404b3af8aa61e88cc246c805e8ce86265b040371559942265991d007ca121a1a43e9c4401b003801a2a9801e9a780363c49a9601289965e189963959691012cf1291b91d241b8aa67238de66a5a69e01297a657494ae19ba76e45a8135012cf122a99c8e3799a9601282c69db8905012caa632696b100dc01a003801e1b88aa61ae401f007803600fc99667a40372a9803683886b900dc996395989a6a5969d007cebe0078f1268598b66a5866e5ae919aa1e99e9007c01e83887a216891b6124906e5ed871e19b9715007cebe2a9801e01d98bd007c01e00bc2c60e980230118905007da961b696c219b8e2a168860d006c01a00380063d2801e1c486ea00b89966448aa600887a233086b246791b286ea2b28ce8cea17e8ce691b84f62ba8c8e612a2ea610402f6189736037964a096991d007c00e0068996395801e64480231e8919e8ac809a0d5401f64e809a592401b006800e1ba801e01291c271f87a22089931007d9425cd922e54a401b003801e0068f1258298621e8a50246786d68ac8049006c01a008963e0e982c60119911008c7a246791aa8ac90ee91b994200897f1006c01a3af8aa600b993a58f99321bd8e360e9916a9648a121e3a6d500bcaa61e88aea467a2b291b964a63783a696440232849b15007c01e0268f11007ca16003a712006d0f243da2b271fa46e1e89939003c1320018036007800e506941e00b91a25aa801a008803b5e784fa609402f00d801e001941e003803a5aa8a4a0a1802e00d801e001800e00e96aa395979e62982be007800600d800e006803a5aa8e565e7895a67f403b007800600d801a67f85a204c83b25e7402f6c789a20ef83660b386b229280cd007c00e00d801a00e807a001802e0088f3238e8a6608fa6b63b186d602180a629286b20a1801e60f9b528b2a016180836602b803e46880e604f92c900fc03e4cc862a642866636d84c102bd3024c1914d029c00657395fa04f9619021ca66001802e26581065a3402f0088996001823e203802e13e978100be4265b840233cc8e3a1ab86b600b8c5a040a2ca180802218485ae952407b003863a00ec00e00d801a00e8086001807a5e580ae2ed83323af86e60298f1102bc0065a8916a563407b2658ebe01e85a202b80a71a68e3a1c180a61b7833210c87260aa87ea41740a71c1869a38e80064b380a6573407b26585a202b800690b926e49a8079) (ReplayFast.packedGroup 6 0x233849201498dd005c00e000828600286b20068a4a992899645a814a8e7805e0258016606405f0038002002916a265981a00380020a18e5636782ca1ac8316043801a992814a292a39e1c4827600d804201397d5014c8ee63e40334ba92ee5d4a3ee23b9769002c0021ac8286992814a0038e56292a39e1c48aa6006800a00ca69e52440330a186b29928a4a2a986f691b91c24149c7e1d789163798cb61cc8eaa18285be1b08db21408419002caa69a78002006800e3958a4a8e7871216c828639586b236782ca45a801e992814a292a39e00c844e002403339589960a186b2049805236782ca45a801e0c5810e992814a09d8a4a8e78036010804e00c806d014ca0e5cf404f36181ca04581b900cc10e2928aa60f99a6a0a081ba3aa823237988d26cc875d007c31604380aa4a5929a23ba3ee5b54017143a82a129400b6d4a46a181a649000c00e000800a005801e00c8a169c490f289da32e037986100cd7366a59715007c00e000800a0058a163af8aa6006a71204b90f243d8de689d9c7ea298ede32d801e0cc82ae8cb8a6a0df98fa1b5819e54a9c2a16c819205c87660f4a94632b401f0038a169c4910a41b801a00197365da88165bc869200a8f465ed809e1a1801e0d9892d00ac01a16b86923908089005c00a000800e59295de37e96c2265969d002c00e00680020028a169c490f671fa8a600a8aa63af8ede32d910a41b833a2b8952a48f95662059a962b094e254186920b7a5be1c0807a835836656b81da0238686005402b0ce83aa02881ce16c960e55f98f9002c00e006800252292924a383aa07385b203a859e59e894e23b9661000cebe2a9801a000800a9a7802a285a71243c90f68ac9c7e91b8916a2996f65bf86e20b8835e2b08ef6524859633d8942064803100acaa69a7807e56f882204e8996572400b0008ebe2a9801a0028a169c4812e43c90f64428de6413a2b271f906e91b8916a298b8e32e802a01486e20d7a3be47d91f201340530068aa63af80020028a1604b8de69c4910a41b90f28aca46e43d9c7ea29802a539403332d889a37181723168896112402b28583aa48781ce6d085b200a960e1b588162e6987613597c100ac1ce6d085b2108960e1b598464d58e3600c859d002c0022a9801a014800a1d7a8a6379802a278805d00ac3aa00a40531b88b2d00ad21e07385b2277960e3288061002d19e0d391b1000cebe2a9801a00182d6014809a285a69e9c4812e43c90f64428de689d904e8ac9c7e41b8916a298cb6002836a0d983ce16c802a1b8835e3bd852e1458cf60249c2a25081723728dc60009d8500ac5b232d92a64aa971e70a89421d9818605c844a32b84029d686d1002caa60268a16001801a014a71243d9c7e2458cb6a29910a41b90f2413a2763af812e379800e002850205c80922b0809e3d18996390869a1f1802a36e8dae20489ce2749c4a27e8461027dae604740939a7971e1b888162e6809204a86c25b5866239085be1358cb1026c0522a9801a01f88229a795be575835e0d28e421a685961668de656d808b10a8c5a9a584d6176865501fc6e22c840530b58ebe2a9801a00380060ce82de0228a1696f87022fa83620da836683580429c4812e01e90f63798f4671f891601485220269de1014ccb60768ae201485ee0ff807e05c853e6429b5e2a7407f7668532815405307687020b78ae2014808e01fa631026c6be147852277185da755408f05c856264289e6196407f766879a14c807e815404f1458e2e38c811a1b0a2920cd804d022c33a2b88aa6006800e96f80a20da92ae017807b0b78702835a5be0d983620ce80a22658e421a686a29ea865a19485ca158843e15285e217685ce93c83d205084da54e809d017d466326948100dcd3a187a55d006c006006803667f800e6838ec264a86e2168805e022807a62983828a8408b00183a64e3979d01ec006006803601782ce01199d9017c036001801a64a800e68386e23b099fe5aa805e629866a33fa2a1017c036001801a003992a67f85a25aa83b25e79a0e01e9a063d2805d00dc00e001801a00d808e0229a0a02697a20e982c601199dd026c0065299599023c00e001801a00d9a025ab992e168808a6828686288808e62a89b620da4a237999de4198ca243b8a2aa189965023c006a4a97a20ce86861688cc250894260b782d61cb906271f9caa3b5999e6778de613887021dba635022c00601dc9966774037006800600d80765e5992202399faa4a812202296a1023c00626599d1022c3be56340870cc86ee3ae808d01dc0760068036001800e3d280860228a8e0019926031a1de3309bee3b5408b01d801a00d80060038f4a0218a8e01d80060038f4a096801a6434087001972616880861289799021c25a5e04077001800e00d801a01d8086a4d800602282aea2a80060549925022d6a658e85a251d408700197265e6807a5734077006803600180762658086473902a643a32e5a34087003801a00d800601d8996)) (q (ReplayFast.packedGroup 6 0x5ec80ea3b086e21a08a121178f82307974d008d16a0ef89966c7a0e21c485b25e39f661669071005c02e002401300080125cc802264f922e5494013000800a0b183a60119919002c002004802609080320028036005400b00c802600080120b580423b086e22e6944251197b220ea69e90984fa0eca86e111800a4738aa221b866260d859638685be14095aa3bd99ae10a8cb233d8029010c03200480260008996010801f0078019010d78e13e981500cc012009824200080323b086e22e698ba00dc99662540330ce8012009800201c801a003a5be028836a4ab807a3b086e22e695a9009c00200995da5a69486265922e5af402700480023b0802658980825af89965a640270ce80020289485004c002591801261782b238d86f6008993e19e891e8f6a58a2e091c68e09042188a77629f9bcd008c00203840175c4a8aa62e4013000805600087020b7a4ea549400b0cca49a92d8119000c002001800e004801a002959a50894260ef85b203a845e9cc99dd002c0120038006000801650894265ab8022a4a97a267782a25668abe0ce83aa07383d60028375008c012001800e0009a0a0048006003800201d40170048002003800664b401300180020038016008802600c801a3d180421b8804a94f91ce40a91c24148e223ae80fe0d9891a88e803616589a6198801252a404b52983be4b392ca0939781010d59250594120ef85b203a845e9cc99d500cc026008800e00180163d1800200693726499726031805205e8332877804a63a91c269da76e02ca5aa4149c7e1808e06633811a3b5846a2868cb6148851e1939d5630184c636f402700880060058002009803201083ce03f40430068002005800e00180220098eba00c86e294f91c271f8d76473902a4148e223d185b20108366020a23a2e6891a58686621a095ce57e801310a83320e1a50e2ce811a06782aa16f85021458512161865689c9e020048e4a15c404303c92ce4b280ea5d640330019412505979a5a986e20cca4262ce938e22da51e13e8086a1b832a19885be165905262898222aa8e1a33d959204682d632c842a6759996140802b27785860a981b9009c006649972645c9639008c0063ae800200882c694083a601186d6009a53e4fb93f24709c7e35d806222c8d3d009c00200580060089336564402300080160018022009815a3ae86e22e69479009c02a008c33a0038006005800200683aa0098032388a32a48789b6277a53e47091c671f90ee01082a2328a4e2379986600840430ea80064fc93eea2980ea01840330ea8eba0019412505a32a628a46e03a91c23dd9995009c3aa0ce80064dc937a64382a20f59516060a5424874017005800200c805a00983be00dc00600d402700380320168712005800600080520068996001804a0098037042833233e40270a186b29928a4a97b819a38982ca09d899616c916a00d810e01080261c5a199009c5b29928a4a001804e0098eaa8fb8de61229c8e622405b39080166c783be2658006000803201294aa001938e2ce85be1a789a500cce56005402b00080d1005c9e20058eba000800600a899600c805a0178baa622403300685b21ab8c5a030921e0ce83aa07081ce1d082d2135a4c21818602089837613ba75a29c854605d402b00680160008006265802a00c805e203a4265c196e216684b5017d61a94795cd00cc002016402b16c80060ea9b4207386d6583802264380062038eba00a9bae12d91c21669c7ea2997fd00ac0065f2805e61c40233ae963a58683da59a401700a860200685b2005801a00089968ca802a379800600380521808e0a380869a00c85b200180222538c56009846a3718cb63b5804a46791b6329906e20596e1009c3e60094033001968d00ac01a000a32a00a800e001805200c869a390a4f226580233ae8006012802213e9809008c006008405f166995a35d4053a4d86e25c94033001963a57395fa166938d008d7425b8867e019401f316802a16b86029f9400b0608a35000cebe0038002002801e0e983be00895ae03e9a32a1e9791008caa69a7802232694b1008caa65cb80ba68ba799007c00e001800a3d1800200780320088712017a0e27f340230b1802100cc2861a5a40a8e783162919d4200c991e5e4812256b40330a1916a03d810e00c922e650983a1668491007c00e001800a3d18052007871201786e27f3405f00387120018f461ba9fcd007c01e00082c60118d3d014c01e000a40a34f401f00380060028f460008aa601493361c4a69e45a82860ba805e1b89eca007866217b85d617da08e861a1c201a824670b8fbe3f28fe2400a2662e791de91b401f0c5a19a03d87c200786665c3405f4aa92a60939721014caa6530a69e0a186960c580f6902916a044801e1d686e26e38682477400b000899600283be34f4017316a7e5002c0022928e56003a39e002801652e8aa60559505005c00a000828636782ca0038e561ac8316265801a043812600c801616581fa0888422) (ReplayFast.packedGroup 3 0x5c006000800a64a96aa0039a0e3b08ba9004c00664a9a0e2e69a05002c002003800a56c8002003800a515945200685b200483be03a845e9cc99f5004c01a003800a00080125ee801651594525b1a32e89d90f2a1d99b603a80fa00f9a1d005c00e00280026514013002800200395b2003800a00099460ce9456514801a0ea93365b180a216c81ce03a98c216799b619a82b223482122a89a8e879400b000800a005801234f899628c94b656aa51e03ea39e54040130058012000800a006800e00183be45a80223d185b200980f27e0859a60d402716c916a0ef92e24b996ee))))) (ReplayFast.packedGroup 2 0x1800e000800a6838012005979e007801a1f6401f0019a065299595006c012000800600280165e7992a0a1800e6839c9e00783be269938d005c02e004c002001800e0029a0e64a86e23b0941e00696aa0048016629807a0078039))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z637:=zu 12 0 [8,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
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
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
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
  have Z1188:=zu 22 1 [20,30,6] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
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
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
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
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3115:=zu 60 0 [61,44,28] (by decide)
  have Z3121:=zu 60 0 [62,44,28] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  intro h8 h16 h22 h29 h42 h64 h78 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u93 := (R u29 (m.sepC 28 (by decide)) 29)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u96 := (R u94 (R u90 (R u78 (zu 29 1 [31,25,13] (by decide)) 78) 90) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s33399 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 3 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨(R u90 Z923 90),(R (R (zp true [41,61] [32] 0 1 (by decide)) u42 42) u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1884,(zp true [19,37,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2626,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨Z175,(zb 47 4 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z175⟩,⟨Z1042,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u126 126),Z1042,Z1042⟩,⟨(R Z2073 u8 8),(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2795,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨Z387,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u96 96),Z387,Z387⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨bk107.2.1.1.2.1.2,(zp true [47,55,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u90 Z2976 90),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [19,47] [16] 1 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1615 87),(R (zp true [14,26,41] [] 0 0 (by decide)) u42 42),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2478,(zp false [17,30] [46] 0 1 (by decide)),Z2478,Z2478⟩,⟨Z3239,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 26 2 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u87 Z981 87),(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1939,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨Z2663,(zp false [3,18,23] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z192,(zb 54 1 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),Z192⟩,⟨(R u87 Z1178 87),(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2091,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z2091,Z2091⟩,⟨(R u87 Z2831 87),(zp false [5,17,33] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [11,14] [16] 1 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1400,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1400,Z1400⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,18,23] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,35,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R (R Z3312 u96 96) u126 126),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 3 (by decide)),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.1.1⟩,⟨Z1003,(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),Z1003,Z1003⟩,⟨Z1985,(R (zp true [26,38,41] [] 0 0 (by decide)) u42 42),Z1985,Z1985⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z275 78),(zb 59 2 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),(R u78 Z275 78)⟩,⟨(R u87 Z1196 87),(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [37,41,55] [] 0 0 (by decide)) u42 42),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2868,(zp false [5,20,27] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1431,(zp true [11,38,55] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,23] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3087,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3087,Z3087⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R (zp true [14,41,47] [] 0 0 (by decide)) u42 42),Z1781,Z1781⟩,⟨bk49.1.2.2.1.1,(zp false [27,53] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3328,(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 39 0 (by decide)),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.1⟩,⟨Z1026,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z1026,Z1026⟩,⟨Z2044,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨(R u22 Z2749 22),(zp false [5,6,23] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z331,(zb 62 1 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z331⟩,⟨(R u29 Z1266 29),(zp true [11,14,35] [] 0 0 (by decide)),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨bk43.1.2.1.2.2.1,(zp true [38,55,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2888,(zp false [5,24,53] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [14,41] [16] 1 0 (by decide)) u42 42),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R u29 Z1487 29) u30 30),(zp true [11,59,62] [] 0 0 (by decide)),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(zp false [9,23,53] [] 0 0 (by decide)),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 Z816 78),(R (zp true [37,41] [32] 0 1 (by decide)) u42 42),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1862,(zp true [19,26,37] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3413,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 1 (by decide)),(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),(R u1 Z18 1)⟩,⟨Z936,(zp true [47,59] [16] 1 0 (by decide)),Z936,Z936⟩,⟨Z1888,(R (zp true [19,41,59] [] 0 0 (by decide)) u42 42),Z1888,Z1888⟩,⟨Z2645,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2645,Z2645⟩⟩,⟨⟨Z179,(zb 48 1 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),Z179⟩,⟨(R u22 Z1098 22),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u96 96),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2078,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u42 42) u96 96),Z2078,Z2078⟩,⟨(R Z2811 u23 23),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z394,(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),Z394,Z394⟩,⟨Z1361,(zp true [11,26,37] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u90 Z2992 90),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z611,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z611,Z611⟩,⟨(R (R Z1621 u93 93) u96 96),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2482,(zp false [17,51] [46] 0 1 (by decide)),Z2482,Z2482⟩,⟨Z3246,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 28 1 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z991,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z991,Z991⟩,⟨Z1955,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨Z2669,(zp false [3,18,54] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 55 2 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1182 87),(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2095,(zp true [35,37,59] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨Z2841,(zp false [5,17,54] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z455,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z455,Z455⟩,⟨Z1409,(zp true [11,35,38] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk45.1.2.2.2.1,(zp false [5,27] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨(R Z1755 u42 42),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨bk113.1.1.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R (R Z3316 u96 96) u126 126),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 35 3 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1007,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),Z1007,Z1007⟩,⟨Z1991,(R (zp true [26,41,59] [] 0 0 (by decide)) u42 42),Z1991,Z1991⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z288 78),(zb 59 5 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),(R u78 Z288 78)⟩,⟨(R u87 Z1200 87),(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2203,(zp true [37,47,55] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2875,(zp false [5,20,53] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨Z500,(zp true [11,62] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R u90 Z1441 90),(R (zp true [11,41,55] [] 0 0 (by decide)) u42 42),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3096,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3096,Z3096⟩⟩,⟨⟨Z772,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),Z772,Z772⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,41,62] [] 0 0 (by decide)) u42 42),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.2,(zp false [33,57] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3352,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 0 (by decide)),(zp false [18,33,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1030,(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),Z1030,Z1030⟩,⟨Z2049,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,⟨(R u22 Z2754 22),(zp false [5,6,54] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z335,(zb 62 5 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z335⟩,⟨(R Z1306 u93 93),(zp true [11,14,55] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [41,47,55] [] 0 0 (by decide)) u42 42),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk49.2.2.2.1.1,(zp false [5,27,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,55] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R u29 Z1491 29) u30 30),(zp true [14,19,35] [] 0 0 (by decide)),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,53] [40] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3179 u64 64),(zp false [9,53,54] [] 0 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1869,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1869,Z1869⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3420,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 5 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z960,(zp true [47,62] [16] 1 0 (by decide)),Z960,Z960⟩,⟨bk45.1.1.2.2.2.2,(zp true [19,47,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2649,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2649,Z2649⟩⟩,⟨⟨Z184,(zb 51 0 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),Z184⟩,⟨(R u22 Z1105 22),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u96 96),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2082,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),Z2082,Z2082⟩,⟨(R u87 Z2817 87),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z398,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),Z398,Z398⟩,⟨Z1383,(zp true [11,26,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z615,(zp true [26,37] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u42 42) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2486,(zp false [18,27] [46] 0 1 (by decide)),Z2486,Z2486⟩,⟨Z3260,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 31 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z995,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),Z995,Z995⟩,⟨Z1964,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1964,Z1964⟩,⟨Z2674,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2674,Z2674⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 57 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1186 87),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2099,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u42 42) u126 126),Z2099,Z2099⟩,⟨Z2852,(zp false [5,18,27] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z482 u14 14) u26 26) u42 42),(zp true [11,38] [32] 0 1 (by decide)),(R (R (R Z482 u14 14) u26 26) u42 42),(R (R (R Z482 u14 14) u26 26) u42 42)⟩,⟨Z1413,(zp true [11,35,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,39] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3073 u64 64),(zp false [6,23,53] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1770,(zp true [14,37,59] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.1.1.1,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3320,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,(zb 37 0 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),Z88⟩,⟨Z1017,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z1017,Z1017⟩,⟨Z1995,(zp true [26,47,59] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z315,(zb 61 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),Z315⟩,⟨(R u22 Z1216 22),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨bk43.1.2.2.2.2.1,(zp true [37,55,59] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2880,(zp false [5,23,27] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [14,26] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1448,(zp true [11,47,55] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3100,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3100,Z3100⟩⟩,⟨⟨Z776,(zp true [35,47] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1847,(zp true [14,47,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3373,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 44 0 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),(R Z163 u8 8)⟩,⟨Z1034,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z1034,Z1034⟩,⟨Z2054,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z2054,Z2054⟩,⟨(R Z2781 u126 126),(zp false [5,9,20] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),(zp false [51,53,54] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨(R u94 (R u90 Z1340 90) 94),(zp true [11,19,26] [] 0 0 (by decide)),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [41,55,59] [] 0 0 (by decide)) u42 42),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2942,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u29 Z1576 29),(zp true [14,19,47] [] 0 0 (by decide)),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R Z3183 u30 30),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [38,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1876,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1876,Z1876⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3439,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 24 4 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z970,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z970,Z970⟩,⟨bk109.1.1.2.2.1,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2653,(zp false [3,17,39] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z188,(zb 51 4 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z188⟩,⟨(R u22 Z1114 22),(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2086,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z2086,Z2086⟩,⟨Z2821,(zp false [5,17,23] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z403,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),Z403,Z403⟩,⟨Z1393,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1393,Z1393⟩,⟨bk107.2.1.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk43.2.2.2.2.2.2,(zp false [6,17,23] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(zp true [26,47] [32] 0 1 (by decide)),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1678,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1678,Z1678⟩,⟨bk49.1.1.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3295,(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 11 (by decide)),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨Z999,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z999,Z999⟩,⟨Z1976,(zp true [26,37,47] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2678,(zp false [3,23,53] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 5 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R u87 Z1192 87),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2863,(zp false [5,18,54] [] 0 0 (by decide)),Z2863,Z2863⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,55] [32] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1421,(zp true [11,37,59] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3078 u64 64),(zp false [6,51,53] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1776,(zp true [14,38,47] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk113.1.2.1.1.2.1,(zp false [27,33] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3324,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 0 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1021,(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),Z1021,Z1021⟩,⟨Z2021,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z2021,Z2021⟩,⟨Z2731,(zp false [5,6,9] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(zb 61 4 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1237 87),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨bk43.1.2.2.1.2.2,(zp true [37,59,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2884,(zp false [5,23,53] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1455 90),(zp true [11,55,59] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3104,(zp false [9,20,23] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨Z808,(zp true [35,62] [32] 0 1 (by decide)),Z808,Z808⟩,⟨Z1856,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1856,Z1856⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3385,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 47 0 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1038,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u42 42),Z1038,Z1038⟩,⟨Z2061,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z2061,Z2061⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [5,9,53] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z382,(R (zp true [7,26] [16] 0 0 (by decide)) u8 8),Z382,Z382⟩,⟨(R u94 (R u90 Z1345 90) 94),(zp true [11,19,38] [] 0 0 (by decide)),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u42 42),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z2968 u26 26),(zp false [5,39,53] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1584 29),(zp true [14,19,62] [] 0 0 (by decide)),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [17,23] [40] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,(R (zp true [41,47] [32] 0 1 (by decide)) u42 42),Z883,Z883⟩,⟨Z1880,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1880,Z1880⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3464,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 4 (by decide)),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨(R u90 Z924 90),(R (zp true [41,62] [32] 0 1 (by decide)) u42 42),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1885,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1885,Z1885⟩,⟨Z2628,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨Z176,(m.conC 10 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),Z176⟩,⟨(R u29 (R u22 Z1051 22) 29),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R u29 (R u22 Z1051 22) 29),(R u29 (R u22 Z1051 22) 29)⟩,⟨(R Z2074 u8 8),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2801,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨Z389,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u96 96),Z389,Z389⟩,⟨(R u94 (R u90 Z1352 90) 94),(zp true [11,19,62] [] 0 0 (by decide)),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u107 Z2241 107),(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2982 90),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z599,(zp true [19,47] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R u87 Z1616 87),(zp true [14,26,47] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2479,(zp false [17,33] [46] 0 1 (by decide)),Z2479,Z2479⟩,⟨Z3241,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 27 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z986,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z986,Z986⟩,⟨Z1943,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1943,Z1943⟩,⟨Z2665,(zp false [3,18,39] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z193,(zb 54 2 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),Z193⟩,⟨(R u87 Z1179 87),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2092,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z2092,Z2092⟩,⟨(R u87 Z2833 87),(zp false [5,17,39] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,14] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1401,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1401,Z1401⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [6,18,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,35,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R (R Z3313 u96 96) u126 126),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 33 4 (by decide)),(zp false [17,30,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1004,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u126 126),Z1004,Z1004⟩,⟨Z1986,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1986,Z1986⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z277,(m.conC 8 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z277⟩,⟨(R u87 Z1197 87),(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u42 42) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2195,(R (zp true [37,41,59] [] 0 0 (by decide)) u42 42),Z2195,Z2195⟩,⟨Z2871,(zp false [5,20,30] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,(zp true [11,38,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.2.1.1.1.2,(zp false [6,30] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3089,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z3089,Z3089⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,(R (zp true [14,41,55] [] 0 0 (by decide)) u42 42),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3337,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 39 1 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1027,(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),Z1027,Z1027⟩,⟨Z2046,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z2046,Z2046⟩,⟨(R u22 Z2750 22),(zp false [5,6,33] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z332 87),(zb 62 2 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨(R Z1278 u26 26),(zp true [11,14,37] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2889,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),Z2889,Z2889⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [14,41] [32] 0 1 (by decide)) u42 42),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R u29 Z1488 29) u30 30),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨bk109.2.2.2.2.2.2,(zp false [9,27,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z818 78),(zp true [37,47] [32] 0 1 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1863,(R (zp true [19,26,41] [] 0 0 (by decide)) u42 42),Z1863,Z1863⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,5,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3415,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 2 (by decide)),(R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64),bk65.1.1.1.1.2.1⟩,⟨(R Z957 u23 23),(zp true [47,59] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1889,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u42 42) u126 126),Z1889,Z1889⟩,⟨Z2646,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2646,Z2646⟩⟩,⟨⟨Z180,(zb 48 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z180⟩,⟨(R u22 Z1099 22),(R (R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u42 42) u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2079,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u42 42) u96 96),Z2079,Z2079⟩,⟨(R Z2812 u23 23),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z395,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),Z395,Z395⟩,⟨Z1362,(R (zp true [11,26,41] [] 0 0 (by decide)) u42 42),Z1362,Z1362⟩,⟨bk43.2.1.2.2.1.2,(zp true [55,59,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z2993 u126 126),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z612,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z612,Z612⟩,⟨Z1630,(zp true [14,26,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2483,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2483,Z2483⟩,⟨Z3250,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 28 4 (by decide)),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.2⟩,⟨Z992,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z992,Z992⟩,⟨Z1956,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨Z2671,(zp false [3,20,23] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 55 3 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1183 87),(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2096,(zp true [35,38,62] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z2843,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z2843,Z2843⟩⟩,⟨⟨Z459,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z459,Z459⟩,⟨Z1410,(R (zp true [11,35,41] [] 0 0 (by decide)) u42 42),Z1410,Z1410⟩,⟨bk45.2.1.1.1.1,(zp false [5,30] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3047,(zp false [6,23,27] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨(R Z1756 u42 42),(R (zp true [14,37,41] [] 0 0 (by decide)) u42 42),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨bk113.1.1.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3317,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 35 4 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1008,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u96 96),Z1008,Z1008⟩,⟨Z1992,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u42 42) u126 126),Z1992,Z1992⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z291 78),(m.conC 0 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),(R u78 Z291 78)⟩,⟨Z1201,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u126 126),Z1201,Z1201⟩,⟨Z2204,(zp true [37,47,59] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2876,(zp false [5,20,54] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u90 Z501 90),(zp true [14,19] [16] 1 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1442 90),(R (zp true [11,41,59] [] 0 0 (by decide)) u42 42),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3097,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z3097,Z3097⟩⟩,⟨⟨Z773,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z773,Z773⟩,⟨bk107.1.1.2.2.2.2,(zp true [14,47,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.2.1,(zp false [39,53] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3353,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,(zb 42 2 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z141⟩,⟨Z1031,(R (zp true [7,19,55] [] 0 0 (by decide)) u8 8),Z1031,Z1031⟩,⟨Z2050,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2050,Z2050⟩,⟨Z2755,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2755,Z2755⟩⟩,⟨⟨(R u87 Z336 87),(zp true [14] [16,32] 0 1 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),(R u87 Z336 87)⟩,⟨(R u94 (R u90 Z1334 90) 94),(zp true [11,14,59] [] 0 0 (by decide)),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u42 42),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,27,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,55] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1572,(zp true [14,19,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [37,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1870,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1870,Z1870⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3432,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 0 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z962 u23 23),(zp true [47,62] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2650,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2650,Z2650⟩⟩,⟨⟨Z185,(zb 51 1 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z185⟩,⟨(R u22 Z1107 22),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u96 96) u126 126),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2083,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z2083,Z2083⟩,⟨Z2818,(R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2818,Z2818⟩⟩,⟨⟨Z400,(R (zp true [7,55] [16] 1 0 (by decide)) u8 8),Z400,Z400⟩,⟨Z1385,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,23] [40] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk43.2.2.2.1.2.2,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z616,(zp true [26,38] [32] 0 1 (by decide)),Z616,Z616⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3261,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 31 2 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z996,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u96 96),Z996,Z996⟩,⟨Z1967,(R (zp true [26,35,41] [] 0 0 (by decide)) u42 42),Z1967,Z1967⟩,⟨Z2675,(zp false [3,23,30] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 57 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1188 87),(R (zp true [7,37,62] [] 0 0 (by decide)) u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2100,(zp true [35,47,62] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨Z2853,(zp false [5,18,33] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (zp true [11,41] [32] 0 1 (by decide)) u42 42),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1418,(R (zp true [11,37,41] [] 0 0 (by decide)) u42 42),Z1418,Z1418⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,51] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3074 u64 64),(zp false [6,27,53] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R (zp true [31,41] [16] 1 0 (by decide)) u42 42) u96 96),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1772,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3321,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 37 1 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.2.2⟩,⟨Z1018,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u42 42),Z1018,Z1018⟩,⟨Z2006,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z318,(m.conC 7 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z318⟩,⟨Z1219,(R (zp true [7,55,62] [] 0 0 (by decide)) u8 8),Z1219,Z1219⟩,⟨bk43.2.1.1.1.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2881,(zp false [5,23,30] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1449,(zp true [11,47,59] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3101,(R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z804 78),(zp true [35,55] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1849,(zp true [14,55,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.1.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3375,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 44 1 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨Z1035,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u96 96),Z1035,Z1035⟩,⟨Z2055,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u42 42) u96 96),Z2055,Z2055⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [5,9,23] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1341 90),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u42 42) u126 126),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2946,(zp false [5,33,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z559,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z559,Z559⟩,⟨Z1578,(zp true [14,19,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨Z2435,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),Z2435,Z2435⟩,⟨(R (R Z3184 u30 30) u64 64),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1877,(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),Z1877,Z1877⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,6,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3460,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 24 5 (by decide)),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.1⟩,⟨Z971,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z971,Z971⟩,⟨bk109.1.1.2.1.2,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2654,(zp false [3,17,51] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z189,(zb 51 5 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),Z189⟩,⟨(R u87 Z1175 87),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2088,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z2088,Z2088⟩,⟨(R u87 Z2822 87),(zp false [5,17,24] [] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z404,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u126 126),Z404,Z404⟩,⟨Z1394,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u42 42) u96 96),Z1394,Z1394⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [6,17,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(zp true [26,55] [16] 1 0 (by decide)),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.2.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk49.1.1.1.2.2.2,bk49.1.1.1.2.2.2⟩,⟨Z3296,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3296,Z3296⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 33 0 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1000,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u42 42),Z1000,Z1000⟩,⟨Z1981,(zp true [26,37,59] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2679,(zp false [3,23,54] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z244,(m.conC 2 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z244⟩,⟨(R u87 Z1193 87),(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2864 u64 64),(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [11,55] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1422,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3080,(zp false [6,53,54] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u78 Z719 78),(R (zp true [31,47] [32] 0 0 (by decide)) u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1778,(zp true [14,38,55] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u113 Z2521 113),(zp false [27,39] [40] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 38 1 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨Z1022,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u126 126),Z1022,Z1022⟩,⟨Z2025,(zp true [26,55,62] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2734,(zp false [5,6,17] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z328,(zb 61 5 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z328⟩,⟨Z1246,(zp true [11,14,19] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨bk43.1.2.2.1.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z2885,(zp false [5,23,54] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1459,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1459,Z1459⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3105,(zp false [9,20,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z810,(R (zp true [37,41] [16] 0 0 (by decide)) u42 42),Z810,Z810⟩,⟨Z1858,(zp true [14,59,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3388,(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z172,(zb 47 1 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z172⟩,⟨Z1039,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z1039,Z1039⟩,⟨Z2063,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z2063,Z2063⟩,⟨Z2787,(zp false [5,9,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z383,(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),Z383,Z383⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (zp true [11,19,41] [] 0 0 (by decide)) u42 42),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u42 42) u126 126),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R Z2970 u26 26) u42 42),(zp false [5,39,54] [] 0 0 (by decide)),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1585 29),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [17,23] [40] 1 0 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u22 Z895 22),(R (zp true [41,55] [32] 0 1 (by decide)) u42 42),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1881,(zp true [19,35,37] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3465,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 17 5 (by decide)),(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),bk1.1.1.1.1.2.2⟩,⟨(R u90 Z929 90),(zp true [47,55] [16] 1 0 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1886,(R (zp true [19,41,47] [] 0 0 (by decide)) u42 42),Z1886,Z1886⟩,⟨Z2639,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z2639,Z2639⟩⟩,⟨⟨Z177,(zb 47 5 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z177⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2076,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z2076,Z2076⟩,⟨(R Z2809 u23 23),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z391,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),Z391,Z391⟩,⟨(R u90 Z1357 90),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2242,(zp true [47,59,62] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u90 Z2987 90),(zp false [6,9,53] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z605,(zp true [19,55] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1617,(zp true [14,26,55] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2480,(zp false [17,39] [40] 0 0 (by decide)),Z2480,Z2480⟩,⟨Z3242,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z35,(zb 27 3 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z35⟩,⟨Z989,(zp true [59,62] [16] 1 0 (by decide)),Z989,Z989⟩,⟨Z1944,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1944,Z1944⟩,⟨Z2666,(zp false [3,18,51] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z194,(m.conC 3 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),Z194⟩,⟨(R u87 Z1180 87),(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2093,(R (zp true [35,37,41] [] 0 0 (by decide)) u42 42),Z2093,Z2093⟩,⟨Z2834,(zp false [5,17,51] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk1.2.2.2.1.2.2,(zp true [11,19] [32] 0 1 (by decide)),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨Z1407,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1407,Z1407⟩,⟨bk107.2.2.1.1.1,(zp false [5,23] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1731,(zp true [14,35,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R (R Z3314 u96 96) u126 126),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 33 5 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1005,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z1005,Z1005⟩,⟨Z1988,(R (zp true [26,41,47] [] 0 0 (by decide)) u42 42),Z1988,Z1988⟩,⟨bk49.2.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z282 78),(zb 59 3 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨(R u87 Z1198 87),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2201,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u42 42) u126 126),Z2201,Z2201⟩,⟨Z2872,(zp false [5,20,33] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1433,Z1433⟩,⟨bk109.1.2.2.1.1,(zp false [6,53] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3091,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3091,Z3091⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [14,41,59] [] 0 0 (by decide)) u42 42),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3339,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 39 2 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1028,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z1028,Z1028⟩,⟨Z2047,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u42 42) u96 96),Z2047,Z2047⟩,⟨(R u22 Z2752 22),(zp false [5,6,51] [] 0 0 (by decide)),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z333,(zb 62 3 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),Z333⟩,⟨(R u90 Z1283 90),(R (zp true [11,14,41] [] 0 0 (by decide)) u42 42),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2225 43),(zp true [38,59,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2890,(zp false [5,27,39] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R u29 Z1489 29) u30 30),(zp true [14,19,26] [] 0 0 (by decide)),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z821,(zp true [37,55] [32] 0 1 (by decide)),Z821,Z821⟩,⟨Z1866,(zp true [19,26,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.1.2.1.2.1,(zp false [3,5,27] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3417,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 3 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z958 u23 23),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1890,(R (zp true [19,41,62] [] 0 0 (by decide)) u42 42),Z1890,Z1890⟩,⟨Z2647,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2647,Z2647⟩⟩,⟨⟨Z181,(zb 48 4 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z181⟩,⟨(R u22 Z1101 22),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u96 96),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2080,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u42 42) u96 96) u126 126),Z2080,Z2080⟩,⟨Z2815,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2815,Z2815⟩⟩,⟨⟨Z396,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u42 42),Z396,Z396⟩,⟨Z1365,(zp true [11,26,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2999,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨Z613,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z613,Z613⟩,⟨(R (R Z1646 u16 16) u30 30),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2484,(zp false [18,23] [40] 0 0 (by decide)),Z2484,Z2484⟩,⟨Z3252,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 5 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z993,(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),Z993,Z993⟩,⟨Z1959,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1959,Z1959⟩,⟨Z2672,(zp false [3,20,39] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 9 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1184 87),(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2097,(R (zp true [35,41,47] [] 0 0 (by decide)) u42 42),Z2097,Z2097⟩,⟨Z2844,(zp false [5,18,20] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [11,35] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1411,(zp true [11,35,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,30] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3052,(zp false [6,23,33] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1768,(zp true [14,37,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3318,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 35 5 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1009,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),Z1009,Z1009⟩,⟨Z1993,(R (zp true [26,41,62] [] 0 0 (by decide)) u42 42),Z1993,Z1993⟩,⟨bk113.2.2.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z296 u86 86),(m.conC 1 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R Z296 u86 86)⟩,⟨(R u22 Z1212 22),(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2205,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2205,Z2205⟩,⟨Z2877,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [14,19] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1443 90),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u42 42) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk109.2.1.2.1.1,(zp false [9,23] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3098,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z3098,Z3098⟩⟩,⟨⟨Z774,(zp true [35,37] [32] 0 1 (by decide)),Z774,Z774⟩,⟨bk107.1.1.2.2.2.1,(zp true [14,47,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.2,(zp false [51,53] [40] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3357,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z161,(zb 42 4 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),Z161⟩,⟨Z1032,(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),Z1032,Z1032⟩,⟨Z2051,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z2051,Z2051⟩,⟨Z2763,(zp false [5,9,17] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z340 87),(R (zp true [7,11] [16] 0 0 (by decide)) u8 8),(zp false [39,53,54] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u42 42) u126 126),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,59] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u29 Z1573 29),(zp true [14,19,38] [] 0 0 (by decide)),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [38,41] [32] 0 1 (by decide)) u42 42),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1873,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1873,Z1873⟩,⟨bk49.2.1.1.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,⟨Z3434,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u87 Z967 87),(zp true [55,59] [16] 1 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1913,(zp true [19,47,62] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨Z2651,(zp false [3,17,18] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z186,(zb 51 2 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z186⟩,⟨(R u22 Z1108 22),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u96 96),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2084,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),Z2084,Z2084⟩,⟨Z2819,(zp false [5,17,18] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z401,(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),Z401,Z401⟩,⟨Z1388,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1388,Z1388⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z617,(R (zp true [26,41] [32] 0 1 (by decide)) u42 42),Z617,Z617⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3262,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 31 4 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z997,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨Z1973,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1973,Z1973⟩,⟨Z2676,(zp false [3,23,39] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 57 3 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1190 87),(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2101,(zp true [35,55,59] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨Z2856,(zp false [5,18,39] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),(zp true [11,47] [16] 1 0 (by decide)),(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1419,(zp true [11,37,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u45 Z2312 45),(zp false [5,53] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3075 u64 64),(zp false [6,33,53] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R (zp true [31,41] [32] 0 1 (by decide)) u42 42) u96 96),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1774,(zp true [14,37,62] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.2.2.2.1,(zp false [27,30] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3322,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 37 3 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1019,(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),Z1019,Z1019⟩,⟨Z2017,(zp true [26,47,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(zb 61 2 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1233 87),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨bk43.1.2.2.2.1.1,(zp true [37,55,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2882,(zp false [5,23,33] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z512,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z512,Z512⟩,⟨(R u90 Z1453 90),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3102,(zp false [9,17,33] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z805 78),(zp true [35,59] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1850,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3382,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z165,(zb 44 4 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z165⟩,⟨Z1036,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z1036,Z1036⟩,⟨Z2057,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z2057,Z2057⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [5,9,33] [] 0 0 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z348,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),Z348,Z348⟩,⟨(R u90 Z1342 90),(zp true [11,19,35] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.2.1.1,(R (zp true [41,55,62] [] 0 0 (by decide)) u42 42),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2947,(zp false [5,33,54] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨Z565,(zp true [14,62] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1579,(zp true [14,19,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R Z2456 u64 64),(zp false [17,18] [46] 0 1 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1878,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1878,Z1878⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3462,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 0 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u87 Z979 87),(zp true [55,62] [16] 1 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨bk109.1.1.2.2.2.2,(zp true [19,59,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2659,(zp false [3,17,54] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z190,(zb 53 1 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),Z190⟩,⟨(R u87 Z1176 87),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2089,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z2089,Z2089⟩,⟨(R u87 Z2823 87),(zp false [5,17,27] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z405,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u126 126),Z405,Z405⟩,⟨Z1395,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1395,Z1395⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,6] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [6,17,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [26,55] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [14,35,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u49 Z2505 49),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3298,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 1 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1001,(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),Z1001,Z1001⟩,⟨Z1982,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1982,Z1982⟩,⟨Z2680,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z2680,Z2680⟩⟩,⟨⟨Z247,(zb 59 0 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z247⟩,⟨(R u87 Z1194 87),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [37,38,41] [] 0 0 (by decide)) u42 42),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2866 u64 64),(zp false [5,20,23] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [11,59] [32] 0 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,(zp true [11,37,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.1.2.2.1.2,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3083,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3083,Z3083⟩⟩,⟨⟨Z724,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z724,Z724⟩,⟨Z1779,(zp true [14,38,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2522,(zp false [27,39] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3326,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 38 3 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1024,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z1024,Z1024⟩,⟨Z2032,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨(R u22 Z2743 22),(zp false [5,6,18] [] 0 0 (by decide)),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u87 Z329 87),(zb 62 0 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),(R u87 Z329 87)⟩,⟨(R (R Z1253 u86 86) u96 96),(zp true [11,14,26] [] 0 0 (by decide)),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨bk43.2.1.1.1.2.1,(R (zp true [38,41,55] [] 0 0 (by decide)) u42 42),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z2886,(zp false [5,23,57] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [14,38] [16] 1 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R Z1464 u96 96),(zp true [11,55,62] [] 0 0 (by decide)),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z812,(R (zp true [37,41] [16] 1 0 (by decide)) u42 42),Z812,Z812⟩,⟨Z1859,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1859,Z1859⟩,⟨bk113.1.2.2.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3390,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z173,(zb 47 2 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z173⟩,⟨Z1040,(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),Z1040,Z1040⟩,⟨Z2066,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z2066,Z2066⟩,⟨Z2790,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2790,Z2790⟩⟩,⟨⟨Z385,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),Z385,Z385⟩,⟨(R u90 Z1348 90),(zp true [11,19,47] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.1.2.1.2.2.2,(zp true [47,55,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z2971 u26 26) u42 42),(zp false [5,51,54] [] 0 0 (by decide)),(R (R Z2971 u26 26) u42 42),(R (R Z2971 u26 26) u42 42)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [19,37] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1588 29),(zp true [14,26,35] [] 0 0 (by decide)),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [17,23] [46] 0 1 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u22 Z896 22),(R (zp true [41,59] [32] 0 1 (by decide)) u42 42),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1882,(R (zp true [19,37,41] [] 0 0 (by decide)) u42 42),Z1882,Z1882⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3467,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 0 (by decide)),(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨(R Z932 u86 86),(zp true [47,55] [32] 0 1 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1887,(R (zp true [19,41,55] [] 0 0 (by decide)) u42 42),Z1887,Z1887⟩,⟨Z2642,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2642,Z2642⟩⟩,⟨⟨Z178,(zb 48 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z178⟩,⟨(R u22 Z1096 22),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2077,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u42 42) u96 96),Z2077,Z2077⟩,⟨(R Z2810 u23 23),(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z392,(R (zp true [7,37] [16] 1 0 (by decide)) u8 8),Z392,Z392⟩,⟨Z1360,(zp true [11,26,35] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u90 Z2988 90),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z608,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z608,Z608⟩,⟨(R u87 Z1618 87),(zp true [14,26,59] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2481,(zp false [17,39] [46] 0 1 (by decide)),Z2481,Z2481⟩,⟨Z3244,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 28 0 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z990,(zp true [59,62] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1950,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u42 42) u96 96),Z1950,Z1950⟩,⟨Z2668,(zp false [3,18,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 54 5 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1181 87),(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2094,(zp true [35,37,55] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z2840,(zp false [5,17,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1408,(zp true [11,35,37] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk45.1.2.2.2.2.1,(zp false [5,23] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1754,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.1,(zp false [23,39] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R Z3315 u96 96),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 35 2 (by decide)),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.1⟩,⟨Z1006,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z1006,Z1006⟩,⟨Z1990,(R (zp true [26,41,55] [] 0 0 (by decide)) u42 42),Z1990,Z1990⟩,⟨bk113.2.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z284 78),(zb 59 4 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),(R u78 Z284 78)⟩,⟨(R u87 Z1199 87),(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2202,(R (zp true [37,41,62] [] 0 0 (by decide)) u42 42),Z2202,Z2202⟩,⟨Z2873,(zp false [5,20,39] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u90 Z499 90),(zp true [11,62] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1437 u26 26),(R (zp true [11,41,47] [] 0 0 (by decide)) u42 42),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3095,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z3095,Z3095⟩⟩,⟨⟨Z750,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),Z750,Z750⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u42 42) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3351,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 39 5 (by decide)),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.1⟩,⟨Z1029,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u42 42),Z1029,Z1029⟩,⟨Z2048,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z2048,Z2048⟩,⟨(R u22 Z2753 22),(zp false [5,6,53] [] 0 0 (by decide)),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R u87 Z334 87),(zb 62 4 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨(R u90 Z1284 90),(zp true [11,14,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2891,(zp false [5,27,51] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R u29 Z1490 29) u30 30),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [9,39,53] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z828 u96 96),(zp true [37,59] [32] 0 1 (by decide)),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1867,(zp true [19,26,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2575,(zp false [3,5,39] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3418,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 4 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z959 u23 23),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk45.1.1.2.2.1,(zp true [19,47,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2648,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨Z182,(zb 48 5 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z182⟩,⟨(R u22 Z1102 22),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u96 96),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2081,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u42 42) u96 96),Z2081,Z2081⟩,⟨Z2816,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2816,Z2816⟩⟩,⟨⟨Z397,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u42 42),Z397,Z397⟩,⟨Z1371,(zp true [11,26,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z614,(zp true [26,35] [16] 1 0 (by decide)),Z614,Z614⟩,⟨(R (R Z1647 u30 30) u64 64),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2485,(zp false [18,23] [46] 0 1 (by decide)),Z2485,Z2485⟩,⟨Z3258,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 31 0 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z994,(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),Z994,Z994⟩,⟨Z1962,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1962,Z1962⟩,⟨Z2673,(zp false [3,20,53] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 55 4 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1185 87),(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2098,(R (zp true [35,41,55] [] 0 0 (by decide)) u42 42),Z2098,Z2098⟩,⟨Z2847,(zp false [5,18,23] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(zp true [11,37] [32] 0 1 (by decide)),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1412,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1412,Z1412⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,39] [40] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3067,(zp false [6,23,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z708 78),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1769,(zp true [14,37,55] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.1.2.1.1,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3319,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,(zb 36 1 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z87⟩,⟨Z1016,(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),Z1016,Z1016⟩,⟨Z1994,(zp true [26,47,55] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z300,(zb 61 0 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),Z300⟩,⟨(R u22 Z1214 22),(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2206,(zp true [37,47,62] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2879,(zp false [5,23,24] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,26] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1447,(R (zp true [11,41,62] [] 0 0 (by decide)) u42 42),Z1447,Z1447⟩,⟨(R u109 Z2328 109),(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3099,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3099,Z3099⟩⟩,⟨⟨Z775,(R (zp true [35,41] [32] 0 1 (by decide)) u42 42),Z775,Z775⟩,⟨Z1837,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨bk49.1.2.2.2.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3359,(R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 42 5 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨Z1033,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u126 126),Z1033,Z1033⟩,⟨Z2052,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z2052,Z2052⟩,⟨Z2772,(zp false [5,9,18] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z342 87),(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),(R u87 Z342 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(zp true [11,14,62] [] 0 0 (by decide)),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u42 42),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u29 Z1575 29),(R (zp true [14,19,41] [] 0 0 (by decide)) u42 42),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [38,47] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1875,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u42 42) u96 96),Z1875,Z1875⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3437,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 3 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u87 Z969 87),(zp true [55,59] [32] 0 1 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨bk109.1.1.2.1.1,(zp true [19,55,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2652,(zp false [3,17,23] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z187,(zb 51 3 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z187⟩,⟨(R u22 Z1111 22),(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2085,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z2085,Z2085⟩,⟨(R u87 Z2820 87),(zp false [5,17,20] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z402,(R (zp true [7,59] [16] 1 0 (by decide)) u8 8),Z402,Z402⟩,⟨Z1391,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1391,Z1391⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk43.2.2.2.1.1,(zp false [6,17,20] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z618,(zp true [26,47] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,23] [40] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3263,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 31 5 (by decide)),(zp false [17,23,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z998,(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),Z998,Z998⟩,⟨Z1975,(R (zp true [26,37,41] [] 0 0 (by decide)) u42 42),Z1975,Z1975⟩,⟨Z2677,(zp false [3,23,51] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 57 4 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1191 87),(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [35,55,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2861 u64 64),(zp false [5,18,53] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),(zp true [11,47] [32] 0 1 (by decide)),(R (R (R Z485 u14 14) u26 26) u42 42),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,⟨Z1420,(zp true [11,37,55] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,54] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3077 u64 64),(zp false [6,39,53] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (zp true [31,47] [16] 0 0 (by decide)) u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1775,(R (zp true [14,38,41] [] 0 0 (by decide)) u42 42),Z1775,Z1775⟩,⟨bk113.1.2.1.1.2.2,(zp false [27,30] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3323,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 37 4 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.1⟩,⟨Z1020,(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),Z1020,Z1020⟩,⟨Z2018,(zp true [26,55,59] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(zb 61 3 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1234 87),(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2883,(zp false [5,23,39] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,35] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u90 Z1454 90),(zp true [11,47,62] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3103,(zp false [9,18,53] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1853,(zp true [14,55,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3384,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(m.conC 4 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1037,(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),Z1037,Z1037⟩,⟨Z2060,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z2060,Z2060⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [5,9,39] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z380,(R (zp true [7,19] [32] 0 1 (by decide)) u8 8),Z380,Z380⟩,⟨(R u94 (R u90 Z1344 90) 94),(zp true [11,19,37] [] 0 0 (by decide)),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u42 42) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2957,(zp false [5,39,51] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨Z579,(zp true [14,62] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1582,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1582,Z1582⟩,⟨(R Z2457 u16 16),(zp false [17,20] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [41,47] [16] 1 0 (by decide)) u42 42),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1879,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1879,Z1879⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3463,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 1 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u87 Z980 87),(zp true [55,62] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2662,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2662,Z2662⟩⟩,⟨⟨Z191,(zb 54 0 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),Z191⟩,⟨(R u87 Z1177 87),(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2090,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z2090,Z2090⟩,⟨(R u87 Z2828 87),(zp false [5,17,30] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z406,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),Z406,Z406⟩,⟨Z1397,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1397,Z1397⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [26,59] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,35,41] [] 0 0 (by decide)) u42 42),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3307,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 2 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1002,(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨Z1984,(zp true [26,37,62] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨Z2681,(zp false [3,24,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zb 59 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1195 87),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [37,41,47] [] 0 0 (by decide)) u42 42),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2867,(zp false [5,20,24] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,59] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1430,(R (zp true [11,38,41] [] 0 0 (by decide)) u42 42),Z1430,Z1430⟩,⟨bk109.2.1.1.2.1,(zp false [6,20] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3085,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z3085,Z3085⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.2,(zp false [27,51] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3327,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 38 4 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1025,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u96 96),Z1025,Z1025⟩,⟨Z2043,(zp true [26,59,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2748,(zp false [5,6,20] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z330,(m.conC 6 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z330⟩,⟨Z1254,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨bk43.1.2.1.2.2.2,(zp true [38,47,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2887,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),Z2887,Z2887⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u29 Z1477 29),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(zp false [9,23,39] [] 0 0 (by decide)),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [37,41] [32] 0 0 (by decide)) u42 42),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1861,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1861,Z1861⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,5,18] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3412,(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z174,(zb 47 3 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z174⟩,⟨Z1041,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z1041,Z1041⟩,⟨(R Z2072 u8 8),(R (R (zp true [31,38,41] [] 0 0 (by decide)) u42 42) u96 96),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2793,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2793,Z2793⟩⟩,⟨⟨Z386,(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u96 96),Z386,Z386⟩,⟨(R u94 (R u90 Z1350 90) 94),(zp true [11,19,59] [] 0 0 (by decide)),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z2972 u26 26) u42 42),(zp false [5,53,54] [] 0 0 (by decide)),(R (R Z2972 u26 26) u42 42),(R (R Z2972 u26 26) u42 42)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [19,41] [32] 0 1 (by decide)) u42 42),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1591,(zp true [14,26,37] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2475,(zp false [17,27] [46] 0 1 (by decide)),Z2475,Z2475⟩,⟨Z3238,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3238,Z3238⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [41,61] [16] 1 0 (by decide)) u42 42) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1883,(zp true [19,37,47] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3488,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
