import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121147509) (lf 9002803818478277361676) (lf 57349)) (node (lf 12550627467) (lf 1008913531800387648) (lf 12550627467) (lf 12550627467)) (node (lf 135801968418983) (lf 9371765731446508404766) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 116562057658446) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 40134926016521) (lf 3293453) (lf 9002776801278559600660) (lf 40134926016521)) (node (lf 30239724216359) (lf 783705508053106704) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956079) (lf 1008898683830009896) (lf 69823350956079) (lf 69823350956079)) (node (lf 1663131) (lf 950350790772703252) (lf 1663131) (lf 1663131))) (node (node (lf 43433863553039) (lf 3506491) (lf 107764757299268) (lf 43433863553039)) (node (lf 102816082649227) (lf 10200907800) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485877828) (lf 139649654702126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 1098994319367241776) (lf 7047258181) (lf 7047258181))) (node (node (lf 82814444134824463330082835) (lf 3162479) (lf 1098981674312433702) (lf 82814444134824463330082835)) (node (lf 11215841098488869093392) (lf 86869740339228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 61028331806735) (lf 109963645616186) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 8560081958509419560968) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 1335431) (lf 17114816747) (lf 9003056020057410568204) (lf 1335431)) (node (lf 88521357582479) (lf 1144030866671910996) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510377) (lf 918821193455861790) (lf 4362510377) (lf 4362510377)) (node (lf 1728711) (lf 15033368672) (lf 1728711) (lf 1728711))) (node (node (lf 110512261177481) (lf 3424537) (lf 9003056024455457079316) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 864770301614358544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 532543) (lf 864791188308672556) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 122606956314666) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124955783) (lf 3457353) (lf 1099008062188847212) (lf 113810124955783)) (node (lf 59926403915789) (lf 810731504132325400) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 900818889574252596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 129756532932670) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 3375485) (lf 1044938479052324906) (lf 99516071190675)) (node (lf 92484965266054652776169490) (lf 918836583665713180) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 1144016568390221882) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 720654015100207116) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 2483200005) (lf 140204243271902) (lf 846773496498749454) (lf 2483200005)) (node (lf 864779649745617040) (lf 7379382255796850196496) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 34638576115755) (lf 810740295393443880) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 103363220496392) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476770955) (lf 3260709) (lf 801732003874881574) (lf 11476770955)) (node (lf 57727649128485) (lf 123154966773776) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 983084) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 122608164306980) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 26939175837705) (lf 3424597) (lf 7231916400593078714404) (lf 26939175837705)) (node (lf 34637770743823) (lf 864774699392434200) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162629) (lf 12080611380) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 846754804398145544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691241495) (lf 100066497314844) (lf 1062946276330946608) (lf 3691241495)) (node (lf 3557187605) (lf 13825064988) (lf 3557187605) (lf 3557187605)) (node (lf 114912858316945) (lf 12885884992) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662515) (lf 738678309214519308) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1543577607) (lf 3227907) (lf 882793497827508244) (lf 1543577607)) (node (lf 55528894308389) (lf 711647914015047696) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224218816401005428890) (lf 7527136365566029725736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 679963) (lf 950350790235832332) (lf 679963) (lf 679963))) (node (node (lf 80999653353768227677749252) (lf 3178801) (lf 1098971778305130538) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 83571205439512) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302198343) (lf 864786794020339758) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 1062965521677123622) (lf 1876163) (lf 1876163))) (node (node (lf 114909770817679) (lf 3162467) (lf 1062952877159186468) (lf 114909770817679)) (node (lf 131403384971407) (lf 927825094444171288) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 113261912113206) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 1062937482117349384) (lf 1925227) (lf 1925227))) (node (node (lf 88520954929301) (lf 13087653934) (lf 936856487249707076) (lf 88520954929301)) (node (lf 134702859460773) (lf 86869472018462) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745107) (lf 139651399532616) (lf 1745107) (lf 1745107)) (node (lf 134706416615604) (lf 846766899294666764) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 90119) (lf 8121131113) (lf 9002812825677532119052) (lf 90119)) (node (lf 1279072873654468628) (lf 954873085252239432) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1107986125593821334) (lf 837756400163045406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 13825409102) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 9002803822876323872788) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 7084369458605781860368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 92367299215400) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 116008409350164) (lf 6510321749) (lf 6510321749))) (node (node (lf 81605370723245044590043146) (lf 3350935) (lf 130854501482606) (lf 81605370723245044590043146)) (node (lf 1053937981793255562) (lf 95667712540696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 110514274869385) (lf 7527091336166825705524) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1062965522482430002) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013756563) (lf 3342703) (lf 6567833617236861780010) (lf 12013756563)) (node (lf 106114751783057) (lf 92367030124572) (lf 106114751783057) (lf 106114751783057)) (node (lf 100949364644900102929432590) (lf 918836586618650682) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906717924) (lf 882808890184990728) (lf 15906717924) (lf 15906717924)))) (node (node (node (lf 1597579) (lf 1144052310303654074) (lf 738678309348737038) (lf 1597579)) (node (lf 999887088878010510) (lf 123158389522528) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8120606761) (lf 116558836432926) (lf 8120606761) (lf 8120606761)) (node (lf 2023647) (lf 1144037459111116896) (lf 2023647) (lf 2023647))) (node (node (lf 7379454313395251101828) (lf 3473693) (lf 792723705108496420) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 109960827043856) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115489988768) (lf 12885426220) (lf 106115489988768) (lf 106115489988768)) (node (lf 1040479) (lf 127557510103144) (lf 1040479) (lf 1040479))) (node (node (lf 7600770206283894702214) (lf 3457357) (lf 846768000416923684) (lf 7600770206283894702214)) (node (lf 34637904994347) (lf 7822239225953552613400) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769480) (lf 918833288083767348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 1098994320709419076) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 3506557) (lf 1062942977796063274) (lf 117108257235077)) (node (lf 102816619602099) (lf 954868679756480540) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523155985) (lf 112163071557696) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773452463) (lf 846754804666581004) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 10000343173) (lf 8523849793) (lf 936852086116188174) (lf 10000343173)) (node (lf 1008911880453030032) (lf 83572547584016) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11585104751532957843482) (lf 92367030157352) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272277) (lf 950367282642059272) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624270987) (lf 3211559) (lf 1044926383753330726) (lf 13624270987)) (node (lf 3288670217) (lf 79173159682064) (lf 3288670217) (lf 3288670217)) (node (lf 97926681115943859833552900) (lf 7822230230848925761582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 1004417077119418404) (lf 876645) (lf 876645))) (node (node (lf 10035389073414974177288) (lf 3424599) (lf 846774597486788644) (lf 10035389073414974177288)) (node (lf 61027123585063) (lf 7600959361861928157208) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 7084387493895012302902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282196222757368004648) (lf 720657313366704136) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12282175639) (lf 13087211548) (lf 103366038896690) (lf 12282175639)) (node (lf 64324987412501) (lf 15033171996) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556937) (lf 1144019866925072448) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 801728703997820940) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 1098966279941685268) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 7600815242275805528080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565801365684) (lf 109962437656616) (lf 105565801365684) (lf 105565801365684)) (node (lf 104576584825608356753915930) (lf 116011094343692) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017453136398098436) (lf 3326257) (lf 936845490254381104) (lf 81000834017453136398098436)) (node (lf 8560081976655523119240) (lf 86871619387416) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13490512007) (lf 900815591039369262) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 116011094589482) (lf 1892547) (lf 1892547))) (node (node (lf 114908697043081) (lf 3178857) (lf 9002947946860493013028) (lf 114908697043081)) (node (lf 1071953480082866318) (lf 954846692208443416) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 130306960629957) (lf 123157516910646) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 6567779555349635563528) (lf 16040960235) (lf 16040960235))) (node (node (lf 720660063086346376) (lf 12080930868) (lf 1044949475376562256) (lf 720660063086346376)) (node (lf 1098981675319574692) (lf 6715425577628246376478) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 113263388508236) (lf 1744981) (lf 1744981)) (node (lf 134705476960436) (lf 6567788564747913576460) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 77978150488493595035746308) (lf 991337) (lf 1044938477039058956) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 112163273244748) (lf 1302559) (lf 1302559)) (node (lf 3691421737) (lf 105563719991326) (lf 3691421737) (lf 3691421737)) (node (lf 679959) (lf 1144027563506466894) (lf 679959) (lf 679959))) (node (node (lf 84122371432583) (lf 3457297) (lf 9002812830075578630164) (lf 84122371432583)) (node (lf 127005338443943) (lf 7527109330774125920272) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638307647519) (lf 819750793317302316) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820749) (lf 1071972719723921428) (lf 6241820749) (lf 6241820749))) (node (node (lf 87420906365063) (lf 3227973) (lf 936856485370658884) (lf 87420906365063)) (node (lf 26941055131661) (lf 7084360455804573614104) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 819754096549871668) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 14161510462) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190509587) (lf 3228021) (lf 9002803834970951778346) (lf 46731190509587)) (node (lf 97318457376912) (lf 11677319196) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405666967695) (lf 954865383637680186) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906668748) (lf 1071960074534895624) (lf 15906668748) (lf 15906668748)))) (node (node (node (lf 1089541) (lf 14020088513050675347548) (lf 103364831592462) (lf 1089541)) (node (lf 123705863954585) (lf 1335420) (lf 123705863954585) (lf 123705863954585)) (node (lf 8120508441) (lf 1008893186003435550) (lf 8120508441) (lf 8120508441)) (node (lf 9076798002143725928598) (lf 17046683772) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 1138699) (lf 3408159) (lf 882795697656070180) (lf 1138699)) (node (lf 3288670247) (lf 112159850332176) (lf 3288670247) (lf 3288670247)) (node (lf 12953452704) (lf 13690830892) (lf 12953452704) (lf 12953452704)) (node (lf 2089183) (lf 134154579869812) (lf 2089183) (lf 2089183))) (node (node (lf 7600842271574514024582) (lf 3440975) (lf 6567806592340562624548) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 819738703387082776) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 927840487338524724) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 1099008065611399276) (lf 16040927463) (lf 16040927463))) (node (node (lf 954846693886673028) (lf 10939924496) (lf 9002812845468741419056) (lf 954846693886673028)) (node (lf 102816619585683) (lf 105561438289948) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 927847084408291392) (lf 53331750395977) (lf 53331750395977)) (node (lf 1076488969238724782) (lf 6272559594774731063308) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 11074117765) (lf 8389599329) (lf 1098981672701820942) (lf 11074117765)) (node (lf 417827) (lf 783705503086903312) (lf 417827) (lf 417827)) (node (lf 103916399583387) (lf 98967321215016) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272217) (lf 1062965519663857672) (lf 15101272217) (lf 15101272217))) (node (node (lf 1155085) (lf 3326247) (lf 801734202898137130) (lf 1155085)) (node (lf 97318121824421) (lf 819738698689249304) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377247941) (lf 7084369475098456277038) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 1071972720797663268) (lf 942183) (lf 942183))) (node (node (lf 79724190736521) (lf 3359067) (lf 8560090981101837107236) (lf 79724190736521)) (node (lf 97318524510375) (lf 900803496411463704) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 9371783759039157452854) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196222757233557544) (lf 747685508200841224) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 12282224791) (lf 11275624488) (lf 1062947375842574386) (lf 12282224791)) (node (lf 64324987297813) (lf 1015836) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 927851482723237960) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528305913909) (lf 936836692819181580) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 846766899831537684) (lf 11208351879)) (node (lf 125905424130181) (lf 783705503087034384) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356244535) (lf 918826691282436136) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 950340894765252622) (lf 2056413) (lf 2056413))) (node (node (lf 918813498284261508) (lf 3277107) (lf 103366039699506) (lf 918813498284261508)) (node (lf 32438747504683) (lf 6641584554839210524696) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 927837188803641390) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 950373881993625642) (lf 1925283) (lf 1925283))) (node (node (lf 97317584773257) (lf 3309929) (lf 846773498109362214) (lf 97317584773257)) (node (lf 26941189365777) (lf 10201530392) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 12214829110) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 6494001586253917896712) (lf 16846282987) (lf 16846282987))) (node (node (lf 972865490711117960) (lf 100063611740214) (lf 1099005865044639848) (lf 972865490711117960)) (node (lf 1098981675319459988) (lf 810734802398773278) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632900) (lf 1008918474770874444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800691) (lf 846770197829599244) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1335429) (lf 8389615675) (lf 1062926485121646604) (lf 1335429)) (node (lf 10551960982613777399822) (lf 13826023502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362526745) (lf 109961766567966) (lf 4362526745) (lf 4362526745)) (node (lf 1777875) (lf 14228062292) (lf 1777875) (lf 1777875))) (node (node (lf 92919001325701) (lf 3277077) (lf 1071960075340202004) (lf 92919001325701)) (node (lf 127005875364007) (lf 7527136352371890192400) (lf 127005875364007) (lf 127005875364007)) (node (lf 96114251527134608856891438) (lf 819754091852234796) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6241755165) (lf 90170691674148) (lf 6241755165) (lf 6241755165))) (node (node (lf 96217938911371) (lf 3293511) (lf 1044949473497514064) (lf 96217938911371)) (node (lf 59926403964941) (lf 7822230218754297856024) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 105565196386356) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 129756533588076) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3252619) (lf 9002812842170206535722) (lf 46732801187861)) (node (lf 1466419) (lf 98964368424988) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 12483264570) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182190) (lf 8560226073697495678984) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 4630585349) (lf 140204578889967) (lf 846766899428884494) (lf 4630585349)) (node (lf 106113677861009) (lf 13087244408) (lf 106113677861009) (lf 106113677861009)) (node (lf 11511308763640348606488) (lf 86869741076510) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 8120901717) (lf 116009215262728) (lf 8120901717) (lf 8120901717))) (node (node (lf 5033271307) (lf 3522847) (lf 1071946882005975076) (lf 5033271307)) (node (lf 7046766631) (lf 927820696129224720) (lf 7046766631) (lf 7046766631)) (node (lf 1614019) (lf 13825065004) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 1004399484933111844) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 44531361898509) (lf 3244369) (lf 9002776810074652622884) (lf 44531361898509)) (node (lf 61026184060943) (lf 837753101896597528) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634004080183119200394) (lf 954862085371232308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 846753704886501384) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087250813060) (lf 107212584484888) (lf 1044938479454978096) (lf 954862087250813060)) (node (lf 8929061900174174208146) (lf 13690830876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12396644407632502292552) (lf 954868682440998976) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 7674512144379207122956) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 765699907515662356) (lf 13221798021)) (node (lf 1466531) (lf 9663905808) (lf 1466531) (lf 1466531)) (node (lf 846779546229620890) (lf 100066832859176) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1007709) (lf 950340894631034892) (lf 1007709) (lf 1007709))) (node (node (lf 24740957921293) (lf 3260715) (lf 936842191719497770) (lf 24740957921293)) (node (lf 128104984289447) (lf 918817891967795224) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 837765196256067630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 950357389050527782) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 88520417992841) (lf 3375457) (lf 103365099372580) (lf 88520417992841)) (node (lf 131403519221927) (lf 918817895189413912) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 9371810780636921724982) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108541542568) (lf 103364831543304) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1677910025) (lf 1335340) (lf 127555966140478) (lf 1677910025)) (node (lf 99517816152213) (lf 92369580261406) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 123158724870216) (lf 1728595) (lf 1728595)) (node (lf 112434676543674628493180980) (lf 1098966279404814348) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 7305658333200028598407) (lf 3326217) (lf 6494019607249497178132) (lf 7305658333200028598407)) (node (lf 1026913085091496068) (lf 9664036880) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211759) (lf 116559507521576) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728715) (lf 116011094360078) (lf 1728715) (lf 1728715))) (node (node (lf 112159850864772) (lf 3211577) (lf 1044932980823097394) (lf 112159850864772)) (node (lf 90068884532267570048622626) (lf 756688308335345688) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535120437257) (lf 1008901982096457774) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 1098994318964588586) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674566190327676371080) (lf 3244397) (lf 936852087726800934) (lf 7674566190327676371080)) (node (lf 35737416605713) (lf 1143997876692516888) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 1144014369366966326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 846770197561163784) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671579283) (lf 13087752250) (lf 10671579283) (lf 10671579283)) (node (lf 7986405427) (lf 7084369466302363254814) (lf 7986405427) (lf 7986405427)) (node (lf 134704738771093) (lf 139651667968076) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 6567833600744187363340) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90117) (lf 8121147497) (lf 846774595876175884) (lf 90117)) (node (lf 837756402512576650) (lf 12886237248) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100617260679318) (lf 7084387480700872769566) (lf 100617260679318) (lf 100617260679318)) (node (lf 8117540287063797563540) (lf 954876378753957966) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 40134926082057) (lf 3162383) (lf 6567833605142233874452) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 98965710602256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956063) (lf 11275272232) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 950352989795991572) (lf 2056347) (lf 2056347))) (node (node (lf 43433863667727) (lf 3162431) (lf 114361827065936) (lf 43433863667727)) (node (lf 129205167055019) (lf 83570937135128) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135164195684672269221896) (lf 95665834098734) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 116011094655026) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3211631) (lf 8560226090190170095654) (lf 10134659219)) (node (lf 11215908654132681310224) (lf 810740295393411100) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100949364644900102929465414) (lf 900822188109135930) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590572) (lf 846774595607740424) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 1597575) (lf 17114816699) (lf 9003074034455920082956) (lf 1597575)) (node (lf 8191075032088930599054) (lf 15033720928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362510361) (lf 113260301500446) (lf 4362510361) (lf 4362510361)) (node (lf 2023635) (lf 15033401440) (lf 2023635) (lf 2023635))) (node (node (lf 110512261243017) (lf 3375389) (lf 9003074038853966594068) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 9371810759746200797200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592305) (lf 12214255660) (lf 4362592305) (lf 4362592305)) (node (lf 123160135106764) (lf 14161510560) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 113811198697607) (lf 3375437) (lf 1099009161700474990) (lf 113811198697607)) (node (lf 11068532859376786292748) (lf 7084369463003828371480) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7969930299079227113608) (lf 900818889842688052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 1044951125180874820) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 3391869) (lf 1062952877561839658) (lf 117108257235091)) (node (lf 92487031319406406334308386) (lf 12482723868) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1712209) (lf 109964048269376) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 6124958620587021942796) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630683653) (lf 1148555360443678942) (lf 7674647253467540111374) (lf 4630683653)) (node (lf 1008894837821472912) (lf 7526956208386795044880) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11584834533905444192282) (lf 819747494782402600) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8120901705) (lf 116011094310920) (lf 8120901705) (lf 8120901705))) (node (node (lf 13624254603) (lf 3309861) (lf 103365234393126) (lf 13624254603)) (node (lf 2751766537) (lf 9664659472) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115943860034904130) (lf 1015852) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714698912) (lf 116009483092004) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 44531361882121) (lf 3473749) (lf 8560081973902582349860) (lf 44531361882121)) (node (lf 61027123585067) (lf 864774699660869656) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388872717) (lf 139650057355316) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 7231763262812585050120) (lf 1908841) (lf 1908841))) (node (node (lf 10268893331) (lf 107214597963804) (lf 9002947953457562779696) (lf 10268893331)) (node (lf 7852171315) (lf 113257751363612) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573321) (lf 12885917760) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846348531) (lf 747685508469276684) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 936836693356052500) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 711647914283483152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126002723126591642) (lf 105564391079976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007691) (lf 950352989259120652) (lf 1007691) (lf 1007691))) (node (node (lf 81000833945388945089052676) (lf 3211569) (lf 801737501433020464) (lf 81000833945388945089052676)) (node (lf 128104984289417) (lf 7084261376612771282968) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217785703672605851654) (lf 864786794288775214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 1098994318696153126) (lf 1876131) (lf 1876131))) (node (node (lf 114910844559503) (lf 3195235) (lf 1071960076413943844) (lf 114910844559503)) (node (lf 131403384938639) (lf 8265096191712208519192) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960662733) (lf 927841587118587958) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 1098966279136378888) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122774184073) (lf 864790095440904244) (lf 1044942878306795588) (lf 84122774184073)) (node (lf 134702859460757) (lf 7084333437505344225310) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728707) (lf 109959485259848) (lf 1728707) (lf 1728707)) (node (lf 134706416484532) (lf 738667308863750156) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 155655) (lf 991349) (lf 103363488759820) (lf 155655)) (node (lf 1279072873654468620) (lf 13423370312) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 135252212498582) (lf 837756400431480862) (lf 135252212498582) (lf 135252212498582)) (node (lf 729159) (lf 13825441870) (lf 729159) (lf 729159))) (node (node (lf 79791760605869319544422404) (lf 3326223) (lf 846774596413046804) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 100065222246416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 1144006672785539112) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 950367283447365652) (lf 6510321741) (lf 6510321741))) (node (node (lf 81605370723245044590043142) (lf 3547567) (lf 134153036365940) (lf 81605370723245044590043142)) (node (lf 1053944578863022218) (lf 783709906099617816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035271) (lf 7600878312461798129716) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 1062972119552196658) (lf 7852564549) (lf 7852564549))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 846773498377797674) (lf 7748434236364146507923)) (node (lf 106114751733905) (lf 102258474057756) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405666967755) (lf 113262180548666) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307833233612) (lf 936852085713534984) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 1335443) (lf 8389615725) (lf 747685508603494414) (lf 1335443)) (node (lf 999886538786652302) (lf 123158389555296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8120606745) (lf 954849990474891294) (lf 8120606745) (lf 8120606745)) (node (lf 2023623) (lf 1144037459111149664) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793297612932) (lf 3490077) (lf 801730904363253796) (lf 7379454317793297612932)) (node (lf 2751782949) (lf 900799098364952592) (lf 2751782949) (lf 2751782949)) (node (lf 12953551024) (lf 1144019866924613676) (lf 12953551024) (lf 12953551024)) (node (lf 778271) (lf 129756533358700) (lf 778271) (lf 778271))) (node (node (lf 7600842263877932630150) (lf 3490125) (lf 8560036937906308562980) (lf 7600842263877932630150)) (node (lf 26941189349391) (lf 8264961083723387158552) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443753096) (lf 918833288352202804) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 1062977069569114216) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136316053) (lf 3539325) (lf 9003074050948594499626) (lf 117110136316053)) (node (lf 100617462112403) (lf 1008911876090232860) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412361) (lf 918839885421969472) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773255855) (lf 7674485122781442850828) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 11074084997) (lf 8523817057) (lf 1044938477173276686) (lf 11074084997)) (node (lf 303139) (lf 684626316250775568) (lf 303139) (lf 303139)) (node (lf 103916399648939) (lf 7600842277067709333544) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368585) (lf 950373879711924232) (lf 14564368585) (lf 14564368585))) (node (node (lf 11476885643) (lf 3227943) (lf 1062940782262845478) (lf 11476885643)) (node (lf 7046832169) (lf 1143993478646005776) (lf 7046832169) (lf 7046832169)) (node (lf 117111747322053) (lf 98967723868206) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 1044951123033391140) (lf 942181) (lf 942181))) (node (node (lf 10035389090457605750796) (lf 3473751) (lf 801730897786585124) (lf 10035389090457605750796)) (node (lf 61026049777679) (lf 7822320290746845429784) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 102266795671606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 846758102933078024) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671546515) (lf 10940039198) (lf 936852088532107314) (lf 10671546515)) (node (lf 3557072917) (lf 123153356161052) (lf 3557072917) (lf 3557072917)) (node (lf 114912724066449) (lf 112163608428616) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 103364831576076) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 6272631656766815633428) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 7822176171160722800656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12886450362) (lf 900812292504485928) (lf 12886450362) (lf 12886450362)) (node (lf 1827037) (lf 950367282910494732) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787531) (lf 3162419) (lf 1044931881311469616) (lf 112709673787531)) (node (lf 1044928033423917192) (lf 711652312061558808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503843527) (lf 900815591307804718) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 122608164356138) (lf 1892515) (lf 1892515))) (node (node (lf 97317584773261) (lf 3211625) (lf 9003056033251550101540) (lf 97317584773261)) (node (lf 1071953480082833550) (lf 123155503644696) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121509793800333) (lf 1008906380142968886) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 846766899026231304) (lf 16846266603) (lf 16846266603))) (node (node (lf 972865490711134356) (lf 107214464319540) (lf 1062963873886077008) (lf 972865490711134356)) (node (lf 1098981675319574676) (lf 7527082316872943042590) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48933972254741) (lf 116561923440716) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 846767998806310924) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1106053) (lf 991321) (lf 1062952875548573708) (lf 1106053)) (node (lf 34636696870927) (lf 112163273277516) (lf 34636696870927) (lf 34636696870927)) (node (lf 3691421721) (lf 864777997927317534) (lf 3691421721) (lf 3691421721)) (node (lf 778263) (lf 123159530176596) (lf 778263) (lf 778263))) (node (node (lf 92919001325703) (lf 3358995) (lf 103364025630740) (lf 92919001325703)) (node (lf 100616656707719) (lf 102264245534736) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216672815) (lf 864786790262095916) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369941) (lf 1098994317488193556) (lf 8389369941) (lf 8389369941))) (node (node (lf 96217938927759) (lf 3260741) (lf 1044942876427747396) (lf 96217938927759)) (node (lf 59926672416811) (lf 7379508360984463310872) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 102266661453876) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 116011631607876) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 3277173) (lf 846774597889441834) (lf 29139004497941)) (node (lf 105564995960976) (lf 95665565057052) (lf 105564995960976) (lf 105564995960976)) (node (lf 113813078204559) (lf 123157785346106) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1098981672299167752) (lf 1957999) (lf 1957999)))) (node (node (node (lf 872488965) (lf 2089087) (lf 882793497424855054) (lf 872488965)) (node (lf 106113677910161) (lf 1597564) (lf 106113677910161) (lf 106113677910161)) (node (lf 11511056562061215858712) (lf 10604183582) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1777753) (lf 139646433460344) (lf 1777753) (lf 1777753))) (node (node (lf 1006739467) (lf 3440927) (lf 936838893184614436) (lf 1006739467)) (node (lf 26940786663433) (lf 918813496874467344) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115489988768) (lf 112158239719468) (lf 106115489988768) (lf 106115489988768)) (node (lf 1826975) (lf 950350791846445092) (lf 1826975) (lf 1826975))) (node (node (lf 1187857) (lf 3457359) (lf 846770199440212004) (lf 1187857)) (node (lf 61026184060967) (lf 9371765728147973521432) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 8265096207105371308084) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1099009165123027054) (lf 16577798375) (lf 16577798375))) (node (node (lf 954862087250813074) (lf 9664225296) (lf 103365904678960) (lf 954862087250813074)) (node (lf 6863008549520194945170) (lf 1144019866924613660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 927847084676726848) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712696787118) (lf 6493920523659648335884) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 13221601413) (lf 8389599297) (lf 1098956382189109262) (lf 13221601413)) (node (lf 1351843) (lf 837748699420655632) (lf 1351843) (lf 1351843)) (node (lf 138001394393259) (lf 810740300225347624) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 1071972718918615048) (lf 14564270233) (lf 14564270233))) (node (node (lf 24740957888523) (lf 3162411) (lf 103365502828586) (lf 24740957888523)) (node (lf 92919941079177) (lf 837753097467166744) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 100067235512366) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 1098994318561935396) (lf 843843) (lf 843843))) (node (node (lf 88520417992845) (lf 3391835) (lf 8707664933691781955620) (lf 88520417992845)) (node (lf 97318524510351) (lf 900803496679899160) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 105565330604086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 765699906710355976) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282159239) (lf 92369916461096) (lf 9003074055346641010738) (lf 12282159239)) (node (lf 103915996995749) (lf 17046683676) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322190992) (lf 116561655005256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 68727329169461) (lf 1044923083876270092) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 7674584206371291693076) (lf 13355835527)) (node (lf 125906229436549) (lf 810727101253910544) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356244527) (lf 113260972589096) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810587) (lf 950349690858405902) (lf 1810587) (lf 1810587))) (node (node (lf 918813498284261508) (lf 3309875) (lf 97867272798258) (lf 918813498284261508)) (node (lf 25841543503883) (lf 7379454317788934766616) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729259987013) (lf 116559910174766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 1044951123436044330) (lf 1990851) (lf 1990851))) (node (node (lf 114909770817673) (lf 3342697) (lf 8560081975002093977638) (lf 114909770817673)) (node (lf 35737416622097) (lf 10201563160) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117504253868195217548) (lf 139650191573046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 846767998537875464) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080612379) (lf 107214598537270) (lf 1071986466303623276) (lf 2080612379)) (node (lf 1499191) (lf 810734802667208734) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1008918475039309900) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896951) (lf 765688906628022284) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1597573) (lf 8523833403) (lf 8707745985290935238668) (lf 1597573)) (node (lf 10551960982613777367054) (lf 113260637388878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8120705079) (lf 900806794946347038) (lf 8120705079) (lf 8120705079)) (node (lf 1777863) (lf 14228095060) (lf 1777863) (lf 1777863))) (node (node (lf 110512261111941) (lf 3293461) (lf 1098981673104474132) (lf 110512261111941)) (node (lf 127005875298439) (lf 7600923328666862616592) (lf 127005875298439) (lf 127005875298439)) (node (lf 96114251527134608588390430) (lf 864790088797028396) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8389369885) (lf 122606553661476) (lf 8389369885) (lf 8389369885))) (node (node (lf 113810124955787) (lf 3375433) (lf 1098992669026058320) (lf 113810124955787)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013001) (lf 864790092555223092) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676933) (lf 129757338894444) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 103365502025770) (lf 83418980840614172431630340)) (node (lf 32439284441139) (lf 1144013269854748700) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 139650460008506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503516619794991923246) (lf 8707800026287440527368) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1409392645) (lf 1148555360443678942) (lf 846767998940528654) (lf 1409392645)) (node (lf 123705863905425) (lf 684626310076760080) (lf 123705863905425) (lf 123705863905425)) (node (lf 11511308769138040963096) (lf 1144001175227400222) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 5973385241) (lf 950349690455752712) (lf 5973385241) (lf 5973385241))) (node (node (lf 2885804043) (lf 3178789) (lf 1098968479770247204) (lf 2885804043)) (node (lf 57727112241161) (lf 927820696397660176) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 14227767340) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 950357388916310052) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 26939175854089) (lf 3293521) (lf 6567833613938326896676) (lf 26939175854089)) (node (lf 34637770743847) (lf 7527136356769936703512) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 123157382692916) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 7674476113383164837896) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 900827138058944536) (lf 1062952877964492848) (lf 1237015)) (node (lf 8929061901273685835922) (lf 112158239719452) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396576851988690042896) (lf 123158187999296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679219) (lf 8559955859918876213260) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 792721505279934484) (lf 7231862348606289805445)) (node (lf 1351717) (lf 79172890492944) (lf 1351717) (lf 1351717)) (node (lf 1126003273486450858) (lf 819747499211669544) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 761883) (lf 116009215295500) (lf 761883) (lf 761883))) (node (node (lf 42333143965709) (lf 3309867) (lf 1044928582776586282) (lf 42333143965709)) (node (lf 128104447402121) (lf 927825091356753944) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 7600923345159537033262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 116011094556710) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015049) (lf 3408225) (lf 882808892064038948) (lf 97316511015049)) (node (lf 131403519221903) (lf 9371864807339775852568) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 7527172402059630149686) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 882793497022201864) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1677893641) (lf 1597484) (lf 129754989428798) (lf 1677893641)) (node (lf 134702322573477) (lf 783713199668428830) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 1008916275747618888) (lf 696403) (lf 696403)) (node (lf 134706483601589) (lf 6272631652368769122316) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1122313) (lf 3178765) (lf 6567806583544469602324) (lf 1122313)) (node (lf 8412526037914533249156) (lf 79172890624016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356211743) (lf 954855488033030184) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 1062965520066510862) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 3277113) (lf 1062947379332612146) (lf 1171471)) (node (lf 90068884478223274941366282) (lf 756688308603781144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1008901982364893230) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 1004400585250062384) (lf 1876069) (lf 1876069))) (node (node (lf 7674638247921714299016) (lf 3260781) (lf 1044938478783889446) (lf 7674638247921714299016)) (node (lf 35737416572945) (lf 1143997876692549656) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898083468) (lf 105565599039546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 7674611221371986198536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671579275) (lf 107214866972730) (lf 10671579275) (lf 10671579275)) (node (lf 4228309031) (lf 7527091324072197799966) (lf 4228309031) (lf 4228309031)) (node (lf 134705007206597) (lf 112158508515404) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783927) (lf 846773496364531724) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 155653) (lf 991351) (lf 8560090967907697573900) (lf 155653)) (node (lf 1279038238836817932) (lf 13087801408) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 135252212596902) (lf 7822257243650597011486) (lf 135252212596902) (lf 135252212596902)) (node (lf 9003002018649834406036) (lf 954876379022393422) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 846773496901402644) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553314) (lf 810727105817378832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148527) (lf 11275305000) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956932425629850) (lf 950356288330924052) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81604190059559036492267526) (lf 3211583) (lf 127555966599272) (lf 81604190059559036492267526)) (node (lf 837765199679471754) (lf 6715398552731947221016) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99135754527527676485877768) (lf 7084369478396991160372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 950367285460631602) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403094675) (lf 3244399) (lf 8707800042780114944038) (lf 10403094675)) (node (lf 106114751783081) (lf 819747494782369820) (lf 106114751783081) (lf 106114751783081)) (node (lf 100948774286038799349235726) (lf 900822188377571386) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 7674647250169005228040) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1204363) (lf 16846315707) (lf 720657313769357326) (lf 1204363)) (node (lf 999887088878043286) (lf 15033983072) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8120705077) (lf 927828392710619166) (lf 8120705077) (lf 8120705077)) (node (lf 1728663) (lf 139653010145376) (lf 1728663) (lf 1728663))) (node (node (lf 6198790635083801870468) (lf 3391773) (lf 747687708834709540) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 7527172381168909221904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 532529) (lf 918836583665713196) (lf 532529) (lf 532529)) (node (lf 794719) (lf 116011631378500) (lf 794719) (lf 794719))) (node (node (lf 113811198828687) (lf 3391821) (lf 6494001601647080685604) (lf 113811198828687)) (node (lf 1433647) (lf 7379517368183718068248) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 9371846808334429126708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 1062965523690389572) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136283283) (lf 3416479) (lf 1071960076816597034) (lf 117110136283283)) (node (lf 92487031301390908245950482) (lf 102262634922012) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 900825486644019264) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407411798191) (lf 6272532573176966791180) (lf 131407411798191) (lf 131407411798191)))) (node (node (node (lf 4630814725) (lf 8523849849) (lf 103363622977550) (lf 4630814725)) (node (lf 1008911880453079192) (lf 7600743184681767469072) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11585104751532957909034) (lf 864783491727196200) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5973286937) (lf 103363220594696) (lf 5973286937) (lf 5973286937))) (node (node (lf 10403045515) (lf 3326245) (lf 882796797167697958) (lf 10403045515)) (node (lf 7046766629) (lf 9664692240) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 17046683692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 950367284521107492) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 44533509398541) (lf 3539285) (lf 8707655926492527198244) (lf 44533509398541)) (node (lf 61026049810447) (lf 9371810764144247308312) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 98964368982068) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500509225) (lf 7674485120582419595272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671562903) (lf 1335324) (lf 9003056039848619868208) (lf 10671562903)) (node (lf 29140480991253) (lf 14227767324) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858284177) (lf 139650862661696) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880243) (lf 765699906978791436) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764803079) (lf 3260675) (lf 1044923084413141012) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 9371657637358869921808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557187765) (lf 864783495485456424) (lf 106115557187765) (lf 106115557187765)) (node (lf 614427) (lf 950356287794053132) (lf 614427) (lf 614427))) (node (node (lf 81000834017446539126980612) (lf 3244337) (lf 103365905481776) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 7526983234382605828120) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893181639) (lf 7527172397661583638574) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 950356289807319082) (lf 1925351) (lf 1925351))) (node (node (lf 88520417976457) (lf 3309923) (lf 1098981674178215972) (lf 88520417976457)) (node (lf 792729753094504590) (lf 116558433779736) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 121510062301325) (lf 116560447045686) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742763) (lf 6125057697579801018376) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520954912905) (lf 900827139937992756) (lf 1062957276816310340) (lf 88520954912905)) (node (lf 134702322458773) (lf 95668115193886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 1144024264971583560) (lf 1990867) (lf 1990867)) (node (lf 1103514964915290292) (lf 8707601870102859120652) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 155659) (lf 8121131113) (lf 882808890453426188) (lf 155659)) (node (lf 10478164980977407000588) (lf 109964250021960) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1107986125593821334) (lf 9371783745845017919518) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729111) (lf 139651802185806) (lf 729111) (lf 729111))) (node (node (lf 79791760605869320014209030) (lf 3375377) (lf 7674647256766074994708) (lf 79791760605869320014209030)) (node (lf 100617059377319) (lf 819734305072136208) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705583) (lf 1144006672785571880) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402717) (lf 1044951121959649300) (lf 8389402717) (lf 8389402717))) (node (node (lf 87420906365067) (lf 3178821) (lf 107762877497406) (lf 87420906365067)) (node (lf 8633913991695749628042) (lf 783709906368053272) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614601) (lf 100067638165556) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 1098994319501459506) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220629) (lf 3178869) (lf 792726997066711082) (lf 1220629)) (node (lf 864788446912512144) (lf 116553870049308) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 131405666967751) (lf 927843786141843514) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906717900) (lf 1044938476770623496) (lf 15906717900) (lf 15906717900)))) (node (node (node (lf 1597587) (lf 8389566573) (lf 765699907113009166) (lf 1597587)) (node (lf 88521357598865) (lf 1335416) (lf 88521357598865) (lf 88521357598865)) (node (lf 8120705065) (lf 954849990743326750) (lf 8120705065) (lf 8120705065)) (node (lf 1630359) (lf 1015928) (lf 1630359) (lf 1630359))) (node (node (lf 7379454317793767399558) (lf 3522845) (lf 103365100175396) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 900799098633388048) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953551008) (lf 13422362668) (lf 12953551008) (lf 12953551008)) (node (lf 1843423) (lf 129757338665068) (lf 1843423) (lf 1843423))) (node (node (lf 7600842271574581174410) (lf 3359055) (lf 8707610890496253411364) (lf 7600842271574581174410)) (node (lf 61026184060971) (lf 100065759117336) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663051) (lf 9371864822732938641460) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1099005866588143720) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283269) (lf 3383707) (lf 7674647272159237783600) (lf 117110136283269)) (node (lf 102816485367955) (lf 12885426204) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523123217) (lf 9371864829330008408128) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144045712696983758) (lf 720657313635139596) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 13221568645) (lf 8523817025) (lf 1062952875682791438) (lf 13221568645)) (node (lf 319523) (lf 684626316519211024) (lf 319523) (lf 319523)) (node (lf 103916399648923) (lf 95668786282536) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 1004417075240370184) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624500363) (lf 3260711) (lf 1098969579281874982) (lf 13624500363)) (node (lf 57727649128457) (lf 1143993478646038544) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 810743598491795502) (lf 125908377215173) (lf 125908377215173)) (node (lf 827459) (lf 1062965521542905892) (lf 827459) (lf 827459))) (node (node (lf 10035389090457605750792) (lf 3490135) (lf 7231925407792333471780) (lf 10035389090457605750792)) (node (lf 61027123585039) (lf 8265042148516679974936) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827885064449117683724) (lf 837769594302578742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751456828358694338600) (lf 7674512142180183867400) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282159251) (lf 13087522846) (lf 1062952878098710578) (lf 12282159251)) (node (lf 7852171301) (lf 123153624596508) (lf 7852171301) (lf 7852171301)) (node (lf 123709085556881) (lf 113263120072776) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727597867093) (lf 87970325970956) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 6493992585651732906004) (lf 11208302727)) (node (lf 99517145063557) (lf 92368640737296) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685099188) (lf 112161460944936) (lf 12685099188) (lf 12685099188)) (node (lf 1810643) (lf 1044951121422778380) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787525) (lf 3195187) (lf 1062946279820984368) (lf 112709673787525)) (node (lf 1044931881915957384) (lf 711652312329994264) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893165191) (lf 112161863598126) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 116009885745194) (lf 1990891) (lf 1990891))) (node (node (lf 114909770817677) (lf 3228009) (lf 9003074047650059616292) (lf 114909770817677)) (node (lf 1071952929991475342) (lf 1008889887468552216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 1008906380411404342) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 7674584199774221926408) (lf 15906726091) (lf 15906726091))) (node (node (lf 972861642219094152) (lf 12215148598) (lf 1062977068025610344) (lf 972861642219094152)) (node (lf 1098977826827436180) (lf 7822230222052832739358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327672045637) (lf 954875279242330188) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523817079) (lf 6494019602851450667020) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1138821) (lf 2056315) (lf 1071960074803331084) (lf 1138821)) (node (lf 10551960965571011592206) (lf 1144026468625399884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8120623157) (lf 864777998195752990) (lf 8120623157) (lf 8120623157)) (node (lf 581655) (lf 1008922872817385556) (lf 581655) (lf 581655))) (node (node (lf 110512261111943) (lf 3178773) (lf 1044938477575929876) (lf 110512261111943)) (node (lf 127005875314855) (lf 837748703581650960) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672799) (lf 927837185984806956) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820701) (lf 90170691575844) (lf 6241820701) (lf 6241820701))) (node (node (lf 113810124972175) (lf 3293509) (lf 1062957274937262148) (lf 113810124972175)) (node (lf 24741897609229) (lf 7527082313574408159256) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 837768494790950964) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 127557510332520) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190542357) (lf 3309941) (lf 801734196321468458) (lf 46731190542357)) (node (lf 864788446912512144) (lf 12080021532) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 131405532717199) (lf 1008908579434659898) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 936823494652968968) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 1409359877) (lf 8523833455) (lf 1098966279539032078) (lf 1409359877)) (node (lf 123705863954577) (lf 17047249022) (lf 123705863954577) (lf 123705863954577)) (node (lf 11511308769138041061416) (lf 10604216350) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 6510288981) (lf 116009886015530) (lf 6510288981) (lf 6510288981))) (node (node (lf 1812045835) (lf 3473695) (lf 1044925284241702948) (lf 1812045835)) (node (lf 57727649128487) (lf 9371864802941729341456) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 112158508154924) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 950352990869733412) (lf 1843297) (lf 1843297))) (node (node (lf 9346855575561) (lf 3539279) (lf 765702100767555620) (lf 9346855575561)) (node (lf 34637904994319) (lf 102264782405656) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980235) (lf 116560312827956) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 720652915320127496) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230218758660702340) (lf 13087408144) (lf 882808892869345328) (lf 7822230218758660702340)) (node (lf 8929061901273753084066) (lf 13422362652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395921) (lf 116561118134336) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712428351662) (lf 6567707499954620760076) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 11074183301) (lf 8389402689) (lf 738678309751390228) (lf 11074183301)) (node (lf 1368227) (lf 864770297587531792) (lf 1368227) (lf 1368227)) (node (lf 102816351084699) (lf 7527091329569755938856) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627771322520) (lf 1098994316682887176) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 42333143932939) (lf 3195179) (lf 93469226287146) (lf 42333143932939)) (node (lf 128104447402149) (lf 864774695634042904) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 819750797746552878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 1099000915631702052) (lf 942187) (lf 942187))) (node (node (lf 97316511015053) (lf 3539291) (lf 8781451909986754379812) (lf 97316511015053)) (node (lf 131403519221931) (lf 112160387203096) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323595) (lf 864791192066850870) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108474212521) (lf 792721504474628104) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 92369916493864) (lf 107764756545598) (lf 1253401)) (node (lf 103915996995733) (lf 8322482204) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008921229322158224) (lf 954873080219074632) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 112434676557187077582389300) (lf 1062937482385784844) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 8707601874500905631764) (lf 11208417415)) (node (lf 810740302977712260) (lf 837748699420786704) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 35738356244511) (lf 927833890537193512) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827027) (lf 1004392886386851854) (lf 1827027) (lf 1827027))) (node (node (lf 112159850864778) (lf 3326259) (lf 882803394237464626) (lf 112159850864778)) (node (lf 32438613270539) (lf 7822176175558769311768) (lf 32438613270539) (lf 32438613270539)) (node (lf 40136939708425) (lf 954858786567913518) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1062965521945559082) (lf 1990819) (lf 1990819))) (node (node (lf 114910844559497) (lf 3178861) (lf 103365233590310) (lf 114910844559497)) (node (lf 35737416605737) (lf 139648178307096) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707800064226900869260) (lf 100063880609846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 7674593206973476683784) (lf 16040943787) (lf 16040943787))) (node (node (lf 3959660571) (lf 878307492936286266) (lf 1099008064067895404) (lf 3959660571)) (node (lf 4228309043) (lf 9371756724247253647390) (lf 4228309043) (lf 4228309043)) (node (lf 102762974726248130400632852) (lf 13691191372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783987) (lf 8707628891700623392780) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1138823) (lf 8255332411) (lf 8707800028486463782924) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 14228676692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8120623145) (lf 900806795214782494) (lf 8120623145) (lf 8120623145)) (node (lf 2023641) (lf 139652204838996) (lf 2023641) (lf 2023641))) (node (node (lf 92919001391241) (lf 3326229) (lf 1098959680723992596) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 105562780467216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 918833285130780716) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 116009618112550) (lf 15101305045) (lf 15101305045))) (node (node (lf 113811198697611) (lf 3408201) (lf 1062977066146562152) (lf 113811198697611)) (node (lf 59926672416805) (lf 98966247473176) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 864790092823658548) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 130856045215854) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 882808892466692138) (lf 83418980840616371454885892)) (node (lf 32439150206995) (lf 12214255644) (lf 32439150206995) (lf 32439150206995)) (node (lf 8781650092566125297806) (lf 102262903865402) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584176538449985582) (lf 8781587002582412951560) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 2483134469) (lf 140204511772894) (lf 7674593210272011567118) (lf 2483134469)) (node (lf 123708011454617) (lf 684626311150501904) (lf 123708011454617) (lf 123708011454617)) (node (lf 11511308769137906745368) (lf 1144001175227432990) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 6510288969) (lf 950352988990685192) (lf 6510288969) (lf 6510288969))) (node (node (lf 9597722763) (lf 3195173) (lf 765703206855852070) (lf 9597722763)) (node (lf 3288670245) (lf 116557896908816) (lf 3288670245) (lf 3288670245)) (node (lf 1663171) (lf 116556286296108) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 1004400584444756004) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361898505) (lf 3375445) (lf 846773497975144484) (lf 44531361898505)) (node (lf 25841409253391) (lf 7822284261949826400280) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 1008905280631341108) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 5460875831733246869512) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080579607) (lf 10939990040) (lf 1071960077219250224) (lf 2080579607)) (node (lf 1482805) (lf 112158508154908) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 1008911877701107776) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577896691) (lf 8707529812508821061644) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1105927) (lf 3195139) (lf 801728704534691860) (lf 1105927)) (node (lf 29140078370853) (lf 7084261372214724771856) (lf 29140078370853) (lf 29140078370853)) (node (lf 1126003273486450842) (lf 102265856147496) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778267) (lf 950349690724188172) (lf 778267) (lf 778267))) (node (node (lf 42334217707533) (lf 3457325) (lf 1062942981286101034) (lf 42334217707533)) (node (lf 97318121808009) (lf 10200776728) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 8265006131814288850990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 116009617309734) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059465) (lf 3473761) (lf 936852087592583204) (lf 114908697059465)) (node (lf 96218744414351) (lf 113259898847256) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 109963377180726) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541313192) (lf 936836692550746120) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5972893717) (lf 8053612588) (lf 130854501072958) (lf 5972893717)) (node (lf 134702322573461) (lf 918821190502809630) (lf 134702322573461) (lf 134702322573461)) (node (lf 942163) (lf 13422755912) (lf 942163) (lf 942163)) (node (lf 134705544077493) (lf 6493992581253686394892) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 22541666230281) (lf 3195149) (lf 846770198366470164) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 7084333429808762830864) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 69823350956087) (lf 9371900844932887904296) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 116009215361044) (lf 1728667) (lf 1728667))) (node (node (lf 25840603766799) (lf 3359035) (lf 1098976176351641650) (lf 25840603766799)) (node (lf 90068884532266470469812234) (lf 819738698689380376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 11677925422) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 116011094638640) (lf 7315726437) (lf 7315726437))) (node (node (lf 1204243) (lf 3309933) (lf 1062952877293404198) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 10603446300) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1695823) (lf 864793391358541882) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 846773496096096264) (lf 1941613) (lf 1941613))) (node (node (lf 12550660251) (lf 1144021520219095098) (lf 12550660251) (lf 12550660251)) (node (lf 34638307680295) (lf 100066161770526) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 1144026463994839116) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 792710504392294412) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 286725) (lf 8121147497) (lf 8707664920497642422284) (lf 286725)) (node (lf 10478164980977407000588) (lf 107215269625920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135252212596886) (lf 102265185058846) (lf 135252212596886) (lf 135252212596886)) (node (lf 9002984002601856041108) (lf 123159127523406) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 8707655917696434176020) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 810727106085814288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 139649252048936) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 116011094409236) (lf 1810525) (lf 1810525))) (node (node (lf 81605370723237347941498886) (lf 3277119) (lf 129754989854828) (lf 81605370723237347941498886)) (node (lf 1053944579064422562) (lf 8264925054926368129048) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485861384) (lf 7379517383576880857140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 1044951123972915250) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3285391) (lf 9002947947960004640806) (lf 12013707411)) (node (lf 97318524493969) (lf 11274616860) (lf 97318524493969) (lf 97318524493969)) (node (lf 100949364644900102929465358) (lf 112162668904506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233612) (lf 103363220324360) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 1335435) (lf 16846250171) (lf 9002677718788222386190) (lf 1335435)) (node (lf 999887088878043278) (lf 123156242038880) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 3557105689) (lf 8265096195010743402526) (lf 3557105689) (lf 3557105689)) (node (lf 1827015) (lf 123153624793184) (lf 1827015) (lf 1827015))) (node (node (lf 7379382255801213173892) (lf 3440925) (lf 765702107344224292) (lf 7379382255801213173892)) (node (lf 1384489) (lf 7822320286348798918672) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 12482723884) (lf 106115557105825) (lf 106115557105825)) (node (lf 778319) (lf 116012436684880) (lf 778319) (lf 778319))) (node (node (lf 6420178585566483398790) (lf 3440973) (lf 6567788577942053109796) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 7527091320773662916632) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262138234951729288) (lf 112162266251316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 1071972722945146948) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3441021) (lf 1098981674580869162) (lf 99516071190661)) (node (lf 92487031319405306755432466) (lf 918839882200645660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412365) (lf 900825486912454720) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 6567680478356856487948) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 9463472261) (lf 8523849825) (lf 882808890587643918) (lf 9463472261)) (node (lf 1008911880453079184) (lf 7822104113566684741648) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11585104751532957909018) (lf 11274649640) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120901657) (lf 122608164077576) (lf 8120901657) (lf 8120901657))) (node (node (lf 11476787339) (lf 3162407) (lf 936839992696242214) (lf 11476787339)) (node (lf 57727112224777) (lf 139647641436176) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 6715425586424339398702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 950373881590972452) (lf 843877) (lf 843877))) (node (node (lf 44533509398537) (lf 3359063) (lf 9002803831672416895012) (lf 44533509398537)) (node (lf 34637770711055) (lf 7527172385566955733016) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 1144013269855338548) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196222757368004680) (lf 9002650693891923230728) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268893319) (lf 1597468) (lf 9003074054247129382960) (lf 10268893319)) (node (lf 64324987412517) (lf 116556286296092) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573265) (lf 105561438748736) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 792721504743063564) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 1062937482922655764) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 6641584550441164013584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565801365684) (lf 7822320299542938452008) (lf 105565801365684) (lf 105565801365684)) (node (lf 1007643) (lf 950357387305697292) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017453136196747268) (lf 3309873) (lf 882802294725836848) (lf 81000834017453136196747268)) (node (lf 1044931881915957412) (lf 8264852997332330070040) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503794375) (lf 109962840309806) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 950357389318963242) (lf 1990887) (lf 1990887))) (node (node (lf 97316510998665) (lf 3342691) (lf 1062939679261179940) (lf 97316510998665)) (node (lf 1071953480082866342) (lf 954846691940007960) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 130306155323533) (lf 954863184614424630) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 6493992579054663139336) (lf 7449960491) (lf 7449960491))) (node (node (lf 119307280490633) (lf 918841538447507508) (lf 1071964476071067716) (lf 119307280490633)) (node (lf 846776247694688404) (lf 783713204634501150) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728659) (lf 1144024264971616328) (lf 1728659) (lf 1728659)) (node (lf 1103514964915290292) (lf 9002749775282748817420) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 548875) (lf 8121131097) (lf 936852085981970444) (lf 548875)) (node (lf 1279072873654419468) (lf 13691805772) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362526773) (lf 7600923336363444011038) (lf 4362526773) (lf 4362526773)) (node (lf 680007) (lf 113258020143182) (lf 680007) (lf 680007))) (node (node (lf 79791760605869320014209028) (lf 3408145) (lf 8707664924895688933396) (lf 79791760605869320014209028)) (node (lf 96218610196615) (lf 819734305340571664) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216705567) (lf 810743593928343596) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 1062965520469164052) (lf 6510321693) (lf 6510321693))) (node (node (lf 113809185431691) (lf 3195205) (lf 129753110380606) (lf 113809185431691)) (node (lf 26941055131685) (lf 6715425574329711493144) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 819754096281436212) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 1099000916571226162) (lf 6778560549) (lf 6778560549))) (node (node (lf 46730922074131) (lf 3195253) (lf 8707655929791062081578) (lf 46730922074131)) (node (lf 105564995961000) (lf 360476) (lf 105564995961000) (lf 105564995961000)) (node (lf 114912858267791) (lf 116560715481146) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307833233612) (lf 1062952875280138248) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 7158066364012550996100) (lf 8389501021) (lf 792721504877281294) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 1597560) (lf 106113677910169) (lf 106113677910169)) (node (lf 8120705049) (lf 123155906297886) (lf 8120705049) (lf 8120705049)) (node (lf 2023575) (lf 17046683768) (lf 2023575) (lf 2023575))) (node (node (lf 7379454317793767399556) (lf 3359007) (lf 90170691403812) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 7600977371862391160848) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115489988768) (lf 954875276826345516) (lf 106115489988768) (lf 106115489988768)) (node (lf 1827023) (lf 130856044986478) (lf 1827023) (lf 1827023))) (node (node (lf 7600842271574581174406) (lf 3408207) (lf 6494019616045590200356) (lf 7600842271574581174406)) (node (lf 34637904994343) (lf 819738703118647320) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231115) (lf 113261777895476) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1071986467847127148) (lf 6912794663) (lf 6912794663))) (node (node (lf 810731505810817156) (lf 900827137522073616) (lf 8707664940288851722288) (lf 810731505810817156)) (node (lf 133603213615283) (lf 105561169854492) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412305) (lf 113262583201856) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712696983726) (lf 6051198665889813790732) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 10000375941) (lf 8523620417) (lf 1071960074937548814) (lf 10000375941)) (node (lf 352291) (lf 711647907975233552) (lf 352291) (lf 352291)) (node (lf 138001394393267) (lf 7822230227550390878248) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272265) (lf 1044951121154342920) (lf 15101272265) (lf 15101272265))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 792727003643379754) (lf 7453250302387237781643)) (node (lf 7046766601) (lf 711652306021744664) (lf 7046766601) (lf 7046766601)) (node (lf 117111478853765) (lf 6863008546213539004462) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1062972118612672548) (lf 876647) (lf 876647))) (node (node (lf 10035389090457605734408) (lf 3539287) (lf 7674647265562168016932) (lf 10035389090457605734408)) (node (lf 91276186993368266130636814) (lf 109961363914776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 837769594571014198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196222757367775272) (lf 738678308946083848) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10671546503) (lf 1008898686447255592) (lf 1098981675117740082) (lf 10671546503)) (node (lf 7852171285) (lf 983068) (lf 7852171285) (lf 7852171285)) (node (lf 123709085524113) (lf 927851482454802504) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727597867061) (lf 882793497290637324) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 6567779561946705330196) (lf 13355786375)) (node (lf 125906229469349) (lf 756683910288834576) (lf 125906229469349) (lf 125906229469349)) (node (lf 12886450356) (lf 918826691014000680) (lf 12886450356) (lf 12886450356)) (node (lf 1810635) (lf 1098994316951322636) (lf 1810635) (lf 1810635))) (node (node (lf 79174300680324) (lf 3227955) (lf 1098975076840013872) (lf 79174300680324)) (node (lf 1044931881915941000) (lf 9371657641756916432920) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8486430125394151096454) (lf 113261375242286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 950367284923760682) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559501) (lf 3260777) (lf 846770199574429734) (lf 114910844559501)) (node (lf 1450033) (lf 1008889887736987672) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 12214796342) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059))) (node (node (lf 972865490711134344) (lf 13087719478) (lf 1071984267280367720) (lf 972865490711134344)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 123158993305676) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 6567806579146423091212) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204357) (lf 8523849851) (lf 1098981672567603212) (lf 1204357)) (node (lf 10551960982613777399830) (lf 13825761358) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362526761) (lf 9371810767442782191646) (lf 4362526761) (lf 4362526761)) (node (lf 103367511432038938879508502) (lf 1008922873085821012) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 84122371432581) (lf 3195157) (lf 1062952876085444628) (lf 84122371432581)) (node (lf 100617059360903) (lf 837748703850086416) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216607263) (lf 11677319212) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 116009483894820) (lf 8389369933) (lf 8389369933))) (node (node (lf 113811198713999) (lf 3342661) (lf 1098986071956291652) (lf 113811198713999)) (node (lf 59926403964965) (lf 7600869289869380583448) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 7822284277342989189172) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 129754989428819) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801155093) (lf 3342709) (lf 8707664936990316838954) (lf 46732801155093)) (node (lf 105564995911824) (lf 98964099989532) (lf 105564995911824) (lf 105564995911824)) (node (lf 131405532684431) (lf 12483231802) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584176538450182222) (lf 7674728314962298044424) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 2483101701) (lf 8523735103) (lf 6567779558648170446862) (lf 2483101701)) (node (lf 123708011454623) (lf 10939760760) (lf 123708011454623) (lf 123708011454623)) (node (lf 11511308769138041061400) (lf 139648580960286) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 5973385289) (lf 950340894362599432) (lf 5973385289) (lf 5973385289))) (node (node (lf 2885787659) (lf 3490079) (lf 1062939682751217700) (lf 2885787659)) (node (lf 2751782921) (lf 113259361976336) (lf 2751782921) (lf 2751782921)) (node (lf 581699) (lf 1144026463994478636) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 950356289404665892) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 26939175854093) (lf 3211601) (lf 8707628904894762926116) (lf 26939175854093)) (node (lf 61027123601455) (lf 837753101628162072) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893197963) (lf 954862085102796852) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 6493884492663606050824) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087049461892) (lf 107212048400400) (lf 936852088397889584) (lf 954862087049461892)) (node (lf 8929043885775664726162) (lf 109959216431132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 954868682172563520) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372022478413690945710) (lf 846758103201513484) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 13221666949) (lf 8120967233) (lf 747685509006147604) (lf 13221666949)) (node (lf 1400995) (lf 927820693310242832) (lf 1400995) (lf 1400995)) (node (lf 138001260109995) (lf 7600878305864728363048) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 950337596096102412) (lf 761931) (lf 761931))) (node (node (lf 42334217674763) (lf 3244331) (lf 882798996190953514) (lf 42334217674763)) (node (lf 97318121824393) (lf 900803493189877784) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 102266258800686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 950352991003951142) (lf 942147) (lf 942147))) (node (node (lf 114908697059469) (lf 3318163) (lf 9002812838871671652388) (lf 114908697059469)) (node (lf 97318524477583) (lf 918817894920978456) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 864791192335286326) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 801728703729385480) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1677910037) (lf 98960543219756) (lf 114361826410558) (lf 1677910037)) (node (lf 134702859460787) (lf 7600815249972386922526) (lf 134702859460787) (lf 134702859460787)) (node (lf 1008921229187940496) (lf 954873080487510088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 112434528969722038816768052) (lf 1071944681640542220) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 13356032135) (lf 3293449) (lf 9002749779680795328532) (lf 13356032135)) (node (lf 1026919682362613922) (lf 927820693310373904) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823350956091) (lf 9371873823335123632168) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 950352989393338382) (lf 2056415) (lf 2056415))) (node (node (lf 112159649513604) (lf 3178809) (lf 936846589766008882) (lf 112159649513604)) (node (lf 90067113590792198824411146) (lf 92369177608216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 123156980039726) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 1071972721200316458) (lf 1597603) (lf 1597603))) (node (node (lf 114910844690577) (lf 3195245) (lf 882808892198256678) (lf 114910844690577)) (node (lf 26941055115281) (lf 83571206193176) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132620) (lf 1144014369366933558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250155) (lf 8560036922513145774088) (lf 16846250155) (lf 16846250155))) (node (node (lf 3959676955) (lf 1008913531397734458) (lf 1099008059235991614) (lf 3959676955)) (node (lf 3691405351) (lf 6863008537417445982238) (lf 3691405351) (lf 3691405351)) (node (lf 134704738771141) (lf 13691224140) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 9002776796880513089548) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204359) (lf 17114816755) (lf 8707908114877520871436) (lf 1204359)) (node (lf 88521357615247) (lf 116561319788628) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120623129) (lf 112160789856286) (lf 8120623129) (lf 8120623129)) (node (lf 1777815) (lf 116556555026516) (lf 1777815) (lf 1777815))) (node (node (lf 110511187435657) (lf 3408153) (lf 9002893894868871446548) (lf 110511187435657)) (node (lf 8486322024707362447522) (lf 864770301345923088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592305) (lf 12080021548) (lf 4362592305) (lf 4362592305)) (node (lf 15101305037) (lf 116009886548010) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938911367) (lf 3424585) (lf 1099005863165591656) (lf 96217938911367)) (node (lf 59926672416781) (lf 810731503863889944) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 109963242962996) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 134154580099188) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237060) (lf 3219847) (lf 936852087995236394) (lf 83418980840616371656237060)) (node (lf 63225610002451) (lf 100063611633692) (lf 63225610002451) (lf 63225610002451)) (node (lf 8781650092566125265038) (lf 1144016568390189114) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538181550126) (lf 9002947931467330224136) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 4630618117) (lf 140204511707358) (lf 846770197963816974) (lf 4630618117)) (node (lf 123708011454609) (lf 6641512492847125954576) (lf 123708011454609) (lf 123708011454609)) (node (lf 1531963) (lf 783718697226567720) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 950357387037261832) (lf 8120967257) (lf 8120967257))) (node (node (lf 10403029131) (lf 3227941) (lf 792724804620124198) (lf 10403029131)) (node (lf 26940786647049) (lf 954842293893496848) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 15033172012) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 116011094540324) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 44533509398543) (lf 3391829) (lf 792723698531827748) (lf 44533509398543)) (node (lf 61026049810471) (lf 105563317338136) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 12080578612) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 720654014831771656) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691192343) (lf 13087473688) (lf 1098981674983522352) (lf 3691192343)) (node (lf 3557187621) (lf 1144026463994478620) (lf 3557187621) (lf 3557187621)) (node (lf 123709085573325) (lf 1008911877969543232) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846332147) (lf 9002677717688710758412) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 103364831641620) (lf 1006706695)) (node (lf 24741763391493) (lf 86871082516496) (lf 24741763391493) (lf 24741763391493)) (node (lf 1126003273486385306) (lf 837761897721184296) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 680011) (lf 1004392886252634124) (lf 680011) (lf 680011))) (node (node (lf 42334217805837) (lf 3457327) (lf 1071950180540858410) (lf 42334217805837)) (node (lf 128104984289445) (lf 83570937004056) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 950367284655325222) (lf 1990885) (lf 1990885))) (node (node (lf 97317584773263) (lf 3514795) (lf 1044938478649671716) (lf 97317584773263)) (node (lf 131403384971431) (lf 927825094175735832) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 112162400469046) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108407095464) (lf 1044923083607834632) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10330573011789929414664) (lf 11677491246) (lf 134153036005438) (lf 10330573011789929414664)) (node (lf 103915996881045) (lf 10603560990) (lf 103915996881045) (lf 103915996881045)) (node (lf 679955) (lf 13422788680) (lf 679955) (lf 679955)) (node (lf 134706416615636) (lf 6567779557548658819084) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 40133852274697) (lf 3244301) (lf 8707628896098669903892) (lf 40133852274697)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 35738356146207) (lf 123156577386536) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056395) (lf 950349691261059092) (lf 2056395) (lf 2056395))) (node (node (lf 43432789811215) (lf 3391803) (lf 12617777214) (lf 43432789811215)) (node (lf 90068884532267569981440010) (lf 918817891967926296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 11677958190) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 950367285326413872) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422724115) (lf 3342701) (lf 1071960076548161574) (lf 3422724115)) (node (lf 11215908654132681343016) (lf 86869471903772) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535523139599) (lf 9371810782835944980538) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792233005) (lf 7674638242969750470664) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12550627475) (lf 1008911880586788928) (lf 12550627475) (lf 12550627475)) (node (lf 100617327796375) (lf 819742001653530654) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1144026463994871884) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365750) (lf 8707655913298387664908) (lf 1144050111280365750) (lf 1144050111280365750)))))))
set_option maxRecDepth 524288 in
private def p38791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49e41e782fd1f0a3dec7cf82a705a20b7c3e0824f0e423dd47cc827d0e56005c028928f076e3cec21f83f31f2a4b1c14292cd25a32324965c99f11a914ae7ca852b25a20b4417e92d525954a5e168825306a24b5c13c86db0dba4a5a968c2d105fa094c12782511ef63e141a892d704f21b6c36e829f07524b4296bc013002a0a843728308a5ab0b4417e8253087e4b4c7bd835125a20c1436e801504f14b4e22092d2a5a30d4418342fda51a3e5c129827705fa09d2965c57b1e9a14ac168928d1f2e4b2c7cf85ef0e16094c968805104f21c5c7cc880d25aa3e2c1e98f850f764b3c3eb88eb133a2632968d2d125ab0fd4969d2b31f094b4679d857b0a560b449468f9725964acc7a68f9f0bde1c2c02184b51f0a0fac0bf87bb259e23ac42d8895121a26340ce819b09921f5c7ae80df086210bc2538c44a59714ac168928184a61c8413b83e11f1514ae2bd8f4d04a63dd4126852b1f3e1c847ca83fb1f160f8413b827d054e0b7c00a801700a201647cc8f3b0e564b2c96382851192217c46a88ed259a3dec96792811f094b3e0bf83a0a59b02dc17f87610eca1e247cd52c786764b1c7bd52cb9f2e3cec21f928f1f0a11047bd830b0ede3e6c2ba85471a4d4b2643388f0a58f0c941a4834724ed4b1618487751f394b0e21a92c191d64afe4ce88f6a57b3dec95dc76f0f1114ae7ba852b25730fec7ca52b78972016439184d8a56b1bb43c452ab8bd217bc7cb92938972016439184daa50f1dbc185452b9eea4a1c16f8f990e56203437f82a7049a4aac42d88c7050a14ac19280671e8a4a4c47d886712de1d22949c435093a4a4c7ae52ab8dfe4a7a943d28d1f2e1c2c9558f99101a1cac15c92a105721cac12682850a560c940338f45250e0e4244dc19b10d721ac44d52aba5563e14129871704ee4ace1e98f8aa563267446952af8ede1e2a955c24d0af63d340bf87bb07ee0e94475885b131a4aac9468f970e1617bc956c80b0fad4aae1fb824d0f7615ec7a6817f074a23b442f88c911d6216c47b82a705be3e64406872b0a5610d414280671eba12741928f452527057c1c9457b84a601542bd8f9b0e3a4a4c13e52a991924a964cf88ec8af74a4c2bd529d87ea3e5294dc25105720fdc94d457b8af63cec02a825304fa09d437d87170e420b447cc8f75253a3dec7cf880d054e4a9407792a782d63d72952c72b017a3d14951d26d2543231c42d929f92d21d2294ec25300aa47f413a857b1e7603041848387249115ee3be805504a603442bd8f7b252609f493c87170e461c847cb85750a8e3e7c7cc880d1a514a6e295929980160e9294bc2a1252b0074184457b863215ec949c3df1f1515ee068877d00aa094c13e87170e461c847cc8f971f3e151c4068cb30aeb15ec33785749103255c440529193322442947c7c107710bf602a8f4d00a23cec0188017002a12d412986dd0dbe1bec38b871d0e4209cc7cc8f9b1f3e151c2f784c9121a216c46388d312c24a3c7bd824f0eca02dc18c82fd087e11b47c5528f86120c941aa835306a23e747a28f750ec61ca4033824d0db20a2c3dd83f3076e3e12946c25300b21c8c13c528b92f24a264cc88bea50f057c7ae52858ef203341855283830e4a063e0844b077149e693c927d1e9949fe2258f8aa4fb0f041e78f8b1f0a3e7c225927b8e421f041dc801704f949e602a827d0dbe1c847cf83c31f163e142258187077149de7a28f9d24eb031c939c775061149c61d983b5002e1b7c13e526f85aa0f847cc8f9f0dfe1ca43a4478d8f1a1b743c8526d849e019c19e8286a4d72234934c9ad115d499e3988756a4cb1c543ab412f8c2e22cc4cd8948825b04b400e812ea4c730cc56180ff1c1149863e083db0fc94976930925d1562169455b52619552372c2d48dcca4bf21144298dc4957f2a1455f87d3159149762d985ad1bd1496e5428b1f00fe348292ac80924a94966031872b050d495e6428c830f9a31e292ac82d1c59494e17682e50e2e1d5a928c0cd0d09493e3e087130fbd24864c58920864f3dd47bf83271ef51d7e356864f0b9e1afa3aec75f0db61d72926c6ad0bc219243184f6f856a0aa47b7524b8d5a16fc298859aa4471abc9115249818203ba923c35f248b1dd43d851d5894e4752921c77706111f0e31886850f861be441087fe904b209c41286f8a48307ec017452b8e560a22292c52b0c36149291fc4b90bfe1c7c26e523d8dfe20243a6523b8ee61dc434252398ca607b291bc65303dd1d464d2893e8e9f1d44363874ea46b1a542f99233840e48c64a0899b114d48be45289a512b548b6297854aa45714dc2d052298c9e1ab42e192210cde1af2913c1ab03d9489635784e50a6216f42cd522389ca167a910c4e50d5a170c2cd521f904620fa90ec6ad0b921a7c35e521b8d621fec411884306c2117a90cc8230f8e0ee290bcf7105723e023dac77506191ece3da86e50f6548560fa8446a4271de434241f1926e0c2c229868483d307c430f81e8926f1144065830a88b7243c4cf893688b3116c3418458a4231ca43b3879aa41f072c0fc822aa41b0d8c152520b8e261d5a904c6ab03e64812903c1fd0449481623d9200a40748149018d550826346a902cb41165e103c58f52038846106468752018382085a8ffc0bf01861a128fec6f10dba015413e51fb830e0eda8fcc24b04cd) (ReplayFast.packedGroup 6 0x3e7a43ec00905f5218e4cf887c8da71c9c36986cf0d8e49f417e82ed0e2e49dc1938f7b049e001c94c803100a2016402a8f3b1f2e3d3405b886305f63e14469885b121a494c27884c70bd217bc9308f9ea5331b4493e82fd05da1c5c93b83271eea3dec12782a70a56094c13e92991f160f4c98a8f851e9a218c0bf800925794a6695c8f7490c749dc17e83271eea3dec127800724fa0a9c29586cf0da20bec46a88d710be218c46488ef07ee4a6414152c38ece3e7295ec3a525520a0a42cc859002149de17e8f7f25ca3e5493e82a705fa3dfc12992c310b6231c95e8f75049a0cbc1fd8791050a0a0c396806724ed4af695e92c50182031c97752c5800e49f417e8f7f04a6328c990828d25894c8664b828d19454af695e800705fa0fd47c283d3095632a298fc35d00e20c2437282a4a5df3cec00382fd1efe3d140bd813714f14b1619b92c4a5872384961800724fa0a9c17e8f7f0182031c79d8f45066a04dc1be52c391c2001c93e82a705fa3dfc96187751f3a0cdc1bf52c391c249f400382a705fa3dfc1298309064a0dfa539cf3b000e14ac17e8f7f1e8a05ec09b8a72a57b001c2958c9ea4df09341fb83a2912f217400841f18e3a1e22003c2fd1efe001c38e8f9b06263dec36e8253063e3cec060830b1f2a4bbc7c2843f0e423e7c38b8f9924fa0a9c295880d03e2127c1fa92c2800f001c7c54791864a09341fd828505061cb40338f9d06c23d120f8c2510f764a741d1400785fa3dfc12993151e9a225c0028007006200ec021827d1e763e5c3c88f9b062607c47bd47918ada1e420f8c3e11f3e0f4c7c287bb24fa0a9c29582fd1efe094c7258e4d018203bc07b81330ad6156c0f887770d0a1144182832526360e0c470885b11d64a741d24897a62a3d3417e8f7f04a64af47cd831f06263cec7bd8051018209f407780f7026614ec1e98f8502fe0f847cf87bb04a23e6c38280c124fa0a9c29582fd1efe094c7258e4d112e17bc7cb856b0ab607c43b087770eea1a147ce8451060a0c9498d838311c2238c472885b10be218c475897712da0e943c083f70f9a49bc7ba48978a763e6c38280c124fa0a9c29582fd1efe094c7258e4d10ce4c5c7cb856b0ab607c43bb868508a20c14192889707064c6e24e846aa60326644bc489782fe1eec12888e111c6216c42f88eb112e263c98052bda62a3d342958253257a3cec028827d07c20f4c7cf8f8526361e4429d856d1f2e1c2c4339316a63b263c4cf896aa5b34b641c1531b8bd217bc7cb9319897213762b684dca62f12d438585ef09914c56129805507be09f295ec2fd1efe0c4495e4569901a1d3a2acc5690ab21a12989c85b11d60e9296ac4b5262549f629582fd1efe094c93e928d1f2e12d498a827904ee00c402880551e763d34188831f1ef63e6c7c592d50ede0f847c28f9f26271e3c38585ef26254c5693e928d1f2e12d429582fd1efe1bec38e87211f363e7c18f83131e763dec7c5805125fe03041ef83d31e9a3e1407b85ef00864c4e29d886709914c464ce88eaa61f19fc2bb530d90d6265293ed27d1f154c2e25c84dca61301dc31853078e621d6a982c7310eb14bd625a84c90fb24a064898993930e264a93ed2811f3e0bf47bf825324fa014413c87171f320b2c4068c48a4fb4bd41e98f8507be3d349408f9f0a563cec01d928d1f2e12d438585ef10ce132429d927d0a8e3e6c38e92aea4fb3cec9468f9725023e7c38592f507be3d3401d84b50bde14ac1e98f8510ce13240bf87bb05fa3dfc7bd927d260a216c44a88e1131a066c0ce87d701b610c4217837ca60b4bd41e98f8504a20bf47bf88d30af64b4c7ca486782fe1eec128890d1226216c43388eb1132264c980d30107494c0e20f87d6a6031f5c20f819aa5eb14ac97a8f9725fa1c747cd92ff1e7615d464ec54719394bfe129805104e94bf61298276a5f701c415052f9933e238a97bcf9d1e8a031c3da52e1853a0a7c00e86e5061949f67bd82fd1efe0c9c195927d00e23d1293ecf7b05fa3dfc1298325064e0cb4150873b1f3914ae93e852b087e0ef412992e11f0a49ec7cf83cf25ed49ee129927aa5ef3d3402a818704fa1b7c1dc527184a649c24bfc86f12fd4bce4ce88c6a4fb09447c2824f1ef60ef4129927d1e9a01540c3827d0dbe49fc1dc452b8a564bca97ac25300b21c8c13d52f3a5e63e7c1de825304ea01541e78f4ca5e70ef4978c2530e4209da976c8631195259e36c886f12cd4b9e028827c8a5714ac7c292e1877a094c1e083c31e9a3e7c02a872104f917e62fc85ff0c6214942cbc4bb00e6165c39c84ee8a570ef417e8f7f04a614ac7a68055030e47f413e86df0e3a0ee47cd92e725de4bb419292e10612031c7ca83351e894bbe18992eaa5db0a9c1bf88e110b6234c97492eba4fe3dea974c76505f14b9e17e8f7f25cb127c7ca52e391a6216c470837e8edb1dac3b68684a5c33dec96fcf7f25bb0ca47ca52db8392102a96cc8c7133a238214dc6f9005e0a6c37c802f0ffa074c205452b8a563dec93ec253077a49f296ac0511e76005417e8f7f04a60c7c7c58f9b250f112c943527984a61c843e0827d002e0eda295c3cf0a563e7a2bdc0b706220bda295c2a7077a0bf47bf82530e4209f40288f3b016e0c447ca832905ee234c42d88e1093e0dfa17ec2530af63d3429583bd0782)) (q (ReplayFast.packedGroup 6 0x32463b78c4581820c2a620cc43064a003c7bf849f082e4c8c0038f6d057a0c3c6204c43801e3dfc24f84172646001c7b682bd14e63dec1878329188129ce0078f7f093e105c99180071eda0af45398c431e8a31140608f3b18930c6c09b840117b60df2622c41704b20c12621c41704b2031c1824c41a50e10025edd2f9117929ce20b800f1efe096419b833525ed105e20b92ea8bf30fec39693128af71cdc99944179f163e540078f7f0652001c7b6830f093e10fc15e824b1c963934227844d082e100445d88bd133a267c46988e30af64ba41be8f3b1f3604cc95f80f4882f003c7bf80071eda0c3c15e824b1c9639341de83cb079a3d347cf9277082e099c45d899d11a615ec97482f91e763e6c3b092bf0ab31c643c74417800e3db47258e4d0ab110067c580071eda003c7bf82bd266a2f6a1d8c80d0e9103e60658684801f4cc400792dd1e76001c7b68e4b1c9a3e2c225844f089a3dec18b8f9b257e4a9c07ac0f5002a03e2007c00f253a3e2a17bc6e50f11003e1d88401001e0bdc1ea8f8a85ef001c7b683b10802105c7cf870d001e0ef4998843f04963d341f88041089609ac7bd88bb133a234c17b8c451886106c62442f784b2001c7b6824b05560b147ba8f990e6e4c9414f8f45064a02ec17b4417801e0f5c7c5400f84b2001c7b6800f1936326420b8c4088034cc47ca83a90802128464d4401a6620ea41d88f9504b2001c7b68e4d07960f347a68f9f1f164a0c2278f7b0942311415582c51eea3e642009325107a3d146558341106e324c1ac8f9c87634cc421f8f9504b2001c7b6824b1c963934153927f1ef60ec47ba83fb258e29cc4ce88bb0bf20ea45ed83cb079a3d347cf8f8b24ee113c22682670ab31c3c3848f971f36015c2ac923e97b7001c7b6824b04ca098c38692771f3d17e62508ca087630a9c93f8f7b266210fc12c80071eda092c16c8f990e060ec4192828d06b23e743b382f911ae266445f8265077a003e1e583cd1e9a003c7cf43b1800e3db47cc870324fe3dec9988f950496392c7268bdb07e60ec41d483ff0802128464d8c9307960f341a083431e9a3e7c7a28f9d24ee17e413388bd133e23e4408843b03aa06ca5edc43f1f2a09640038f6d04962f6c152873b1f3a1d9c1a182f91926324446b840f133222fc1324bdb9f2a393403880751e8a0d046498c9108f63e2c5ed844d045549fe93f9330a52b1cec3ba929505494a762538f5c8f8b09643e28401253a0a8a998cf8b26623d7299ac0071eda092c1eb83d51f3e3d34386804104d14cce03882a4a663129c23552b58dbe4ad2997c711265b1cdc16c8758a657092c47b88fb133a261c46388c1050a0a0c363800104d14c8e0038f6d07960f347a693231f3d4ca62a38784a647096499153278e3e1f82992c3570e6e0b6497d5323830e0f7494753218d3a1812989c24b05560d2414252ef800e3db41a88f751f2a0aac3c852d3818e4b4a973c6cf05154b9602b81b6a5c712d42a384c8a5bf1a148ff855b01ed24564ab8914a5bb001c7b6831525d54b4e1a98308a58b4bcc45d52bf8aba15bc34252bd830e4ae602781aea55712d42f784c6a53b007c1dd5287917a4be41bf527d84b2001c7b6831b061e0c7479d8f7b1f3603049435277800e3db4018804500823e5c7a685ff030e06da26ec719000e3db40188045008200f47cb8f4d1e7612e42ff84dca4a71d8c3c14c8f816604dc0704a7391a6231c17c82f70d9e00241434997800e3db4187830b1ef52636325863090df0af47bf485b80ae17fc0db46d387ea0e8a295c007077e3db217ec0770545003e3e091fa800f1b4c93b8f7b000e14ac17e8f7f04a6003c3b287671f363e7438e885b04fa0144539836325ba323a42dc00f0d9e3e2c1e98f85253a4ae236ac86f132d003e7c5927d0da60b547cc800f0e523e7493b8f7b049e001c153852b05fa3dfc36a885b191e0d8c7ca8f45093e02ec97182fa90b749dc7bd82fd25bd1b5600786d10d8e49f436982d51f3249dc7bd824f054e14ac1e983df07c23e147a68f9f02fe203492986d507e60e94475885b12d22634955874ea4a749f436982d51f320f847cf880d07a63e147ca927d24ee3dec1278007054e14ac17e8f7f093e4b4c1fa82f9086a4afc469400fa4ee3dec17e8f7f1f163e54194925307a6003c7c25253a4fa1b4c17e8f7f1f2a127c93b8f7b0652093c00382a70a56323c1468c9907ea3e14938843f24a54ae693b8f7b049e14ac1ef83e11e9a3e7c0bf87bb26264ae2007d27d0da60b547cc92771ef6093c00383df07c23d347cf87bb0dfe4ae442d88d312c20bec00786d8a57349f436982d51f32203437f82a70a5625a44c6874d25571f5c27892aaa5670dfc3a4929991ca25b64cc896c8dab1b4c93b8f7b05fa3dfc12986d4a4a74b8c17c49d78ed21e2242fc20103fe00ba36ac32d06563e747a2873b00e24832369d27705fa0c9c7ba8f7b049e49f415382ed0e2e1b4c4eb8f8507ee0a14464885f11aa23b47c592771ef6093c003852b04a64c547a6817f074a1b543dd82fb1f3e02dc1f092e71e75275e959927d054e3dd47ca83fb0a560bf47bf92771ef6093c19386d3050a231c42d80071192217c46a890d05da1c5c12989d7191e09f41b3803100a2016402a87311e763e5c7a69253016e15ec27882fb087e1b2493d84c70bde) (q (ReplayFast.packedGroup 6 0x29ce49f89a5113d265e358883c920b17d4478c9411336229c10448ed839207aa45bc95f116d22964d288a491d7072446ac7fb080d232e0f99209118f0824457c8af135a228a45fc1c5240d21be270850290bb07ec1124267808a099a3c8c6a10996180a39fc53724411b4e060835f24e51b1e04488c7133a21c22acc73f0e7a18c2193c7750f5d0bf641182f98ff620f2130c2550e7e0bf2007c00f1f0a001c7b6824b1c9639341308f7f05f20c9c187831d06363dec7cd8f3b1f16095c3b78c91018224dc22992bf0a563d3402083c502fe1b1c36982691176267447583a70f7615647cf46d39c9a392c1308f7f000e3db4193831d1f360c3c7bd8f8b04ae1dbc49b831b1e76324422992bf0df61e3a363c2611efe001c7b68327063a3e6c1608f991c9a392c1878f7b1f16095c3b7893706363cec6488453257e105a295c04f01ed0c9e29582611efe3e5419280071eda0af424f9287064d14ae007852b1f0915be98888ba88cf1c7c2ff87e888031c443ac439d8e261d6217cc2611efe001c7b682bd04c23dfc0078f85073a3cec0038f6d063610041308f7f1f2a003c7c284411ef60be41ae8f45073a3cec09b80071eda0c6c19288bd133e238c1c044178e221e2a1cecf95001e3e142208f7b04ae3e2c21f82611efe0c940038f6d19223e6c18e839d117a267c471879126360dfa1cec2611efe001c7b682bd04c23dfc0038f6d1f2a003c7c284411ef6095c21f8c911f360c743848f8b09ba1d84192824b082e09944bb83bd133e238c1bf849d08cd0be67ca800f1f0a11047bd8257087e09847bf8325000e3db41258f7507fa0aa417c8f4506c23e743968285118e26744ba88bb073a3cec64884dd1f361d84384831d082d0e760038f6d0636310217cc2611efe001c7b68f750552003c7c28f9507fa11047bd843f064a092c07d806706d60a0c3ba88c7119226744cf88bb10ba0be4193839d09ba3cec01e80b304ce1b3400844dd84ae311217cc257000e3db418d899701823cea130cf95064a003c7c280071eda092c1308f9f078e1c343dd82f908823dec1a9835106aa3d147ba8f9d00ce0ff4396828b118e23244ce899f117623b41d28005055609a217cc00f1f0a09847cf87bb000e3db41e38f95064a092c17c8f7b09ba3dd41ab88bf1e8a02ec17f88d7133223bc36944dd85f23dec0078f8504c23e7c3dd80071eda0f1c7ca832504960ff41d188f1130e233446c84dd1e8a0d6c7ce87670e5a21ba26ec0bb00ce4b9c17f42f9801e3e141308f9f0f76001c7b683c71f2a0c94125835306a20d547a28f751f3a0ff4033872d07464aa41454261800e3db453984dd0df61c247cd92bb14e613747ca8325001e3e140038f6d1ef6110446a8f4506ae3dd417c83fd11ae266413042f99f2a003c7c28441000e3db453984dd0e063e643848f9b0d8e0c9412582f9062a15bc79d42618d961b1c12588cb11de0a1413083a291ab3e540078f851ef611046218f9d000e3db45398325049602ec17f88d711aa26644cf88cb120a20dc5ed4c4394e613743638f95064a003c7c280071eda092c1aa835906b63dec7ba8f4508820ff403380bb05164b4417f4a738ec21b3c6248f9d14e6310a624c7610ec6310e7cd8c3f8e321e2245fc35106b24b0c7bd44dd9f2a003c7c284dd07ea3e54192800f1f0a001c7b6824b117e3e741aa835906b63dec7ba8f450882019c05d82ff11ae266446582ab050522fe3688f95064a003c7c280071eda092c3968f7506a20d5c7bd8f45088202ec17f88d7133223bc1df83a289bb13747cd8a73117e3e72539cf95064a003c7c280071eda092c1aa835906b63dec7ba8f45187e0ff403388d725da0a2a45fc4dd1f363e54192800f1f0a001c7b6824b14e6267c46a8c3f1ef60d4c1a88f451eea019c1fe88bf051531060078f85000e3db41df82ab064d30fe1258441062e4ba25edcf95064a003c7c283f525de12847bd8441093129ce7ca832514e513767ca8325001e3e140038f6d04961c6495d8f7b088213747ba835906ae3e747a280bb05fe23544cf8a73930621f641b879889bb3e540078f850e3221f47cc84dd25763dec2208325000e3db412583fd055e0a1446388c9133a267c45d88d504d24b3417f83c51e7602c405d8f4d1e8a013c469c15501dd22fe4658837133226143cc487d8e3213747ca8325001e3e140038f6d04961e243b78f7b088215bc79d8315259a235c4cc88bf077e09aa2b7c7190f121da43b5876f0f1a392c726856f23fe21f49978f7490fb3e540078f851ef6110419280071eda092c13f83fd06da0554077804f1e9a0f1496788f1130e233446c886f8516002417f4791800e21bc7b64417801e3e140038f6d064e0f1c7cf83c51e9a092c1338031008a13747cb8f9b247e14ec3c24401877e0c9e0038f6d0496098c1328031008a010401e87090e1a3e5c7a68f3b1f363e7c2b6923e801f3e54193832517b63dd420b93231882100445d899d11a6231c0038f6d001e3dfc15e824b07f61e4414282831ef61b3c43e4327800e003c5ed82e518823db47bf82bd14e60c9c61f4a7394e63e525edcbdb1f2931060078f7f24fa3e2a5edc00f1efe127c20b9323000e3db415e82590496310c1928c411ef60d747a28c491e7632447cd8709063a0dfc5ed82649893105c99180071eda003c7bf82bd1891) (ReplayFast.packedGroup 6 0x261e38392e29303095c94a497785663dba4b9c251259d259615d925892c7095c96b49618c9a489a10cc6ab04310a0e126828292bf095490643a584a20e921d1c25107450e9e12883a6874309441d04287849a0a1a145c24d05150a16126828485f7093c17d42ff849e0bfa262c4b50989131e25a84c6898712d426144c9896a1322132c24b04c909ae125826a8b0b1a9c2c245f58bb617d22f8c5db0be10876355821c842b1aac10a421b8d56086a2c4c6a70b11160e35385828b0f1a9c2c34269849609a2131c24b04c521b64af886c9157257c45548619332218243ac99910e925364cf894c912f267c44b4957933e263a487c99f121d22f64cf88bc92ab267c4bb4929931624a246ec98b11b922464c588909127266c4494949934a2522492c9a51249252e4d6894a830326b40c048fd935a23f2484c9091311254e4848972922f242448b44e392ae138a49dc957127522264ab888890ef255c43b4907930e241a47dc98711f522664c388988db3267436c4859933a21624a8c99d1301240e4ce89029107267444146d992c21b624a7c9650db125364b186d88cd32554334494b92a219a24a4c9530cd1185e4a586169233253c30b48939292185a436c94d0c2d138e48c84e28303224c0c0401190da0042432c865002121864308010a6f31cac144c24d05114dde0e082178d56085a9bac6410d6f1a9435b46018c961a843005373838a0892902c6ab24093e6e3568f9a90bb1acc42e4f4584b23d123e2c73d0f894c5e02193168af709542bd52d384ae4b4a97dc25525f51b4e12b86d2a51f0964947527b87b649ea93cc3db24f1491e39d9246a487095c921521f8d62487a915c6af2455486612c92188f6b095c3da427d84a609f213dc25304f5135625c84d489b712e426d493784ae24da0c5c5e7031509e6129827884eb094c13a42a384aa0a8a152c25505490c1612b83048d871ab436146c18d5a1b0235fc6ad0d7d1af635686bc85430954150429f84aa0a7a14ec255053918262f086088c07178430146078bc2181a29cc4bd0a71135e25c84d689b312e426c459b8d5e166a362c6ad0d8913be25d84ee861b095c186430784ae0c1a185c25706150c2612b83088b3b1abc2ce45998d5e16622cfc6af0b3d168635785a090771ac441d483f8d6220fa7b6c0071ed90ee612c83b8877709641dd43b784b20eda1d9c25907650ed612c83b4a3f709648fd42298d6608a2111c6b3044508963598224844f1acc11348418d622102980c64f26011f263fa87c89923095c648532584aa4c92942c25725094876327921ca41f1acc907422b8d6608aa9b8c2150cca16129b7c5310aed4db602380a4a6d71abc2728630a6d323fc458536783d607bc0d192a8a6cb074420353638bde3c02980c6ad0d3e172435f4911a60224429b0c69b1e754d763e9935c925726a44af892aa6bf07240f64111923a1402086c10d022200ba96ec6470d364b729aec69b26914d6e0e29206a6b31a7c2df8570917f1ab411888bea6af06ac97653558d5606f410b53538d2a065479d427784a609da48fc5c10ae1242e4cd891e915b242c45648ef933223ba9a8c81b091249da17cc6b305f103b6076802e8be7176c2f9534f81b6082a9a6c4e10a094be634c92f8920b1a54482534b84a60fa29a4c19912094d1e0cc8208a6870fa49a183ea90d300444ab8868a68b1c4437c52018d56125490042fd8d620bf29a1c05504f14d06355849124014cfe452888e925b26b4496533d86f629e299dc04701dd324e12b8c92a50f1ab41189286a673199c32c8208a66f176c31c81990fa21a542fa46018bc218023c8c5e10f214cd61d488eaa4371fec90d8842a667044c1245323a2fa15147f55217a2e60b3c90b48df9316237a93ac195041118162f08604a437208c0fe932308be486c93a52dd8bb6065496e5331835a069401753238d6607440fe822aa64307d493953138c5a18ac20352f981b6081a97bc5310d094bbe0cc86950fa22412202c6ad05f9100e201862f08094bb60e492eb8c9a07aa974c6710ce61172973c5db25bb1f342fa4c438d66310a968c69b0c8e1f3472552cd8d5a4a1a963c59102593266339866b19314b0e04f9236a553025c048802ea37b07bc0f5804923794a9e32981ea91ff269447f529d8bb613042f852878ca21b02941c7a324fd251e4d689470c2d49fe3fa87f90df124ce4c58932a4fb036c7ea527787364852302c1ab0c091d6e39b875aa4e7064c104523f80fe077a13bc71704ed481e3599206a37b1acc8de8069045146f63598c9b10ba07e4017463d8c7a16dc35b4f9f8c5218bc9034f9d8bc24c8245cc90b11713e6e34f85cd0d7d22864cd88a0932326644c8483d8d620894341883c9f33208440f86f89f2f013c0d78f95804a03da3e4c5e5103e1f227c2c3452379210e358882310853dfe2f086a10c093dee2f086048c03132c3004f758e221e227a6c5e10c013d160c383b29e7707d4104489f914a227a057c1f3037a231c10b40ad815a004c0574e4d8f461ea437c4e4b832a24162ed890499571c4c3f34ca18736472264dc6b3193307441124c938ede0c22624c135040d31161d4840698870744903444783ee206435581c10736121c22388ff134a22c410b4c4189ca14a24d1c9a513452f6e1c484b0927f141c48ec93f134a24724a0c99b1281)))) (q (q (ReplayFast.packedGroup 6 0x432a72c9330c2d490638882e8821b04340e7c1cb0452089c0e79240a9c749fc42054e180a2523aa6fc0bd025553767cc9283932e4a0c41f54db8e9653664a988c4a8c7518c3a554d78cfe15c2a6ac71f0df1534e0fe8226a9a3187c3168526a99f0c7489a41cb83f2072c11254cda87213129c1c1f92705532e0e59206a9931d2c04494c790ee25c2a62c04701e1530e2978586a98319fc41f54bf83fe0edaa42c1bf29094e360e7938ca97b044c11354a78d3e529aa5dcd750fa6343aa5cc5c70d8552de0898228a96b4f6c36094b38c3a187c41e54b19bc221146ef54afa95e2b1a9edc6730ce24f6c4cb54af908a2b12a56c793107552ae32785cf0d89248635384e1124152a60f99354a94f17343614d2597e621145fa4d239a46211469254a58dda1e2aa39d4730439528e3e9909ca71f1a44260938e984f21446134b6389c22d8aa50c8211075527e944887ea93b19c44cb5195890a0bc48ca549b8c3e1b02a4cc7cf0f9a34caa49d493293652648c5549b861e0c6c7f85499862a3feaa49d13d292644caa4bc30f063a468aa4ac3172375524e1888fe09aef0154249c72104f912362498d4d1aee123466a4493892633642438be68927124424284931819515624390f28e6b18fc39a53e1a8aa24f25b1c07f27c11cd631c864716c5142e28c850b0c611cce39a87330c612d3631a863b0c6e2d32a48cb670c823852a47c71d04f9523669d884b1a85522e71984951871522626085f2950f1f4454354879282269c4185485837a2ffaa16c4c12859520e3e887cf16d152060fa869b041548ce9198cbaa8d351a42905233a4662c02a3fc8a5041548ce6549461171e08dc11f8a7917be330c9198cc0837322ac48041b38372005c0d95461a8c232fa9c9c737054931260de81f30c76065434a8a730bea24f44a29269115a312410a53918c6e4e42919c1bd03e648cc96e9371026a4e4aa2ed45d114551f648b8010a8f701440775479818e00baa3bc095005d262e063898aa73b4e743a654758ede07c2a39d3bf0b1151c633786bca8df22840ef546d81820c22a35c06d26d951a6026930aa8cf12f434254658e421f7aa31c9530021518666188511981517e3d58840a8bb49a49f9545b8c5e08aaa2cc7310e261be2a2bcf99107551569349376a8a7122c10c545180a209f2a27c385289b0a3417347538ea61d5437c544ba4d24f92a24c7690df1511e1c284aa929f253c48a84c4a88b1fec3d3943aa887208c22e544186c61ec29f8c0ff27e2161aa1fc0ff029150f607f8214a8773e644cb53e583ee4f92a1cc917118950de3d387a10df150d62608199133550ce0cc8110a40307cc900543183e6085aa17c4ef0c614e3e2f8938f0aa550b6348922d271e17c2a15c4c11f9d50a64a58922a84f20644a55425914649a449693f5a7ea0852a11c7132416508637387e0a83f18e49ae541d838e02a2a0dc0bd01dd50660e481eea82f13942cc46638cc6153aa0ac1f30411504e1b09244a82314bc4a5540f80a6135aa06c62f03d5502e3408576a81313842c1411f89b61c6c2bb41198456046408f802e92bf01c44af5407813a07a2a02c09d03dd500e30d862d03d95006391930aa7ff028c91c53fd87ce493c1f853fb8c5e07ba9fcc1c503dd1d462fa875127ef256c35b53f58c2a16129f9c48703ee4dda9f8c66504294fbe27285d2a7db1da43c552738c9249ca9f5c06d05cd4fa64528206a7cf18ac2d053b781b64eda49fc4c10d2224fc2f953e5891e4d529f1c05309b14f860de80ff03be228449853df817a03ca9eec7510be94f6e3178224a7b3138407f93d9126129ce53985f4a7b3242c28253d7832e29cc9e953d58c9e1b029e9c693032e1f4c2fa48d583a223529e8c6450f96182425f880d0a0d4f3e33f8578a79b0a543fe8740a797013405353c98ff620ea9e3c069014d4f1605393c3803e06ba9e0c823132d4efe49988b4a77b159c07953bb809a011c2ba53b98ae2014c26d53b78d32229449282070cca152a9dac04f01dd4ece29986f8a7630c0422f53af8136133c29149218c2e248428253ad8ec61bf43a58785275725544b553a983fa08aa9d3c025035d4e2e37387de923b24742f84e4b839a4e2a498c8b31262392a9d2d23b0b2a14e29d1c4e50b354e862708584a73f1d249cec94d12d54e6e02684d6a733496405353978a661a12913c1d3244d4e4e9c9893ca4671a6c0ca923325b94e560de81f304294e4e9348214a72313042f98549271f24a44a141118d22130408885f2a71b072c017538b8756062a9c4c71f09b11fa629885988fc71fa436f87e2a70f19942c253858e0647e29c1c1cb03154e0630492b707e14dfe3fd8996a6fb193c35e537b8e2a13629b8c647032a4b74539ca7303bd4d9e146840aa693030407b533d8d3a192435e531f80b21c8c13e45838a5e160a97ac3d905aa1022971c68f26e94b861d48402a5af015c26c52d5851a100a2aac5550d094b3e34f86bca52b139429052738d3a1b0292cc049009a180a929c06f0c6148d602a8606a44f0734017520d925a248a7b7c3c325a9392e3539370935b19349b349a58d2a4d22057c6ab015d267e34a8e4a933b1c2c97a48678786219a4cdc5db2469266634d927290fb1ca443e437586ea4cf231ec6a50c79099e3878266931f095c970498b84ae4c7a4c4c6fd24a5) (q (ReplayFast.packedGroup 6 0x304aad5131809644c2a5bc233296d4f4e31d93d284cf092c1334987807e261a4c0c35f130158560e29614992b192464a54b5846e52d26bbc3e51aed1f261d787c8ac37493499e858f2c331ce43d85573839255caa74c59f0b3a13b4a745617847a49cab0ac22f240d26362f0898ca74b1a1406493a4988b1fec622561387e20f9c3e087deac2347d41e69160ac1f1874204560dac1228cab05c6e90dc21d62b04ca0f0efe276a9acc4b9097a4d62b03c6490d3a3d32b02c4b9097a1a7c2e68570ac0712e425d86e90dc2193c2e785210a4602843ac56018d3e1b02affc4b90de61b8432686031e9a06ac3f055fda0de0efc83b55f780361b847b2c2dd04f125de7b295f712ee44ac15f8f76abf7534491b544ba89624f2afcc8ad041957c63fd95f0abef3d947c09143055a45caafac2df268557ce16f95daabe3072431855efa5c648bc99048cb83a2102a29bc1990d2a232a087c10f0a6e166a3b5d3ed0f0e1dac41d4c958d3a180a222c5ff09b5110e22286670885267e31d899e94ef1cc43b886f894e329c464a80fd14ed29c608180ff14e155e606387752af156a609d95a886d332441b4531980a61c6c98c41318d5e1acc0098015026157b66808cf7109633f2af5c8371a0157a636d8788abbf0c1418380152bbd579e71095e59c5a211c7174c938182324a775ceeb062e3c6a3bdc77b0df125961268964a8d7059ca3555e380da0292af0c6e506115366a6c8748aa8b0144aa255df8dba09e2aeec0c10609576e38b95d980a209e2aebc7bb074d15be2b78268a6ab07dc9aa55d58e2e0b84ae9c04b04f156f616d95bcaba325444b455cf811221dc46155cd85c60e5aae5c581156d572639d82a2ab8f147405455c58e6e0a8aae1c1f525a135fe6bf8c16ab832fe46ac8d49891e3522adfc6cb074956f639b95bb80da0a8aadccbd31792212c5e755b78e760a7aadac0710539336e66d80ff14f948462c09210ab6701b415055b180da0a72ad7c737054156b602f8088ab5704d4ad4c05f010932364288c8c98074b14acf4bf7890611f423b8bf6891312542448c02ab4f018cacd4d7f890e35faad2c73b05410e8e22083f50745568e1fd8284a9b7018c1444e2b909a215c4298e2a84cb1c0c39494db04c95686394874aab3f019c1a5959aab3b01b4017559b8e5a0a1aaccc6af0d621ecaacbc0bd025156564258e22ab27031c3da55918b5e31caac7c87511c956363a5958b92a62342ac4c0690251561e39d92faab0b0f2c8b254a38332528aac1c0c706ba0c22ac0c03723f155fe03b80710b3555f63b792d2a8831da439d8591288155ee28992b6aaf30d841845577811255d648b887893472064243869b03e64ddc45888a511fe268c1058449063220c27cdc65104763e6aab9c651047a07aaa5ec233297955c63e083b6aadf0884258556b808e05449ef45abaad6372c2d58de8a11b0f2c1e0913aa0e741cc84683cb229d41ce1df83c120e555b61e583c122a555ae2d385b11b9955a62688570aacf145c38a804d09b550fe2d4943eaacb17d491892f8a71f18dc9c75563830a031401754f980e253e2ab0c1d1046608a2aafcffb227a0c848dd526f8f7649baaaec04d0e2a145c26c478b8e3a1e2aaadc05101ed55661aa8308aa4327bc20f89be9ee313c43ab4f678032009c0774f659ece0b0415a82cd1ec93d9e7b382c7055e3dc27b3d5211ecd555e8d0915f061e46e2802c77528d93eee80291fb1f7555562cd87b0a00745248c983152005554e0bb84acaaa30fc40c383baaa7b5544a9e8ff1062e3f82a9ec3192a7955468099161062a468aaa7c015004a06c2aa6c013003e06c25c5c21f018a049a53aca751716036c652554ba3b6466c18c900aaa93079405255478042008c93f55458e3a09e2aa1c6fd0f011d4631a8750aa8308bc112553f86be0a7a5d0c0db029d2a462df86bc94a7294c06f80d91521294e52980dd174154f61909132a8ff51fc458553baa72121c5bf80d914c154e65d280d91529345668a848717e154de3ba84dcaa6b0d7ca945533a3fe4ed2a98d22f04154fde45293f6a2db44e48b68313228d54be7f3916d063e451aa96c3552a5154ae9428775126e1a12a94c775060d549e04c9525812600baa91c31720cd548615d9124a32f0efc857513185ba09d27f7cfef22620c5c18a9006a263454c18c8fde9fdf465c89883211fdd46268c49521235e0c3c8a9552186260c5c89d551f804a06da8c4d19723120c74898551da3fe539c077506faa3a455c1e7906eaa3b0f341e59090aa3720448025517aa2e3f7c1878ff8aa3318e49775517862a0c4489d5515805600b493f55139fde462418d9130aa231c7497e495f809e06da32dc69901be0832107c73b12bd0816102865b041d543e2c386570d6d543641f88410ff23e62090c121023600baa85c05327bd542606080f0aa0f25c43a5550584aa094c174550380aa1822a80c05500b2180aa7fc6e90dde1ec2a7ec6e300321bd40d787e11ef553ee36e87b0a9f30a943fc873b1075197e45a893311661aac07f84e11126197c2c253e9a7d222c2a7bc7ab243d53be324869d29de1f048fd94f0a9eb1c643f054ed9e9a53b47bd54f383fa090aa78c7e10e3e180aa77cf7b1e9a061ca76c057035d53ae338867308bd53a629b802e8f23192c3c854e7809e014c301410d8396) (ReplayFast.packedGroup 6 0x86430a93868d1318fc34445c59a0a2c4420a8b22821f1714087571980a25422b8bd3fd05dd519e2f19466ae2b07941765465a8ca0f9ab89c13520215c468fa91a7062646fab22c2592c895c3e08b85c12c8314c42ce46898d125902b86c89912255c2e2d78d60ac570a3cb15570980f607b297bc6af25ed134e2698602ae0f243c4b5570581fe4fc69f886150b115c0e3d59700a8a707dca2957018a6216f4a0b56ff8a5e4fd607f93f4aa1f22d4934893312b2543aa29c0fd28a55bf61f181e8a6ef12440f99376a7f718749fd53b190be4ec401756fb832a17d2b7ccf7b0c12192c95b56f78e364c2ab7ac31721a55bce01b870904d15bc60c396ef80aa06da222c05708895bb639184daadd7242446853898c064e247bd562f834258ba5fbc48317ed5ba634c80aeadcf0accad3429783a60a5ab72c25904ae1162b71c07105455b8638d87191e9924d602781b0917324d445c8214adbf1c6c3c449378ede24da47fc6f10f11237e9b48448888701a4017434f916222d447f88df08860d3c1cc827f08115b761a282feadb700dc134562f83fe58ba08fc11f0ae5195e32b820aadb31584a0756d78d32037c105526ba4d6086244dc97302fe226ab6ac37302995b4e3ee96d189a21822b67c70304d558e62e18d6086eb0dd4b1c8a6c93531dfc651489b913623ca455c0d1135222aca4056cd81b2082ab65c359071d5b260388126899f539c078405b899e4964a73950100b550262d29408ad8f39349e456c5851a5b0e3fd840aa5cf1a4c97355858d3e16fcac287e8ad831344b0342978ff60a5ab5fcb4f16ba16b452453278c064c9c7bd542581fe14bca12820aa7bb22b449a4c53831a4f72587c41b084a10bc587442d885a10946294d49892a3522b5ec4c12d7718e434885f0aca7381c3d58cf6a93349a40e081f7090e509c10e852d2ca526363fd88428a131ac40e487fb131a142491c45858a5e13842d281030b094ffe0e493fe9c2f0ef4a4c87d11c2d5aa632796a8ad731de429c56b78b5248b28f0d1e10a8e403ab5ac07b2d655a6e311883a9f3b19247ce5647ad36591c6a056b38c9e13942e185229a0b10ac20f8d04ad631924a73967ca8d3170c272864f28d258eab57c86310e55ab614682e4a4d749ac0a556ab8d5614bc07f85a9277e0854307894911615aa62e186bcad4f12fc3e59606ad4b1c443ab56a392ca018c363561387e21c64b0956a190d2233ab4fc5c52445160e297892d1296183c2c154218db65082b4ec6e10de61f82b4dd6470fa2386ab4cc2a509d61cec2d056978ab20a8a3ffc6e90de61ffcb1956958dc21ba43ab56938e661d5a375c6e30dd61d62b47c0bd2d1d5a4616e966ead1f01a409347f78816100c3fb83b8948f2bd40408a46ad1b0164a004d118856107c688568b80aa09eab44c51d0eb95a1e02a948eaaa355441f456858dba1b7c4145683830e0ee2b40d2b72c0d59fe14e829f00ea1562b3ec6491f3a4e2464a45538ede0c2a2a6c54d0cae154ab3dc2ef05ca1cdc9055679aca21b029bdc51126f50a5e14b840ca5cf18e497356779046117a274c61d0c3e101a04ac4e9012a149ab3ac6dd0dda1f82a52d4a529e959ce03480a4ace31b7437687deacdf1c84aec566da0ce076c7b0566b8806102c0e683b8acd306f4a1e5667aada41d4b32c3bf211d598e3fd8840acc31f04b25565f8e321c6c30454a58dbe5292a13c6ab284d59763b78306acb71abc272898c86d7031c1b544b7896e541a9f5d3eb05dd59666f393e51b094d562459354a7d74fac05356578efe03742a7565593da27bc01753ef8a4e4fbc292565381f61682b28c61d2781043e272810eac9f0b5cb26c06d0151592e39087e0a4a31ac4411925108bd5926218842b18a1591e3e687cf1a694e067bd864b2701591612983e6ac8716c455456418fa217d2b1fc2f10891354613783f0981b303420f842b1a19303658e841516592fde23d84751aa111de5fb8477181958f60098015024d58ee32785c3188152b63f594acac730dd41bc8c46a77f14bc07f82150cc74efc2c246598cb2198aa3bc7fd09d6493268ec64f0b8613942908529009a51da68bcd1d0f9e1f3468b4d1d9a3a1f446dc5637a3b6468c22091ccac6b0c2c36e827cac6712ec2f18630aa0b1b8c37587572a0958c61ac883aac5f0eb4b17516da2da58c418e830f235558c68e38317232158be0e1818aac5b186431281eaa81b1874a06562b838e01e2b07c25904aa10224e1c1c92c1e07ba4e0d1b5237e17bc842447788ea11da48ec5290a461c5498545018bb61a444a4408f93862704017408d923a1402000c08d0002023aa13c1f7284d4d9e0e49404a4571fec0e49366823b0474915549b844e08a4339949aac53045cb13c5c5274558963fd87f5076d588e32785c30d7d58863bf8bdeac3f074411455858c361afaaa4c1170f56167aa44c5c70d7e186c30f859b0d02088a600c691291111de238847718010996160826494eb294c53a534f8d324d3a9ebc63b27ad24fe31b893e822318dc088448982ea573223ec47d091152560249548a4df0f0c93747518d121d42a48c3cf2b0950561879494a75f1cd4a4845df8c964eba271c68f282906062ef8180896f12dc27144458e3e1112a35c2d728d558763988400aa7f1ceca9f4a918d3e2a42aa0c1c52a8155663ba9558aab7))) (q (ReplayFast.packedGroup 6 0x8aa960c3c325815f9e0519236afcb37044288dc2a5c30ea4970845907d24a5c25457e388f611d46a657e1877e474ab94d7291b392fb63e88becafbf096412b8462afbb1d7417181e8afb71fbc0e084870c8603fc0fb865f04390dce67e837315855f665198853145d5f5e5f78c0707362ff21bac3751952318c1bb8a9cafab1f4c6f655f18fa22fc25f6cbed17e50326064812a8fa31f4461c87d318551f463e787d118592fb63e68beca25f1ac4af84db7863244ba17bc6db05ed2afeb388c3e950f2afc5438abc9a37345c6e38db70fa6346abe9c50d00de13bab6dc70d2db5591eb238e2d1a7e1f4c70c4ccf88820cec1fe8cceac3318c491d9618950f1f345434919915a24629b3c65104764d9aa4bc2fd2e8e54a441d5415afa6525ca0a918aafa744f48b083132265558608a9560afa3005c1dd57cf856e3d62be2c8112f895f3616182b722515f2e8bc82ab22b95f261e183cd22915f1e16f8276af8b202c8f857358ff65cd447557c38d621fec318867b132d51ce27085ad01fe51ca9a3c695268d4d6e116935aaf8308c4bd352c188724b04bcf57bf806a1bfc27e85ef098e5ef6b83874caf77112c1dc57b9846e089a490c64710222482bdbc77f19755c5e04c81a704da5c5abdac2d92b5d5ece3bf9012af63122c9aa93692c7d24ae4958830aac708bc0e295412ac608a2b1fc1f52c7d5ebe40c963ea42b206490a5397a72e1be2b3ec5bf2c814cce312861903d92d2e34e92592cf92a9e11293330455253e25a894e94d70d7439b92fa8ef7178c2f286790cf61dea523ca4714d6020c03e8aa6948f291c5a557ad8e2a136abd5c54109f21312bd4c51109a95e9e32886c4a50317bc95592810fad5e9681490af0682429abd1c5810b75142e285875cae1b05bc07a4e2b82fe1eecbcf870519c723d436a8ce1905a1f52427d0ff0882434a130ce2b109d01d613082a300ea18c266ecce319c233e44298cdc99c321544288ce099c7340c67d885719c5300e6018268a1173eb43ec8fc890cb03bc05f8222833b007400a80a881af035c83891650792452206bc0d721160f1c84d40d787a20f148e740d59096214456640d3803a0054052401187a217bc125870b096a035413580d30022219448b8899262e037c0ce40d381a6035cb86819c81ab17bc25a88bb1182230c42c8899122a067406a9316af4305fc0cd579f8f760e92bcec70d07a20104134579b820e222446d5799802a09e2bcbc70304d15e561fb9768af270aac13457918d0608aabc7c2352955086e0e0821aa6fb173c9be578d84764b32106c1b904195e2e09281d10ff64f2420587a725f55bfe11e92cca91324b493481f32dfd50762e39488a61b07aca0e81e88fb305fc2f787bb03364c343ec578983365c36b8684c880cb019404544e789ce149abc3c029003603cabc2c71f27c55e0e38987e0af03007c012812aa9ff0d8c107873b025a53fc3d987b105f21b747cc4dc989fe2aa2427cdc91c42213c7174e2b9c5637144258dba9b9337246de577faef231fabbec18504055deeb018a24aef3320c4288c84aeef5dbc6b7577584a609541725773ab1e00026f9c6990d3637cabb8c85117a10c36063830caedf21446b44c8d990631fc4258c8caedb08d43af576b83fa4f0490f862f2af208aabb4d2f32622536c36883a4aecf1c0427e80012ecb55d4262576390a221147125563907a18740f781eb00d20124ab1576180961c5c13d575f9a7621446a0575d818e0c12badd407013a4c5417257598bce17840db575790163cb2628cc510e8a347ab45c3e52d155d5602f8033026a0222ba9c6fd0e5613fc3a557518e022594ba7c4c52e9b243c464555fa66e0664a2dc945115a0812633d55f18cd4e969d2945a86d70c1c1b5830a8a0b191430a81d90a091816326860480b7192c02d544b8c761a54405944b2df5568e15895a28eef1ddc185573da39e0efc8b2519385e2464aa78c64d0d4253c47bf44ed8b3216742768126ac6b0f4c225973d07720094b1a574b80ce0cc414340ab80da0b4c055555fae96557c18d9012ae970c8418e8ffa98cf4584633955eae9342ec82a85ef216115662ac942e961f12745879202ae8f1ddc1835745832602ba9fac92d24d24fd294ac5bd25295d0e0c281ae8fcf17843f35741a6d6596c3f3c5e50fcd522608a9489046a19bc339859b0c5a088ab9fc1c5046208a2b9ec017002a112c18586ed07715cee01986fd0a8e5ce627e84c4ae6f07d44d247798ef20c22a32d46507d55cd690c8996ae6703d493e573183a6101ab97c195015d5cb63fd945eaa1f24b493497048c1722d4a8789330c1616229f8c0ff24d224b4420879327e12fde0108027024d11de5fb8476a91308d4a444c018c6e30027b7c03f1edd559634a9564aa3b1784a8e54fd805653f232fc5ad0cbd50ce31b9432a86b18dca1a543b8ff650ea539c63b14e55b7eb6f8572ae5716dc6ee53e7a7ce2102b94c7d31b2133c607f80fd19e15c9e23d847f19a922e607f88b90b0d4e6616c8394801f003c276939898cf0c7c7f04a6b94d601fc63357258e2e5c8e02a827cada3124cb68827c94df29bc03f8c6aae1f1eacb874dc99b92211c6e357219a86211c6a0571f96e6211c5ba571da44a0d6cb80571b9c1a211c70553878b8205ea682c3a908b2100c1a884aa962324b493480ff0436) (q (ReplayFast.packedGroup 6 0x3f3c79a97c705a21c1c7e98fc309fa1cac03181db011651be43c89530e9535c66b88fcaa87f438418b9120a8733a7c18b8eaaa853445418b90d6a83f548c82c5409a1b60c5c88e53f5adea441a9f3c72b25414f462f487d6a6ab416486885ef007e219c4c353399ec20c647a94f6580963d9294ac0330a865ce280ecab101be2962552c54302862a926b7c74d298e022a56ccd77262a0f7c37d871d1add290eac5874c9477290c06e80df1475290e52180d915b135bebe3803300aa35bc13a82a705a23ee418c911d222a35cc865872b00c61d344b58971121e21dc26280dd01113ee686e90db21ae42f4b9d84fd0e565ef2559cab301b203745dd4d73a23a13f488a4d6f80aa35bc6b98d710e3a09e416f9105101a442a6b9d3150e2e1c746b94d6f863235bc87093150e2e35926b9d121101a44726b8d1071adf0c648694d699016204488f4d65901a436a559cab301be296a6b0c78d1ab9357eb83874e9abb352c07a8d0c8f8f1f1c1dc4d5387c2124a6a5cd4b063e0c648674d4ba1ba0c448764d0d9f8e3f541898fc48caf03fc0f980d906f2052c446888f27ea229432b4cd390a637fa089c23502252ff611a8c42973b193c2e19471282d2cb611e97fe95171c3c263943904cd177e2ef8c0094e70164a8149ef99361a0c17c41138226587a4f6c695032a11d4057486f80fe16b40a4473f81ba1dfc2a6464b8a5e595a265c1950be5003e6b897771ae2003c6b788531aa608fc6b78d71099635945ce8ca3165a4b744a288ad032a10ac9b08d0d2ffe352a2efc93d125a5022265cd71001e5fec939823f283e354a007c9ed13de2a2c00785a30bbe4cf46b498090b6e16d4b8598151aba357c29884e52e02132c32587910d425fac94a85230ae61c643b4873124b201a405e86f92caa4cc43de81832e81177e6b297fb1ae2328c596863b27a22e7434a81950bea25044d38945115a003c2d18a8b2672081441880d101b61df46af869f243a15dc6ae85310b5a3582283c6952df5003ea1497fb173a328c5968a8b001e352c0fa85071f72177c6b0921d1aba01fc39f823717fa06f4a1e865f27b2201c6b7473f973a07d49e88ca3165a49cc4cf8d648bbf1a7c2df93d11516328c5968b9d267a1b0c6b2823718922ff2283cb9d001e352c0fa97fb27a2328c5968a8b1abe036c2838d650bbe21bc45188a924d222440a4981901f62ff439f935527ca35846698d7313531eac459d4c127cd21be5ce80db301d177e5ce8ca3165a2a2c9e8800f1a9607d46af85071aca036cbfd807f1aba177c0c68c95097e35c4a4088a912525adcb1c933c8bbf5fec5458ca3165a01fc6ae8b9d27a2003c6a581f51abe141c6b2981917fa60742ef4507832a18ecab2400f90de5fec5ce8a8b19462cb49e88a7317fa31246b281bd1f7226a400788b3121622840ef818d192a1e4425f8d5d0a0e20446b749a99516328c596807f13513ee66518b2d0c8a26a690e8d5c801f5fec5ce8a8b19462cb49e88c491aca1a7432481f3037a50f410a8d6101f603f42df92252496003c669486f973a2a2c6518b2d27a229cc5fe8c491aca07cc0de97fb1abe21bc6ae864500fe26a462cc0db0d3a19249a788a71142077c0c68b4b2d623ce24d4cb9d19462cb4232934f1a1a229c0c9946e90df2a2c5ce8d5f01b61a645398bfd2ff650946b880f50f1a26a46b085c320391cfe06d9489111a50fa2efcca3165a2a2c03e8c5900f6357c5ce93d118923594bfd886f01b607cc97c88a3291235842e1873f2d6613942ef80f10bfe3ee2c0eca8b173a357c06d8ca3165a07cc0de80fb042a22c445a88a511224be40ed814894e75fec9e88b9d19462cb45458237240e06ec6b8869b303a35940ca863b0bea29cc4a2807f115a35749808d5f01b60812c0ed8192ff5016e0d6805aa76f0074078486f973a036c34c81f319462cb40de96071f3a12fc0c693b725f222c4454886f042a24a46b080fb0a9614b4910581b8b7e15ca103c695032a081ac0ac5b70b6a6052c0cc23724e5605e2d1933c90df22a449488a71216328c5968b9d2d6e357c3008d5d0c8a01fc2d6886ead6f1a6406d96b6a7a3202c6b74505a7a206340ef880d0a0960566af86011ab9604e9349430b01360242db8d5cb02308ecbd34ca3994635cc6b888451add50b632187cd2859603ea408d70b01b02640f6580b838a08bc114580781fa601ac04c5b52e1648946af5807892e0862bfcc45908be07fcab857f599465fe46b94ca399465fd46a994b52ff55fd6c0397f51ad1601e6519805838a08c496686730449600e07d87ab2cf950960f980db0b525092bd7d4891145328e65194299aa635c4a0fc8531add328ebd78d69173a2ff40f98d712c2e35946518d0d283e35ba651d7af1ad208f4966869f1abe585c6b285db2f4e168c3388b9d1ae21a6c5fe81f30d565ffc6a5881930062a2ca5585c7194635746b080df098214bca14922cb0072e7406d94812ffa228c66994891ac260063d5883eafff119425657fda8a622bca4057fbaeee35c2bfac8551ae15ebebfa8d6e8a731dcc29c5369a6d25ebabfcc8471ae15fde29e8830afeb21446b857f38ac2542ab45c7212d153d161ec8f44afe3096412a8402ae731c04b9c57ef83fa59dabf6d1a122f60cf482552a1a5420a1abf5c6a1099615c2bf4c125107619fc34185a10c5a) (ReplayFast.packedGroup 6 0x97c853877d1a96343402890d31aa64384382850f1ea6416401a851521ae4adcb76856b0bd25b441de83d321a205fc3dd81db0336225444e97950daa42f43eb82d51ac9145601a82a704be429c3be8d4b1a1a01448698d5321c21c142f78515122e21e40ed88672982434427e83d321b640b638b94508a2b00d412f90a70efa352c686805121a6354c870870525564c5c27e877f21b61c5c13e83bd07a6076c3ec90d08a1f097c853877d0096575486d86fd0a1e352c8678d0d21a6354c8708515054e0b4c85e872b101a1d244b492f32e9640b4750c151283514560258d5321c2352c68695d521b64a3413a90d7077a0f4c1ef90d120b21eec02185ef101a219c940931709ee14ec86c81691ab9143e12f90a72baa436c37e804b0efa44c47b282dd0e421c8c87090d7086e35c47e283d307be4d5221bc1672671097e18e8317219e0c847e292371ea6059c0238ea10efa50e49fa8437077a143c00280450082097ca14905907c60f5407a80ef287e434400e80250f761ccca04880d21be13c430085150e9e06c44b481d503c6028c979931125824a6c1f996972179437e00e819d014e0b5c0ea90bd0f8f0fdc960473385c6145c0ce450f886e0ef418e8317219e0c847e292371ea6059c0238ea10e121df4a1c87c720b203d4077941b0a76007481692ed21b60b8c0ce80d309e2147c28e850f255a48940f1873321b2245494888c312725e4c85e95bd054244bc1ac90df0b025c6c2dc52ed8efa4fd421b83170f8e41641f1943f07aa43443dd83211f8a48dc7a98047063a433c0b380ef077a1c24162880d04d222ec46292f32622254c94d90bd05ae1d3c715c4f103391f1e21b83bd062e48dc7a983211f8a0c7486787090efa063497688bb118a4bcc4a987c728120b14a4684f11c561d2aa46d48d283d55de0539503803a03baa46c2d7217a059c02380ef017a40b4033937907f64352a0fc167008e4ce60ce80ee8f8f1c2418b831d219e0c847e292371ea6096c21b83bd25da230c48a81670efa0b8c3e397dd255b0c5c91b8f530e12096c3be84f10a2e147499c90d90a8213123e3c047015a034c278851701e64ce42b7c53b098910de12d831d062e433c1908fc5246e3d4c384877d28724fd421b941f00820f2c2b790d90f8e4ab499c854125da230c48a84c928e317a43f152ed82ce011c1349793054e0b1485e90db2b7a01b4a3581c90152147c0f552ad8796010495682692f260b1485e90db2b7a51ac9769566a55b0f2c0b380471d4222ec98880f501de11b42b591ff087e113c86a90d107ea25ca3e3c77d0f8e50fa715c7270e561ca485e90df00da0b5c69cc35905411f1e3be8709062e0c7486783211f8a48dc7a984370ade507c1e58167008e3a84a1c93f501ea03bc3e3856b23fe11b422790d521a2202c1fa8e2a8f8f0c5c1908fc5063a433c91b8f5302ce03d402380ef0a6a1df412d93390ae217bc350882d1a7115bea0f804102ce011c750943927ea096c2b7943f01ea03bc29d85610aca00948ff93390bde4c5c43390d1089e1f1a2b7c167008e507c1e580411d4250e49fa80f501de15948ff87bf08da1f8421f844f0e264354868940907ea0b142b78972886f0c7418b90cf06423f1491b8f5302ce011c75087090efa50e49fa825b01ea03bc29d8025036e06bc2f486a103aa47fc956856126720114264846f08da244c24e96ff1046113c47d90d521a20fd41df948d086d4ab618b83211f8a48dc7a98047063a433c0b3877d01de03d4350941b205a14d438485712fd617fc0ce943f054e0b8c16b9409217a2034395806725420d1c86a5237862e0c847e2831d219e1c243be825b00f600dc91b933905864ab4a389059009e55dc86c97ab09f22454a8188c301ea03bc13480250a6a0f340db85710bfa4382abbc04f02de03d4077853b0aca00940db81af0bd2193426481ef1e9a24540e488c32ae209a41df90d0a55b096c161877d246e4ce401b831706423f1418e90cf0e124fd41de96f31176230446192f311f6264c48a97ab21b205bca9184c52e7213c486d957720b2013c1f183d5283650fc868902d255a017c3ae82d9217a0fdc1418433064a12741c95577877a4c5c870871307ae43440bf9795217a559616c875aaa4714ec07a5503826605540b7902d21b2017cabb97aaa46f1df41619503246e076ca0f530382fe575a91bc77d27ea0c5c1908fc50586540c029803700f61c24b0f8269117623044c992ad21c20f8c91b52ada622075498183d521a24ab42f481b102fa5e7c1fa90d4a55b1eec956530383aa06cc0d785e902fa061c86887bb26065e7aa81c31706423f14029803700f60c7486787090efa559482c95232c3e09a446188772a060212b0fc3bd246e0f34a1f523780a617fc22281b70366070c91b5565862e0c847e2831d219e1c24ab283bd28e15596029803704d2230c43b9503010a548e099805301ea506c2b0902d027a4362a81c05f205a234e05e88d2a983022c000805f0266506c816547183b60f2c0c6807b03d22c7299cd429216135ce9788d770e42124ca2882a70062016402594711a964ce4be382d12982437483391151ae64474b3690cb049e02dc25a872b00c6022c43892f310b2536c0bf83f324f243eaa60c31920b2435c86d90bd09fa5cec0ed80632913245c43c808aa8e30a9c7d68d0d1faa))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c8548f551aa60b4c2ee90ef217e20343958a4324d9018644e850f06320c4c12f80610da21cac2b790a91f8e42fc02882d31aa63d548778515077a0f3c1e1945120b6438c36f818723f60ffc0db81af0c9a07ba2b7c0610e561b4444e850f0632097c3f98d650ade0b447e180511aa6433428a83bd079e0f0ca28905721821b7c0c391fb036e06bc32694188adf097c28783130eca0c6444e80610ade1cac6b2805f01761b441538707049e3f042c384c52f5617ae29d85b9ae1a42ca2c3c4b5121a245c42c887902fa022c0ea81db20aa013c0d783bd07c6145485d456f8e521cac15387070ade35942c38fc12052429485c815500e20d5ca6f857d0b2242cc2a097ab122a4a444be897112721e043a788510b71161e39582d11f860e7c815456f8e561b448548fc7205e177485f825300a202f403884b71aa643bc28a83bd079e0f0ca28905b21c61b840c3802e80c30a9c44e87070a1e0c64189825f1a9601848548fc70bba014425b8d5321de2034bdf874d20b625ac1ef923680c3352c2c382a7113a1c1c287831900c20b447508fc320561d3402880bd02aa25ac079890f0add018612f8d4b0b0e359415387070a1e0c643b28313049e3f0481490a502aa01c41ab94df00c21314032c9152a0d01862be8fc1205202f474a8e990e0e12d429d85410a5642cc3a590550b2225a44b5897103b642e44a886d9121e21dc00080650f2e131c045814b0fe217ac03089471119352e153865d0e0e143c18c825f24da352c4b58971121e21dc262853b1e7e359402f808902663d4416880f51f813d4607a8fc29e7f0a9c287831304be42a485f8d6105a604ccad68f549a970a9c6a54ea185a23f0c40680511aa643326b2c7f31ea20b447a747f385ae0b74852465d8e0e56322c3c2a70b0e2bc428783190626097c25b85dd05ba3f048148617808e059ca0d45dda1523f1c817804b1d41161e15387070a1e0c643b28313049e097c179833d067e060425b874b12d6243c262853b0a82161c6b08fc702d243a22c3c2dd1f8240a4023816727bd12de7a78f551e6a3cfc1cfc05111a5060638384b500c6352c4b4896b12e24bcc36c8859121e21dca6d85dd2f565ce4263808b011206fc1cf87f30a7a18ec0c7814b111a224449681810b0e197425b86169a971c1c3a5489d8e0e143c189825f0efa42b46b890e500a2227415382dd05be0b447ac9105218600e427e80630e562bc419e9031017a0554079853b2e72243448a891725e625c443c94db0e9a107c0454af18e5613f4383958d12c922763be825f215a35c4028850f0626439413a95db2cde441444e905f22160ef44068af11a73010c3838ad92502245436889710e8d338615c8c7a913b0c4c872966f2216014413c86db2bb6441413a83bd07b243c444e8af189e213f421b8f58913b1eec406831321ca1c1c28a8f59113a1d3c3a382b90e52430c884806d1a7122763dd880d0e0e1b564b5895719c11456406870700720b3c6af84c50efe1f5498e874e8a1f145486b87070a1e13c412f90a70efa1b546a590e121a6227413a92fd00aa012c38b90591ea657ec86d83cf059e076c5784d4b9ae61c8444e827900a235c236ad0d3054e145486b87070a1e13c412f90a70efa227436a8d732f8e44c416890e121b63d4c85e880d0e563ee43a697bf1f8a25ac82c8051246d1b5612f90a70a2a435c383850f09e22274153877d1a9634340288d5321c2514438b90db101a1d3c4b5890f15b2416436a8f530142028c6ae860103652b6602192aa913b22741ef804320b1145628784f104be429c3918059251a09f415383bd0a2a3d4caea82d321b642f437e872b0e96434c4b48d5307a64bcc98890e121a21eec94d451584be429c02c851521c2354c869451584be429c02c8723251a0a9c28784f10efa145485e82d105aa352c86d8d0d101a434c3a7931512e2416443b803503b6530228ac25f214e0164391827d077a4a34153850f09e2018c28a9059006a076c04588710f8e43441e990d28f8f05fcbca451584be429c39190ce8a1f097c853877d0a1e3d4c28a8d65054e0b7c16890db217a2b6486b87230f8e433e98a90d28f8f0164391827d219e438440684db256e1a84302905903b62d4427f90d90ac235c41e990d102fe1f1a867c3bd00b21c8c26d85e9088a0f6c82c90d1006a076c0bf97a12f2a225256cc51504be429c6b282df21b60b4485e872b0a1e1bf4153877d21a63d4c27e8039097e22746b990e1219e203402a8ad90e9a3f144b59237921e1b5244ec3df07c24164870889d2555359628a850f1ea6097c853877d251a435c38380391aca436c38b97c72bb609e46b88fc500aa0f842a3905921c2227498b4d6584be429c6b2805504ea0f7c8694d658a1e3d4c12f90a7251a435c27e80390e0e1df482c8d651ae23f14b9d889d25e2433c87050df80c61cac15d8288a19f41647a981e903b60f3c589489d87c243842f7889c9acb4a3486b870700a259bc13a90e10bde4aac869889d87a6219c86845158a1e3d4c12f90a70efa352c8678d0d00a2434c28a95db251a09d486d90d707be13f4166905903d2076c579451584be429c3be8d4b1a1a01448698d5321c21c142878f53054e145498a83df0e2e1c8c86d90d709fa1b5448a89710ad11b5601c84fd098e5ce42f4853b036e00942954515854e) (ReplayFast.packedGroup 6 0x1ac05281d503c607240e190552b7a010c85284c500ce0cf448689132562216444c82ff02fe10fc85583b307ae0eec1de90bb2e921ee40cf9281129e2674a408801101e1cbc48c40c384be00c485a850f113a0c4c85483191f82018428e851f05c6011c0b3877d072e42bc07981eb01ea03bc01280c32fd606dc1ea83e308ca42ac85d8441105a3662079c167008e034c077406185c6507a018c89d0e0e12fc25a850f06321d94189825f006213c427e84f700c2093c25b90a91f823d3c85980f3009e03d4077941b0aca007401280b1033a40a405382a71aca0cf403381e70e560a1c46492cb129a0bfc21f84c307c611b2261d0bb1e9a1eec0db83d5215512de02a8d7707be12dc7e38f5521d205a407a80ef0aca007401280a7036e079c7a644b787be35dc02a91311e6a3d74079843781ea03bc2b28025036e06bc145c64d1e99018601884fd09e2227428783190626097c03090551e923eb482d82dd009644c4b488167015a02a41e99069281a01b40e3905d101a415c20482b907ee316a030c03109ee13f4278889d097e12d428783190626097c021806121523f047a780f3008e0a2c21b90ab07ae42ecba482f3101a12dc054806d19c2429225bc3191f823d3c023831321520a9c6b2856f0e561c1c951443782fe3d3c023824f01de506c058819d20520a9c6b280670e5621a4467926c871b4c4497982a71aca1cac1fb828505e225ca145c25f0a1e0c640308fc1006213f47a7804709ee0c4c85480f3008613c438384bf051620441c683c121561f043f180f50bd23d3c29d94f1099202b4053890d054e359403492f30e5649b4814438d86320c4c3b294711f8213f427b90a901e613dc27e8707097e34dc5428c95029e34f4448895d0c7a1a34345954312221322145d0a91f8203cc85d97490719018601884f709fa1c1c25f850f06320c4c3be80611ae60a2c2f784371f8e3d5487492ff02d2203415382d31aba42fc29d872b262e24544b88748886f0a2c8988f3501e60e3640683cf1a6e0bce30486a101e90a2e87791311ec5018601884fd09e22274287831906260f8403090ef1ec63f6416e804b086d01862f7889d07a60ef4021803109ee13f427887070a1e0c64030828b1e6a3f447e482dd02ea219c05684c903aa1dfc845428b901a17bc02880f3039e3d5c16e80a9015a4c34036864d19c243020e7c5ef00861c1c0c0c8672a461322079c16702de3d72030c5ef008600c427b84fd0e0e143c18c83130efa3f1c7aa90e921c605a44338d5d0a761322018c89d0a1e0c64189825f00c200c48548fc700a24bfc6a983bd07be43bc0c0905a8063018444e850f0eca093c01880f3064a073c02892ff2cde09e41de83df07a61b6c1798617096e1454261872b00ce0e3487e83f705721974145438d8e0e12d40c0905d0f7620341c6451582ce01b4a3582a301520724953438d8e560ae49ce42f38062227403081cf25fe0f4c1ef83bd2cde0bcc28a8f6285e700c444e8061039e4bfc1ef83bd2cde143c079832505e6161c26142f380c200c40e7966f113a4bfc1de83df07a60bcc28a906885e7018401881cf2cde227497f83bd07be0bcc25b805f0a1e02ec079835900720f4c38384b5049e0e3487e912302fe0b3c3949462871b00c444e8061039e4bfc1e983df077a14520e7c50f113a018401880f3064a1c1c18c87650efa0e346b9827522623f6402a8f351f5a2b6448692f312a225947e183591f9a21f47eb40f3863203cc0e7838d04ea44c497e80131e6a1b6c1508fc30b0f0aec578438d877a0f7c1f08fad03023f620e7c0f304a61d0c25f805125fe59bc13c83bd07be0f4c3708587077a1d0c6b4941b01ea2a0467484b7039e48946788be681e7094c3a1831905e203cc02892ff2cde09e41de83df07a61b842dc838d08ca35a4a0d8a95096e073c07e8c088b731d0c25f858782ce05bc29281e90a2a41a47b181db059e2bca28ac80d1a723d2482e87bb0a29130e82b8181219912de81a90250303203469c40f39f9a0cec1a183411f863f5cac38fa080630184287831904be3f040c090a505e600c4bd285870e8603cc150873b096d03ce25f8013003a01b4079816f216614942a08ce4896f42bc26184b68b0f130c1928359215e12de85c84b70a8216e225bc707096e1312261c0391e9e059c07a403184be2274030850f06323f040c090a505e640a4383853b0b0e0c941ac90af217212dc26284c3006200e402185e91e9e41540b3806d28d602a40f1922501de08a401281b707c642ec4069262896f1d9425b890c8b0f14ec287825f00c20c647e08181214a0bcc81485870266059c7a7803900be5ce448b8879059e02222eed7a5087e0bfa2c3c061072112de4a8887c85e705541ab83908303143c18c87650626093c12f872b096e161c7a782bb0cba2bc493682f3067e06022c3c25f0a1e0c647e0816706323f04023872b05721974936856fa83640a225bc72b04be143c18c8fc1113a1c1c018803900863d3c82a816701ea03bca0d853b004a40a415c858680c32274383850f0632097c1538061006200e4021856f1aca1cac25b8fc11e9e41540b380f501de506c29d80252052161e93688c911a2243c4a984c30e9a17a440681b707c642ea25bc56f1aca1cac153870706320c4c16e8d53096e3d8c936880d148515be15387070632)) (q (ReplayFast.packedGroup 6 0x3d407790290ad600740128027017e47fc0618f4f074635941c6819d217213c439483450e8e574490843a38e560ae4951438d9aca429417ac3592b49030e29d86fd09723a6c74b84ff059e04f4061874f214a25c443b893b00025e8c2dd81d503b642e42be905506b21cec91d81b10f6e13447cc42f384be143c0f390ad062642a418c8fc1006242c417980f32166014c46980ef20521ccc7a7813d06323f0407a853b21560ef43b282f507c642ec38287bb105a1f544c9897b0f010bd67a7905503d2076c52442f381e60f541eb82f3216a42ec82a90b300a6234c41680ef20521ccc7a781e903b604f452642f381e642cc1eb90bb0e0a0f541de80530eca20b407a80ef0a761e044bc896d13220bcc3ea82a7059e1b447a78e2b0e8d0bce3a7874909fe1c9c3958f4f1aca145485241e78062143c18c831303ce0bd48738fcf00a2354c88b95f322262034179911102de0e3483083a307a643d40bf87bb079e1c141d98ce307490ece1fa910c874701446a9911702de0e3483083cf2be6444c40691311eb607a40ed8b1e871b01446a983df086d0bce18990e706323f3caf9911300a2354c88b870505e60f7c46992ff226240cc1688f5b218a13fc06142f38626439c18c8fcf2be6444c0288d53222e20343829061079e0bcc97f827907a61b6c87a87bb02fe0e347ad8515218a1cac15c83b2871b0b3c1d142f386323f3c0288d53222e41841e785a30626439caf99113054e0b741688f5b03d2149486284ff03b62c4c1e982f285eb079c28783190626097c3918059251a4c5413e8d53054e0ef41e982f51f8e43bc82d90e30e0a1eec0bf838d21d212dc87582e105aa3d5485f81db006a1f1c0318871112a022c0cd84f10bd25bb225bc17f0f761c14153880d07463d5416990bf0e560ece1fb8749074a4a944b543a3901a13fc0ed874f12d225bc98888fb260610f421f931a871b0164391827d077a4a34153856126f64adca00957b1ac243ac27885e91eaa04cc40687d703b6000443b899485eb0164391827d07a64a341538d53262a0c647b282df05a20bd41d180f31e6a3f4c7ec8fad1f920e347e143a3a23243dc88d8f6d20c6431c1c6c3f7101a076c0bf92c085eb4a3416882df0e463d9402c827d07a60ef41538d53262a1d9417a9065223e43e47af90c903b600d40bf87050f8e018c1fb897510e2225404292c10116066c2d987cd0f010bd694682d10e463d9402c827d07a60ef41538d53262a0c6437e82f51aca3a8486690c109fe1d3c3dd86d485eb1bf4153872b05e63d247b18f57101a0e3494f42f38e5613fc031975312d225c4979887705120fdc0e7905c83cf00c428783130efa35c488090e50e464a347b29451054e0b7c1688f59220a430c395806301e6440c27f975312d225c4979887705120fdc87883d920be073e0ed8035011503ce0b7856101e9030e39582bb0e96562c936406182de0e5a018c06100f600c444e850f0626097c06190a9216a03cc82a81e903b6073c0f390a505b22c7457b842916e1079e0e7905503b60c647e08313215200e438384bf096a018c15b81e7216613e4a4497aa83cf41540ed816f03ce42ac17a90bb2e920bcc1e78b1885eb1c4c3e087e083cf0adc0ed817f0782079c47b82f4839f41540ed83191f820c4c85480390e0e12d41de81cf07ae1c4c855817f03ce23dc48697ab216605bc07a853b098a13c4ab290a5056e0bd6127806307ee10cc24e8393064a0a0c46492a5112e0bd41d041e7833e40a499290a5056e5e520e7c3191f820c4c85484bf2e92073c25f974921760ef482a81db06323f0418990a90072244c48b889910f2066c00583a303ce0bca1d1c82d16d103ce018825f018642d428783191f820c4c8548061113a0ecc1ea83e321760ef418990a906323f0402788d32052017c079803900f61c1c85587bb096e03d429d83a3099213142f484f103621d7416c90a513860fdc65143a38f76243498883a3215d12de02780390e0e04cc0b790b309f25eac4898917132621e4043808903aa10c49e881b08767013c46980f30eca06dc2f481cf121a4ac40f141e7826605bc04384f92165078e81480bb0bba11b20e7c0390e0e5eac2f584c8833f093c05d805f10b103ce01c8707096a093c012817d01de05540b79029216602ec02f947d2f55030e030803900f600c444e87070a1e0c6418980c321d63f4c0288d53223e03cc98a83df0dbe4bfc15382d12192067c87c83c307ee073c0d98f97035e17a429d817d09925da448641cfa19243e41fb911f078601ec25f95fb1386341c27c911902de03d40778565004a0a2c0db419f830e47ec0d793fb25b503ce0288d53223e00e403d906503d2076c1e780f321f20f4c6b48b1e81e717bc38380f28187018401c889d0e0e143c18c83130efa1c5c98a819f1a1a3eb4be381db077a0f841e98fd91f9217bc845817f0185067e38b931500721c1c02895db28a2354c16f83bd07a6416c87790e303b617bc079c17f0fb2030e3bf978880c300c444e850f06320c4c03080c31eaa3cd4af98f5e8187575402590eb1fa6354c8988167223e0f7c1e99065039e43e2030c25f0a1e0c4c18c90a91f823d3c0b380472836097c01890b50a1e1d94383889d062642a418c8fc100c21474859854109e20b8c02381671d2a3a6425f84b5049e40a405d80c30376) (q (ReplayFast.packedGroup 6 0x5cf2578c5a5158d2b660de96aa958f1a5c2ed84c10c6e509c491893d0a9220b42f8438d8b4e0e3255ac64d0c0529c635981fd28cd20d611e801b005a55cc41a81b694871a74aff489f8c9a227a4edd06f078257f24ecc2e12ec1270e9fa90ac933b1acc0e89632932b18dc9ae46778cf619dc31847838ec61c243c1928b2b01264e4c9831b062a46324c9cffd061e3fca4c8c76f2b0525363e687328f3f2b1c61b80ff1c191e76405894c8d9f1e74367879e92f71a3caf747d5837a1f524b3c0df01b22ad24aec16d01e925664058959102245ac18d902092b320448e2494f8e321be24a6d5e51c5125261ab92fa927f38bc49dc8531c6124e602a83df04e924861e696da92231c8493040f18ac203c22a7c6a70a5e252c2a7490781be037452848f583ea191426080db032a266a479c1ab25d523be0ca81931991236e9a5934291b30934396896691af0b949c982ee917322843eb48b7802a09f244fc1ab0c0d22762328d0491370d6c1c94893a32e43ca2a7c9230a9d21ae0278f95036120d623292e08d5301fc32181bd10224f6225bccc1096e211466144b7896e3312330c65f11261984a1e460f8d3207cc354852f0b524efca1e88b90c1e22c441a8948905f07ccbd792f88faf191491f44b7829612dc65445f5928e24f4b5e45dd8d2e5092276c8b1114a4d3a10ec5dd273607a20a5d461296a1274276836f043a08fc11e9233267a168c6608bdf171e2c042188c47070a325c53c81bd03e6518407e8215116a22440a6814b00fe036c656921d19610876660946124e632ec27694b51016204c5ef87d70bea1b0436286710d0e1a7c5c7937f03e6003c20f841d03822c04623838b070a174464b8a710146124410e81e918a622c22fac7d70bea518430e861f0ca22c0420f8431001e311c9bf96c50816208414a87b08faf5184a5a8bdf101649cc65d87d7001e4dfc33896ff16021ccc5c747d7a8c217d43d58c97296a2f7c40592731976107c2488b010ca25e9c5c78a910b8607cc6568cb127c25af22fad461296a2f7c409880b102249cc65d85db09da487cb31800f083e10745808c472dfe5e9c1c586710d0e1a7c2d1883b0c5e18aca0693fb2fce063403d8cad0ba217d449f893d196a526465244ed998213b4b3187d71602203e20f800e900b187441d47fd8d3e5bfa3ebd461047a12c2276d461296a1ff427687ab192e2f7c53c80fd0fae194411e97a7171e2a442c880f51962036c7d047d7a8c252d43fe84ed0f56325c6608bdf14f203f44ec89db10161274580841f0856003c64f82fd26fe511465386710962122c3eb92330b221f7482944ed99825184a5a8bdf1026201453c8cb901fe203c58081bd083e003c17e8ca703ee0854276865f243a32b2407d4612dfe1a7c27647fda8c21fce11f84b08fe3171cc0847d9aa02124a3ebd461267a48cc36147d58c8a01fc9ec47bf8d2a49d23dcc69901b607cca3f92048ab34c242ac408d8c6e13042d284e101191ede09997328e8f036cbfe473383e6267a397c3532eb9085e0f984e3115e085a393d21308c51c1686482c521491b9e1f092f083bf227c0ef46d9abea0fa236bc6e70ffa0ee420346d580924f12368c0392e711ade11c94048d1b5f347b9468b842a256430686b68cbb12442dc45eb8c62165e2cb822a8bbb015c26b45b98d365d122b7c8b727e515a60f9935c8ab708fca5c451f846e310a28ac2331935143e34a972e896f12dc66144ed971e29e46588cb909871a64a1244b790a6330221bc19321250ece2388ca0874f16b403f8920871b1a2c35b425f80be13f404494c70e9d079e1e1979e83c71da461f408789da04b2018c25f0a1e0c4c18c803103ce42b485490b1010e078a179c56126f5084eb3187fb06b259aa0f1cfc100a63a6c74b876511a603cc236846f2052078c859843f093a02ec46d88d9215e534cbd28889120e084c07a80ef0ad6156c8ff844f1046209c85583f5093220dc85c800f08064c4c1ac873b0b361eda109cfc11d2a3a64099816707123d3c5f28cff1722017c109882b105e082c08388a30afe252a061c05325bd021e12f850f0632079c7e080312162014c18990a9215a03cc85980c30266059c0aa8f4f20520bcc043843f08d5093e408874e833f1c549f140878176017c3b2808721760e9c1d990b9086e067c127887125620bfc192833d071a42920cfc2b7033e0d64852424f886e021404481db049e415485283d524de42aa21bc3bd000a00d482a83d52bae42aa1d9c0bb068a1604bcd82fe871b067c127838d011242d443c880d12a61d3a1d3c0bb0eca23d4964895311b20bfc192833d214a067c127838d0ad242d21c6c2d9071d093e27884ff216a1c54ab2419f854e0e3a043c0bb00be0ef412783d707c642ac82a817f03b600d41c688d705fe0c941a2833d217242940cf88f310ee21ac042808703360b3c27885e92f5a42d20cfc05f07420e9c1f986d72b6e067c153887101090e3647788610dae0e9a179c38908ca42bcbd28cd719fe110441690ab07ae42ea061c3bd04be143c18c81e71f8200c48588053062642a48568e9b1d2e030c07a80ef0ad647fc8578811101642d485d87150e660f5c3df83e30fbe3d3c85590550bd2076c01a83f50882226a061c1e704be143c18990a906323f0401890b101e642cc17990b50dfa014c74d8e9711a6) (ReplayFast.packedGroup 6 0x15c64e8fc1205e3be264eceef13f2398c33c866d1dea15e41908c9ca05f27e42f081b303aa179c0db80491c7a0b0c02b8eef0e1e40d4731803d04d2230447d846f093a202c21e49f9877a0f2c1e683bf1d063be477390331de60b1481a8e630bce216c8178eef13f238f281ac04f2eb127e67e08ef520663bcc27e832113f140ce38987e6a05f17842f3804907ba06da810c5e1262e17bc2a18abd02e63bc250fc5e10bce012481040b99de2178407080e9016602e42a38a1f1cee058455e44d78cf21784336811f09ad40ae13f86230c4a102c776902987f6003a812c067068e0a0a221c0470bc6179c05e8442a04307940d84ff58bc2179c49a45bb9d0e076c721445b898a116c2dd4fe58e5a567c3cdd6eb0f353f6e3e388709faf1604acf88cf1112041a7e9d1bb1ff60c648c54fc99f920c6c18f8311226d3f267e48fe5061e3fd27e4c313063a3f6a7e3c7e32e222a1c1bc8d1a9f870c6c18f8ecc9eef0f34bf04dad9eee36b27e0c7190fcd3ee636d86dd0f5d3ed62db8dca8047008c01481269f5b18dc94e4fa1831a30027cace2f1f0321247164c418ca6028c6204aa583e649aa357c4f91549164e35786210b261a127bbccd31bf93db606381269ec7524483883cd21353d7e5ea87d3178d3d6e7ad8d3e9ebb007c01281269eb734644298d409eaf0cfcad349f98a8e27e27aac0330286022217ac2d705e93d4e80a9163064247ca7a8c18703613d3e0fe94429e931f34b5e4f3f89fa131a79ac5cb14f1325e05e81570b2201c464b49898dfa1ca44c493ab0e953a864119282802301040084dc9828e372274dc23302193a6601c97509d2b00e4bb34e2b84aa53fa4fcc04513f138a601995aa8c971a5c325408d8d2202324e6c645139937ce049962a951701145454d7383925b0a265c63b09952d2e3248b4a9acb1feca4b4d618e0e5eaa50cc70f1431248616189209a931da47ba4d0782ae5fca682c1512d1d141e31d85068157012c0554cc58f7a5e0a661c68f1be5033606696b88ef303343bc4ca7a6b204a262ec35d25f61b94ac1429bafe20a6a2c1c6a70b052d8ea2296628a1306ac2844a218402494250fc691272128762418d48943301142644a0d83ee514c2459368941707ccb664a09808e506a500cc67096d27f602380c102d203ba4fdc1db011527e638794cd04cd0bd603682f493ef0d8cac344d38d42134a4fac5d12c0217524f9d18324aa461a4f5c9eb242e0b2c1648f7693d70ac415c82b71f01279e4f382ab05620ae48a149e793ce0af4162917293cf4494165912a8b4f169c55b4227a5fa09d436e8015061507eebae830503f6089a4f2c7cf2fa9271e7df83c31f69192e2d4864a937f29b463f9591170e31fc57b8c5b18b926ee1b09592936b4cac21947f783a21fda4d7d0a5077e430244fd10f21f6437466790ca906b481c3178842905f1eacbf441258f56049445946e9836e00bc0e389ac825328bc0948ca7140919ae3e587cd113e2af2094c1290a3f28bc6618a2482531bcc37081290fbe328c37986e102521f8425c87df192a0f740c6866b08ca290c34e86490dd21af428f8a2f143220bc2e494af137e282c32189cc905f168c4e3851f145e2864a57882f141d04a65198a19145e147c4d789f500460844014960302521f3441a89b501fe40d411e9520906b28bc28f866b138e26bc4fa96030972581c41a87cd1a0926be25c96070a3e271c3358a2f003600b44d7823d1376287c4228a21165a4f040db940c937712e4b0389c70cd62864517851f135e20d435385db0c7226ec27089e513e61fbc0e08947127a4cdc59689ea93cb28bc28f866b138e26bc25c89bb0c7208f40f987cd26ba445c26089e50ffa279a4f2cb2d0cd526ee31c81f3141a4d7459689e4935f12e4b03801b005a06c44fb89bb198a28240ca8c4920d208fc4d749f78972581c66489f51466006c25c9607005a06c4b4a89bf037a06549b8909f09fa42824fac4b92c0e28722fac6390bb61a9c27085f4939b16b45b1466b8cd627e228fc51f0cd628bc4e68d0713ee27d44fe884513f527d6a5a89f48a3f341c51289cd1402147c6b0882305f13586517925f146528065178a012a4128ae31793c0940327346b096151a0e28bc45f8a0110a628aa6b0c9cd1a0e28bc33589f71aba27d64fa885313f53576aa086732dfd352e7a683e50c0534e6b4e81af0c11343625c801b005a06bcb4e8606998b33145044aa783fa4f043178aa69a0f330c51746e98dde1ba490f845909560d543d84d05936a31244df4ce5847e52aa671c1f3043133860c69708996b1bbc37087892c091a2e0fe97b88c171a3c0f985af01fe182ca87868a8cd719ac5174ca3847e49ca563c52f158d28d611f94a68cd7330c6518a190972289433589c7137e07d45198845146a52d44e692d1143a3254939818d047e4d844da88a324d2314a335c23d0ca2585cb7f97a70d3e19ac2d189c71466287450789cd0a5e17745638cb51415335e0e294b68fff08e4258466b8ce619ac9ed8c9b0ffd28564228a14999328743e68a32998b1f345064cc390a228ca65ad77b1369329e4298a3299475f6450247ff838a1ffa650cc951aee581a64fc2f903a25e4264bc3630255316e0fa868f25c60364a984c5383ee59a24edc9db078641ba58cd53d096d264e4c9913f226a0c447f14af3af92)))) (q (q (ReplayFast.packedGroup 6 0x19e42f0866d05ba07742218e6307f23a0c7b295d5251a1c743908ef31dde15e477a8ef9101a17bc2a38dec87f3002c75a81dd00d20b740ad94951d3d07760058eb505ba077449c8ee883bb3a0c73b800b1d6a012c16e82530cfa19e42f185e10bce18843128f652baa4a343908ef31dde3be42f7880d18f60ae476b806d05ea077401785a12c5a033c701816504562af407f8c2a874320dc3cf437f8e565d2a1bec3332dcd038639880e0831f17840c742658bde151c65741dd8bc6179c12a806d005e19f433c946b014a056c06741d989fa3a620ebcb95032a34d20acc16b0491002e0058ee881c317942f18711289102d63b487b0801b159c3c6400ba0563b5c33e867b0bc2179c31186251706002c00680b507c60f540278ee711a606c407083592c623bdc776840708c608ac1fa84772b823be433696ff106e1e72070c0b5001a013c00588d317060f8c77c83d50cfa19ec311862501c2129c23282231dda265c203880b0919038600680b5009e002c2f085e703620e4c312861902ce05ac0f740b59d3e002c006902b1dae19f4312861902d6129c05a822b048241640f640b582d6129c1ab8392801b002c5c189f920563b5c31286191cc600f40068e3d058602d477997971182230c47d887701c23a0c0f681db1c5239dc1ab8e9f094e3bb40ac83d71df2203421e843908f22c2a0acceed0cf6188c3128ee7080e0fd4a7c8b33160a120459140e19de638f41f183d51df220340708e7706ae3a7c773867d0cf6188c31284a71dda101c23183f51a9a33542398d5481c317842f397551c5213f40ea8eef00ae06c205ac00d1c7a0b0c731803d00162e0c4fc902b1dae1784311862505b24c9473b805f016602d471481d503b63a0c1ea954d080e571205ac24b10e221cc45e82692db61b3477c885907ae0f8c773817f1d050036005902b1dae416c74f400b9d3e3b9415e89f920563b5c2f0800b001a01b450f804702ca3a0c02080b5063a03d477a853b0ace4c647788eef0e1e09a44618915098a13c427b80a905b63bca05aca1f1d0601048158ed7057a27e413188c512a602d407081591de5038615e824e816b287c741804113f20af413188c111f640ac76b806d008e059427880a9014e0b6c0ea9064801b002c77282bd13f2096c2f08e3d016a003477982ef01c2063e27884fd09fe3bbcb6c8ef081c300dc4fc82bd04c6230c43b902b1dae099405c8ef713ee39da05ac0370bc20c7477a9319016a3bbc778870f09f209a4461891510ee131405c853b1cee054c07a400d9c7a00dc15e89f920563b5c12a85e30bce098c461891510ee003405c8e7700e202f4017804f1d0603840ed903281c3178c2f3825500e202f4017804f1d061cdc05a8ef50e12341c64b8eef0ef6131c38985ef1df102e602f813b0111003671e803713f20af413188c310ee2e0c8158ed70bc213c40068e8307c63fd40278ef903aa5eb477784f91de202d477a80b91dee325cad48e76817320b43c1400d9c7a00dc4fc82bd04c6230c43b902b1dae1cdc12a86250c3206340ed81ed20a63bbc27c8ef1001a04ec73b8c971dee02d477a877b0e261e0c4168ef8816b159c4ae400d89f23bc40b68a3c80173b9415e8b8313f240ac76b85e11cc600f418d82631176230c45e9311110221dc47180e1031e38f40a081d709e2002c77787152f5a135402b853b1d0603940ed80090109002e8158ed70e6e00f44fc8263118621dc48a88811182226445d9311170600340ed80850012002c07284c10335003627c84f11c6a176474180b907c60f5477c8ee7001a261cb528ef4801b13d427d85ed09820394004800d016a0214bcf820903b20fe448c41d782825d5400080891cee076c0058e8307c60f5477c8ee72f3e0fcc20c857b064a0df20c7cee51cc60c6c0acc2db188d0386731803d13f23b9415e831b04c6230447d8ef320c63bcc77282bd1706096c2f085e70c4218640ea80e11c7a0bbc0ed8e8307c606c477c8057101a3bbc29380e789fa31aa070c1d51cc640ac76b82550cfa19e42f185e10bce01b407080e71dde013401780cf02b24f1c55e8513028a3bc2073c7031cc600f44fc82bd0636098c46189150bc22a2c26484f71de205cc55e80db1719038650f8e8303ae07740ea8703007a27e415e831b04c622f447188c512a6230c44088bb26222e0c8158ed71c6a17640ca818f191e39dc0ac80e1009a3bbc2f78ef907ae3b9c6278ef70e5209943a484f30982107c217880701ce0e841d2837f10da02d440e833712021122627c6230c4a101c10740e1807a27e415e831b04c6230c4408c8f1cee40ac76b806d04aa178c2f3802f278e02c427880e101ce09940a28ef71de2144ca208eef0a8e3bd25c1c9f920563b5c2f08c9d1d0640bc71e8cab1d3e418477282bd17063bcc6278ef9101a34dc0ca8b96989f3a7c8308ee51f823bd418e84b69707178416d8c4f032a2e0a655d02f1c7a327474189f920563b5c2f285e120ae58b48308ee5057a41bc16d9567189e3bbc2f78cab1df141be64e90572c5a418477282bd1d0601044fc8ef32f2e230447d8ee520cb3bcc831c811094a10f2830d02f1c7a40ac76b905b82e2129c82cc2d7072d415e4fc8b1ca0a7178402997ad05e613c4819cef1028e0002817c9f90c323274312807b03da3a0c0ed8b1c993b17842f39035036e) (q (ReplayFast.packedGroup 6 0x3947698fc30e321dbc37c479f8a76151c766876f082d1e764448881067204dc05982570bca178c2f095670e2a38ec37c805f0ede041c7e1858101ca3b1c29d97a88d9b063c15e82cb1d9509961648e3a831f09ac15381810016095c06886790bc219b4366877b031e01b43ce82a32f324a3439085790f3e3c6478f8f13063e09923cfc5e50c461894b1a8406831f060400586cd0ef60a9c3cf82c91ca2395418f928d031e39223cfc3e10592390a3cec5e30bce012cace47838cf21784336968d252614442bb477b84ae17942f1876f0e3a1be2366c2c90d991d6e2f78f228d9b1cdc36682cb1c9d1b3615386db2ba509ae135873705963a32135c3bd0302002c13583a9054e1b341648e368d9b095c068867d0cf619e42f185e70c461894336804b09aa01b4017835d06025e6441d822b1d124a3438e8e8f0bb215e418f8ca517ba123c65b426b854e095c2f285e30bc213d473f831b05820afc7468e3714d61cdcab38e711d1602cc09b870f04d6230c44080e50bb215ee3b7934487cf0ad41bf43a987ce188c31283a907c20f6c7888f03080e15ea1d4c6230c4a060400583e7096e0c7c1d4827f08160ac41b784a50d9a3c7c78884ab10160fec6aa46cdaaf21794b1a94750c46189413f840b049a3c8473d8e8f1e623c241fd90250166019c01d880b02fe27c4b5043a98bca188c31283a92c6a1b342038ed91dba15ee1fa800e87530fac76d857b07522602366c6230c4a1d6a197c32f2b45176674785471d150f9e0c0800b0eea095c311862507ce1b341f685d90eb7101c4c045d98bb20dbc27d8c3f1f851b36225857a87cf0604005877504ae0dbc1f383f10af60ea44c085d909f617b618d8ebe8bb317942f194588af717942f386230c4a54a41dd835f081513ee17389e7188d13d601e803b1cfd0ec639486ff076113ce39483b089ab0b4cad944c785620fdc142c72d050911e615883f7050910ce33d969a87f31cec37c43b185960ec21bccedb1dc60f84759418f81a219b425f86790af2178472882651c6d060618884b680871c5c3ad400b80163ad40c795d500163ad4774818f07f23be40c083791dde010c731803f1de61c0423c843307be0f4c7418ee70bde219c8108e9e88f3002c75a8ee907f23be4779880d01ce3b940218e6306f23bbc33c866d0e3a3bd42bc831f0a8e32ca219c00b1d6a063c025827c87f317942f0872107c21f920c0c00b1d6a17942f0818107f23be439087e487f30de4777818f1d3e287c74185ef03023bcc2f084328303063c77480431cc63a7c50f8e8306f23bbc01f8ef30e02002c75a85e107c20f4c77c8ee70bde2034433931701ba32f2021cef306f23bbc380800b1d6a063c0258ee91aa63be423c83df07a60fe47418ee7026617bc0218180890314ec98b447980163ad40c7804b1dd2354c77c83791dde3bcc2f090351d0617bc219c3cf101a34da1fcc00b1d6a063c0258ee91aa63be477983791dde1c042f083bd07be0f4c7418ee7101a17bc02187bb157a4a040b484f71de10de6779800b1d6a063c0258ee901ce3b9412985e10c46189494987230a263bc41fc844328a209e46a98e7707a60b4c0508ef9027e0de21fcc5e100163ad4949818f0a263bc43918ef300963ba40738ee50c4618947318145263e09e46a983d305a6028477c83799dce102476b880d07ee2a320c7ce3d1dd2002c75a86250c3211e474181ed03b60de477984330902398c02883f9031e354c58983cf1df112061bc8e3d00163ad477484791d06076c30c862503da039c77285e10c420504240968d252614a42e58a488903039c7728e3d028210cc1bc8ef300163ad477484791d06076c30c862503da0b243108eef0a4e3a5427e854716263bd41e78fc11df110ce1bc8ef31c7a002c75a8ee908f23a0c0ed86190c4a07b40738ee50bc218841f08ef9101a2d9c2f78eef16065a3494983f90a52398c2af831f1de90de671e800b1d6a3ba423c8e8303b6186431281ed01ce3b9416485e106f2398c21982d515ea12041f08ef90bde4a347774481801609dc75a44798bc2179c02a83df036d10ce76b80630066039c77281410592076c0428871086611e477383c10f8d11e62f285e70c46189420583b68867039c77282c91dd2002c75a83bd07a61f1c773437980163ad438b8e3d01ce3b941648ee90c46189430c80512bb609f498a82d5077a0f4c74181ed1dae1024773803503b61f1c03183f710e223dc57e808506f210ca224c00d0a410fe62f086210c32149c29485612d1907762f085e72ddd039e0058eb501ce07743738ee883bb077471e800b1d6a039c6bb8e83006a0a9c16882df1dae3bcc031872b07f23bbc27e89fb10e24bcc14483f307ee49e477343f980c6002c75a8d771d0600d42f09293263e13c41de83db13f63f6c77340e783ba002c75a8ef907f2039c15382d105be3b5c77986ff101a112439193151dd11126779872b1c7a018c0058eb50c4218647778527007213f43a6896912e24bcc43b82890116104c1fb8d2107b23b9a073c00b1d6a015477c8e3d0c42186494682791dde1c5c7798527101a0b3c07343f983ba38f4741803500163ad42f086250c32076c0f683f9054e0b4416f8ed71de6018c39586ff101a5efc777929309e235ba1fcc1dd1c7a076c0058eb50bc24a3477785ef16c907760058eb504a6) (ReplayFast.packedGroup 6 0x1274234867109e61f8c84d87830332214c5d247839046214c6c845ed839213aeb418406885b103c1b1882309d610b423f885319b248ac2108c5e885b103c275842d06c515beb4188ea885b1a0c64d8823085913ae341840f1936208c24e8469103e19c423a84eb2d0613cc3f187d1221513ce326932689d723ac20744738f9e1f4c6b3442d90a63022112c1c504620892207c40f001d0ece9be824086c7208c2128d9d093a11a41b1881f08e610b41da83b31ae910b6915842c88e7108c5bb4379882a003a1b1ccff10460d8c239849d08d212942118425081e10b440f882123660de441c8d7516ee59ac47582d12d0645641e5909288e711fc2398c0a86f346cc8ee837922ea0b448ac83cb077e424cb4191c8898f0cf41a2917e86c7208c24e8469103e208434184c709e61fec0e8822b09d61ad41b1830d0bda092408a815302be04a43ad856f04ea005c1dc840d13ee598a2b7c7fb103e2084411856e8eb7524c25b46cd8e3a49022b7d60f0816101c14a96830df215bc25b954b093e3f4a2f6c823104213cc34181d104560d8c18687fb2c1e131c24e8469103e19c411686cd0816101c14a92192d06009400b802d27fe1be42f6864d29e24e222f6c7e31ec60b442f684b68d9b1fec40f88230816101c03882a124325a0c36d801704f650847b14363904613cc0e88683103e08ac3fd83632cd5180ea0a84b68adf1c7438c8f6289d71a0c26384f309d615bc0e8822b0ff60d8c205442d884210b464445ed81de524c38e8fc71fa5178eb6f878c89d713ac263882308e636541188423167113ae279868303a208ac3fd960f098e2f44411849d08d2207c41086710bc617b436692192d0600b4849819303322dbc5b482350c9249343018f7b2f0213aca6a46cd91aa13ca2f6c231084a389a2f1c4f3098e178c118922b084232022f1c68309e607441158bd110461274234881f0bb25a0c849819316e517663fd840d06c70d8cb31456f99f608c42118b0c89e7208c40f83b5093a11a427983b3001d13ce4118d98898f208c3418c9b098e103c6a744c79046207c3418c9b076a127423490f1092b0e6c00743a98ade24021bcc34b067e4114186919a85230b1c89442858b7e14c49dc936e84bf1564205425b8476501a128c35d2eb9063e6e28dc3108a37020c0c333050903a64268f80807712dc01d818100163f0c0748711257503a60c0800b00763f0c1d4831b1cfe063c07482511d8a3b443b782570cf617942f185e10c4620ec761825b0df21c6476985ef106e31f212dc76f2bd109463b78ed104ae19f433d86790bca178c31086230c4a1c6c37c874118ba1684739833904a20a6441d8ec30456096c2c08ec70abe1e3a12dcc5718ee12545eb425198ba39cc2f0896318965bdc2c0855f1d8d03a618d803b0302002c7e185ed07520dbc128876f04ae17942f180e9129e0fb2128c5e50bce112cb2e944d077503a6768836f05ce264473983390c420a449e6965d08ca112c7618ebb093e0fd4668403b8752060400586210c4603a4128803b096e099478e877b0e820a444c882d31cf24ccc2dd8339161100ee12d825101d2063c1d481810016311c310862304ca4a347438f150e3a1dec789803b04f21d040258c5d1c8639e40a0825e84cb0c7c78c425b84a203a44088f1484a303a40c0800b07c20944132947504b63caa132c25107c2188c0c0800b031e0ea42f08265251a31ec170871d04f200542a9884308ca322c644884918c90b867478f310bde3c92132c25107c217940c0800b2c6a03a40c783a9077a1b347958e8f1e5e3c24798817f0f761bfc279896912e24bcc98888772f3e4a6c1f98ee113160b4c73d8e5103b638a212dc80d1e610946074818f0752034433c85e10cda1df418f82512d1a4a4c2bb84f10b92144c79a8cc1197e05047298e4f10a22622128c31f0efa03a41f085e50302002cb1a818f0752034433c866d0af2099412d85471e4e3c8c7828f290ec61ca437e82510f7620344ee939e84b7311c12d85e1195e32cc1708f331e5a3ca478687630e521bf49d6878509fa25d472a92f305a60e041bc42e1901a1d6a132c0d10cda19e42bc8e8d0bb23a4c4068cb281d3063c1d48181001603441de86790bca189433686190d9a1e0c2bc80e92c6a0f84aea81ed05c20c7c62382d5098e3a4471b8e8b0bb21d8c13287e4898f188c3128409098e3924782879d1dbd131e2f08547195e2bfc2f781db1ca90b8630c862503da03443c185e11d1e39447928f091e6200ec2f781db2f422bd444a82d50f8e3b82074c6cd031e0ea4068866d0cf21e0c2bc8f191e2603a42a382e118d90e0619984c684cb00cc0a0897512fa25fc979888111d20df407283811d0202cc19282d50e6e4bec73840e99e32390c7438f1d1e260c7c0a080330e0e151c132897912fa4a4443a8881130e03940748009032a02123cec1db07ee2bf2366c1810af751d4005426b894a003c59f841f1b81063e158818f054e060400585e51d0209ac12d84b7063e4a3476d83791dc23b7cb1a876f0e3a3dbc76c426b831e0af475942658ec64ca20c7c3a90302002c135818f0d9a0af439b857b1f860a9c53585e11da239cc3ce897d1d9a1d8c3cf8ec52ace09923cfc79f0fcb1c1c3c2457b84ae17942f1857a8f3b04dc059803b04ae17942f18881122a1e74762879f262e))) (q (ReplayFast.packedGroup 6 0x34d2427c84f21e123de2c784f30ade08b447b87fb073523de2c788410ce213cc47b8979045a15bc40f882110461a0c2568233073623541d481d12cd64864b4187a716c608ac0388025002e597c150830d05a203bc58c439b9046207c1da94b510420c1c4b18d3f001e052c1cd8413232a2c2a4b1c76b10a2258c209976e92f3208c236497584aa095c1b34963882a2caa4a7cb4d26b92406a0d801329bd1836451860d30251e163c28447165e214459548f7805a006c25c8d3891d31f4c4cf48e3890e122c66348958cbe50f2239c1f50856104c6b38473133d22064408b2f16ce0e6c0cc87d3212122060fa84152a322ca243ac013278521b65858851160d219e433886d199a34dc245850e90db07d496888511a65219e58d8851163d21260fa88c728a520760dd86b68fcb527c07244f38b1e15bc27584f304591f1e69d879f845a1e764288d3e89e719c4b7f81f5103e1e7c7108d3b0f3a13cca8c8e128f3f1a0caa0881f104619c434484f32d0623ac428800f1a7e111c619468983ea214469f86891c311e7640f88232d0623ac1bc8e208ed7214469d46cd8fa2426c0cc8c2718550a461488f728d1318d49ae463f8332064c59e463d802a4e9a2f6d64b2d01163e122858f045a17b4bf28dbc8bdb21446dd458f89d608b42b782450ce218f432892872f1a1af47ad858f0b9216fc0fa881f104619ec33886b11822368c2238995001e36d43fd81c90bd9163e34d867b1b52304454e8447284a036c0078daf2ffa44bc66f87ab0b1e22ca31ecf5b048a2cfc2158dc08bdb15642799683081115be12288231af608b4411856f1b2621446cb456f904615bc33896ff166a10ac6cb45eb8fa61cca2b7c8231a25138e271966289d708b42758bcf10a22f22275c56f09d619c4b7f8adc8adf2e542158bce89d709145d64423832e2ea21d4c7fb0d0614540e8936504565e0490c422d97a21a0c21183a92a823504122822d09d50ea61d482451a8208b4211856f09d7371c20a84ea8adf19c4b3196ff0add0ea61d48c348b131c543898f4c8753108c1168d412cc65fd4411881507523662211c22d1a82108cb31842b082635d2275d6631aad108e6a08423166210545bb4423845a598a1d4c487075249da116c63d045a13ac6a0842309c616241bc8d748b13208c6cc88231a8213ac11686832a82108c271881f076a0e6ca2a8c348adf389c20a8d6c89c735ccb9a88eb0962061c251c2f503d1108e71182390d06550421184a30332386a251c56f0946138c61644a3904615bc25185892e6e36622c4c4e30fa115be45389411c361a2471644a38c7e18d470f44239072207c411867109e606342f681e108462b2420a8a8e884720e43c98823094615bc3d5965b186a138c45188a524d2256c2118d8528a633aa2b7ce0f082a358a251c68f0b5e182c6058c3903ea18fc9fb8208845b13ac25188390f263504122881f10461a0c33d86710d6235f46df8b4303ea1a3c2b78c15038a4dcc115822d01f62a846e3863f25de36e432684f30bd618c40c68db309be08242d793dd0b1115be6a082451046128c5a184eb1b7e11a4411881f1afa1dac0fa86711b8e18fc9778db90ade13ca275c4a310723504122881f104619c4366846916864a1c60a876b0bda13cc6dc819909d51dae6be83b51aae0e6c24391c88d9b19c4b7f863d89462dca2f5c6830cf6596c2f541838c9219fc33d8671243a15e4a7381af003e060ca1744eb8fc611a468d909a894735042158e2c886f11b4256442d802e02a2211c68f0c790916122840f893a3d6a1b1c0670e560cc49504245848a208c24e8469103e0d8cb4191c907860efc8ef964b22b10d8e411836308460d8c42a840f048a208c24e8469103e19c42169093094610dc8ef87830fc5128e5e5819316d910b6411849d06c609142079203085a07443fd881f09d510de41086710f961f4c41691db086e4cf4b0386492dc2157ca7695150ed510de0d98f5f086e2d9a211c49d08d2207c3388422837306e46cb442d98662f3c2dc8b70884713cc25141b9a6c206e490a440f90a60d8a148c29122f5091621683631046091421186cc848b0d8c341840f048a326c216842310a62baa3c2caeb10a22b9a366c47510a62cda210c71b0ae61e32122c24506c610842ecc85510a63882210c42d081e0d8c411849d08d2207c33884210f06128e3f196472136214c5e781991c311086b3181d10d0608ac3fd881f1042208cb4181b30bb2586a122c40f093a10b412287fb06c6208c234881f084219240d987e30f3e1e72210c49d085a0904122867126fa103cb3184210ff60d8c41184690cf61ac435e817702da05cc2e386cd28421ce431881cd29da128a366c1292a0a598c40f882110461ec47cc828d0f0a1b34391960709471e7c25191be8f3f1f3c3e884752e511b363668a008f0b592c90582e889df1ce42774421885a1084212842315f11e0e3249326885b103c3fd836310461274234881f0ce210b42f687830f0a13cc3f1909b0f3e1f1c4298c2a8f8f08c442a88531c291e7e42a81990f3e214c5bf479f8462214c5e5479da13659ac7b18421084a127c8df82d118f606645c447858fa61f3c411881f0ff617b433884f30fa208c442a8e148f07208c40f840f0ff617b41b1867108ea13cc3c187cf2e511e0e23a8823103e103c3fd85ed06c6) (q (ReplayFast.packedGroup 6 0x640708e9d00c63a9c74b80e71d520ab427f86cd81ca5abc7aa42fb8a76039c74e84f5016e039443d92b105f63aba344c15f0c6215bc2f0968d096e039e74b83150642039cabe8eaa85f71d9c19f82fa8b730c5475f456f82be058c3188ea70c6214540aa81630cf219b42b9815b0a46057c71c8ea509f2150c6e5451582aa057c72d44f380665a8a275c56b2a1513362f381b0892b00c47ea90dd062a42da239c6a126dd10de38b82df0eb108b666f8cff10a633f2109c1290f6253743d6418380c6259427f80350d8d035e38e9314805b1f747bd4011805a0044215822d09e60044428818316d5004600880d70f5600b42798b712cc6108206bc183005a13cc2b7822d01ae084c210878487f321442158b6a87534ebc39a86350c762db2186cb71052f21445b542139046207c2c7801104260a5a06bc0d70d0600442c794bd030600b427988232cc60c341c284b7137e0cd6208800e861b0c342c740d78022163c06b835b061b25e425542458cfe19c4ab440d780221a0c2c794bd1046483c11581d108da187c411881f0772091400881291c9a060c01684f30b1e13ac116856f0cfe19c406b93270b125b84a7681af0bfe012402794d10af2175492e84952395035e0d987e301ae12ac391871706aa0e1489894d103ea02b44a78a471f0e3de42208f82852f11b425541838b1e52d4016801109e613ac116856f03061eaca2f9663061a063414b430d903e19c43c18334852f07d434d8209114649a4007841307f1060e2c794b5005a091400884f309d608b42b781f50d36207c41186710d6204a419486db061a0634b4181b3194649cc324933d0b125b8410488a324d20e6cb2585ff07520fe414b818287f34fcc20a8aea87530c342c784f3036649cc008824502520ca4651933d073617fc40f964b0ce219242c488232d0600b420983a9052f003c3fd8297289e5254a688406875300b4186858f09e606cc008824502520ca4651933d0736104c2ff86710c925b8436d86b1030717440c187fb001d0e6eb0396c1099a1742186c30d005a13cc40f86710f062d942158e18861b00b427984eb045a15bc0fa830c866b1f8c40f88230ff60ed42398880861b1f4ca8c899f16e100b6275856f09e60c340164329903e208472694e2805b07d4016430d8b1e0044279856f09d608b440f88230ce21e7c18683291a761e0cb418c0d25aa0732194c69b103e208c3388d3d296a1e0c6518bf1031a2a1405793611a2a228c68792690ff6314ca2f8d30861b13cc58e424593d213ccbf8824480230044bf8801113d213cc0088245884226f2008c011073613ac11686890add0046279839b036609142b784eb045a004434d830d0b7210ac2459321114e25049e98cf4861b1f8c5848b650916528a008c4f30b1e00445b594b515d100462c784f3073606cc122801109d620844118193075252d43e887e3213a42245f283350652409c1869080875313ac122839b045a15bc0fa88e91c250e6e27983a907f22ba41cd83f909e6163c275822d0ade1a6c40f867116122dac651878314920634424439b87360fe61d482450ade13ac11683f90b7210ac2458cfc87f310ac61943a9848a163c275856f07f20ea4210c413001d0ea6a5a86830ff614540e883a92cb610ac710897b2e562b0a1fcc58f296a13cc5b5839b89e608b414ac85116e109162c78245296a1f1a122c4f309d608b42b781f5103e19c46658bef09161a6c69f876b005a2c743c1818d015d0046411846d0021083e61f87890e3a2bca0e6cd3f2c922c720a5cf632d062bca02ecf93105a3e3a016d64712c50046008839b09e6163c275822d0ade207c41088230cfe19c41c88307005a05dc11f816b0bc615dc02e814b2a7a4bc413a801714e60ee443396372c422faa02ec82310420c1c40f8671029654f4978827525fa004c00b805514e61b6c15083b90d9a100c02e847310d900b61cd84f30b1e15bc0a5802d15d2208c410830716120176178848b233500b64118821060e13ac2b7881f0ce200b487f884f0062441c24596830f12417cb2f88ee805b13ac2b7881f10462fbc0c9905f2d06213a008c58f104610dc008858f0736052c2c7838b09e6090c4108c3f0f96208c183856f09d608b440f802d0ff659acb31829505a21f8c3d8953d0c922a4407a402d876a003c4d197d723262f92008c8231042163c183838b073613cc116856f103e1e9c121802d076a0044210882d2c6e1e243c696c12c8d0046411881f005a0ed42c7839b0f4e0e2c279824310420c1c2b782d905a201740e680110295073633886bd103e208407a80f31522159c392812907f2538a02ec8210cfe186c30e86bb1082083c39d955480232bcc801953d0f121e3436d871b2d820a945f781b300ba238c84991df23aa4564805817f002100b62c7839b0f4e0e2c2798243104620841838245103e19c43fd966b2cc60a5416887b1005a101c30f81cd0d7a2a44a76878d12ba54f4919402d89e6091440f88230cfe19c490c9683004a005c016878301de50ec919953d0e36606c3c647a7895a163a210d1cf2302477c66791a68737163c27982451042208c341867f0ce225e447b839b0ff6235428a8c9b2cc6074490c83a9081608ac00f8025002e00b43d38b630b220a8418682d1246603bc210953c873713cc2c7856f073608b24b1cb1d133e) (ReplayFast.packedGroup 6 0x37ac55e80db0b061e3407a8cbd2f6e11940d98d3503263ef2602ccb30b061aa465d823f1bd64f04258861d0d8a12dc3c6816f01be3f54bdb8e1a978f0bc47e24149916a22440a4458399662f1c70d8d8f180a1aa46f58cc7157a4d3c4519269193a1aa46f58c05198e2af49a788a324d232dc40c86990ff6598c3c985831c02517c65245838b52160a663ccb716ca32cc3548deb198e30a400793f311622294b6b84b6998f08fc3548deb100e4dfc256867109621b0436181750f1a5edc27483d52cd930160f981f5180932f63548deb157a036c3c680f52f6e404a657d7fd19e530b606f84b6900f00449bf47d583ea5b5a354c6a90ffa32ca271d6cd096d128e25184e28d531aa4659869f0faa59e465d47d596ca1f546598807185a2f1ea5a8cba900f1aa465994a7157a1f5434f86c30b7e48744038dd68fab1aa46598cb7296a1f546c746a98d5232cc90e8dd28d531aa46578cb3152218749e08cba8d5332cc11b8c2916ca32cc657823f157a201c3548cb6900f32f470246a9847e2af49e0861d0d522f1c0f98806997b1acc70f4caf995e32ee70d8cb79c32211470e4caf996632bc6c746a9a43a374c9678a910b461aa47004cb3989e384a44ac1930fad201e0de823f157a208c4cb921d0c3a1fac6ea8a910c8a225470147d5a43a1a7c36086c3294e18cc2d185bf157a2d946148dd31c3238040de87d518a6201c32f4caf8d3e5bfca5a823f157a2f145b28c291c361a6c65d8a0b141a228c6799269193a314c3fd945f1c0132ae24382f111bd053e99f814e994b30a4a298cf2894707243fd840b11d6598c25684b107aa128a57ac2f115e9327600793f31851323e0fa96cc99171214b1f4c81aab2125263ec5a1025131ee1c487fe98ef036425b4c65892e02ba62fc1bd08fe50c2076c0eb01d9315e06c8204989f386c4288e18989728ac9034c4790461452615c19313991ace2d686a88a2b07f435993c10a2a487a613c23119324a1a5eed1ed22be0c848084bd78eba1c1236bd2b71a951ade62186d6899b1a7432494230b121332066c451019a1a120ddc1bb0d6e32125d4c649294a5b8426645938d3e4bda064c0730c421a142c980c88c7f32542b0933c884718fc2118ad4971b3edc84b831920f92e268b291bf0636405a5c1cb8316da0c747bb4b83877e0f0ca974b6d9fbe44ec18f915296d31b3427d4b678472501a5a6d5172a2527c627a83bf078627c21bfc2b506624b641bf40f78026007407b4b3d80c61caca6448098dfe20241b14b33a34a0ce481f4b2b9f66076c79b4b298cde19cc0674b23a5320e0a2ccc4bb097a16640944b0d961a12da348c6911f592c6e3878c0296274b640c04b0d9fa62c34589831120252c4e8d18b0d863e0c4c7f84b0b804a005c07b49bf937e41b2583c3cf21752c1636684b69607066499b8affa462196a57ed7f12ac204a4086497d809e01444ed491f923e25f2573c03115ea2b9c8764af580624372573c30f216d21960238a0910c91b367e486cc951f012c1698274951746447fb831f235529ce53983110632421a539cfb306263ef245bc307060a1b7445b4a478fb23d3251ed1d1078647da4fdc48f0a1d27e614682e513f2059402392488d9b1b344fd83211b6d27ee7ee83171fd925f64be913e93f30b941b28165141127c67f38311227126fe471831320e926564ca89bf1cbd279e18e956d2cc9277618e83bf200d26fe4df831d077e3c2a4dfc3bf1df526564ca8ecf063e3ae24cac3bf06423c2a4c4c98907960efc8414989a11a41b24bfc025002e03ba1c6d6d7245e0e3246bc8d71ff925f68e08317231925ee00a951e8a570304295497987863aea4b2c1e5009206ba4b1c16501dd237e0fb88df27e5253e38b9314923f247c8b3830f2351247e18994ce91ef1c84a28427785aa09da477c04b04e923a618b908691c741fc83c831d20d5235e80c831d1fc5220636d938a90ff1ea43fc88428e0b1c1415c82ab21692016402967e90f721dc71447d188061cec3e8486d9f724c14433c7b31f7251a23f2c68103fe216c2bc47d1853e0a843fd97308f8f1c4c29347a7a1660efc87b427b80aa5a0c36f827a8daf072c0e882290fee1b5c97d479f8db61b94a7144ed8472025c0f444b389da480204ec239013a0e2cbad82e50e2e0bb212dd3670476027432886b70716096c0e381c311ae015493981b707be12ca3c2c531123d1cd6a9381e88e4b208c23146cd9f9245148c783151ffd11c6bf18bff08e230221bdc37b15851a261848779060e0804342456fa14a42bc1fe90aa8a5314a42b7913506323f8a2b7c321062e3fca294d01922ce0c548d445158c464e9227ac4f523620efc8a344f5879a0f0c89d44d7a35a0f0c8e144cdac0e4b5c7ce43d1a46230021b0c36100d216440ae812b818e04aa072c63101ca1452073c3bd036d03962b7815f0c62056c34480e500ae07bc2f084cc81cb17840b1815b01ca4a4c94682df0a5103960af866d02aa058c33c85772afa002c29d815b0266039c99280e509ea02dc7548e97062a1f9417dc703058e47e2072c4f5016e38ec71b8e4f062a039443f92892d9e0ef41e88fc11ca9039e0af815b1c7213d40af866d02aa058c33c85772afa002c05b853b02660bec39284d709e23a74031815f02c604cc7538e9701ce0ab4366472589ea55f400580b70a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f9c0808c24819b03340d281330b1e044c14c88bf0b1e04cc089837318665c9c55281f3267a168c3248a9119e231dc9354299904649cc34e849d04820a6428a40cd834a04cc089858f093a033445f847b001d0eb610c8f5a834b0eb42c781a524e50eb62c781130a664cf4939869d093a20bc6238241076630cc2e383ad241222d44998cfd1bea38242c28ddc905f49cc99e849d0b9a0a641204533a4e6127406681a584762b0a066d21f0f5604a44119273267a1a7432485e10d5a06946238241076605dc0b0816d19c23a84b7092030dae12dc36680cd18cd0696939933d0b9a069412044d387aa0f5c7ce429983fa1a742f0849d10464bdc6b3829929de11bc7a742998d5a1a742f081fd10461a1429985352fbe29c432481ad271a00bc9d48073249a551c10cc7dd2d8106960fe869d104629c4bef88bf03fa1a7432485e10d5a208c10c8685035a14d49c68119034a0a621d6c113001d0a661d69382843353bc411846f08b9044e0dc8c790b1e08640898298873716243ab41ad835a134a14cc2990b1e19242f086ad093a49cc659921d152209047ca825f83921fec12f42998b1e086414c81139f2a192434e86bd022607443fd866305f22674b07801106521f741cd46638ff620ba14cc58f0432198c24e927304823e543fd899705320042331c58f0d3a192435e978d0b8e04a45b88a2d0b1e0864619869d0c923e543fd82fd132e0ca46cb8011005a11d40c68d7c843306e410c8c7888ff22c449797048433163c3318e2d08fe163c324849d0d363e549398cb305fa090456181c9043111fe67e858f08fe198e0e88f950ff60be4b3186831042586c115447f9bea198c1b9847f1585198e2c7869d0c9230cc35e937d2f1a168c2e38ddd16e238242708c5f020614bc3314d7d9bea5ba4619447f986611fc552c58f302e33f46fa8c3301fa036c5524c7d8b6a316a25ec4bb097a31f2194c329250535e634e978c9adf1164a5f845e9adb33644214d67af02483a6b1c825272d357698f923499c3095412b83648edb1db43c4460d8d2a1832563c4bf158d06e67c081b91c5d32beb1e930a984f1a9ca084ac78a5a15c24f6c4b701b22b22492c1f303ea3022415c19510550f4606d83d080031d3ca63800087a30f44102437b86f635e2478c01d0549053e0a78c8e90571a5425080ae850b1a7c14247478b7e1fa232fcc57096d18364788c008a6f127c8ed412f838204ba1bdc41916f506e61bd865f037200449bf853706f61d1cbf194bb0c1906e61bd87470b1e06e42f4849d0fc611a461982312c8e442a3a3c65f0372163c45f8caf1865197e1bd840e8c63004417c44718fa6389a1bdc1b908e2163c61387fb266a072434a86310cbe0a6410cc3731b2e30cc10c8e2d1bea1d1c67e421988ea07d432892cf1522168c6788219116222d445288911e7633840a6429983921fec31886510d6248ac1bd84070816265cb3182990ce219ec33b83590f561af42ac97d324720f5425091b28cbf06e423881c90ff6163c56186318ca21ac411d92c32f1a1fc40f7866d0ce2024431884ef107517661e986cc8a0307cc90488af2d9911c6007858f0a021764415847115861ee461944718b1e37d423881b90ca248745488ac31b2e30cc6ee8e0903ea48240e0863728e6197c3c987eb108120aec0281b88bb3163c0dc8f9b04761fc4bc69811295619cc2d1815d1866365c7168df51c122b1c6ee415d847619440e2822302ba4fe2280c58f001e06e445f8c330372140434a8651104607cc90481c11162229410585d91bea036c56145d9a43a2a445618ddd1c1218dc4cb87eb0cbd11ee5618c33243e07cc0e0847b0f261eac70484c328e637d490e8ddc8a0306e445f86951f3608ec3f898112956168c6198e2d1bea38246ee86ab03e6482429784c111621404492882b0a91163e2ec8e2c822313842d281108733069cc0641b996e206e4699849d0b1e4dfa0dcc1b91a660bf44f68c32837338b46998c4503a206543fd8407073212840dc437b86f6320a6a7c23513dd35369e0921f0ff2491269ec69f0b7e4dba622c1d1188927b64f68d969a735e6418448cb8ff6232a69bc82d1b3934ce007841916e134568208f852315344e420883f0c5e5e42687d3c10c5e4ea2683c1fd08c533ee2ab85650d0933d600f81c3285d0fb612c80190056094c0d883ec99e722c445284e28c1b07cc9a3860d134933663d581291c9933462d192ce998f21545624cbda86e04b2657c537195d32ee0ba8574996f10640074cb38b9a4b3a657c2fd001d3296457920897432e8499f934e87670ecc9ea4c79880a2d9a5e2d3c10c3a4b3a5b3cdb51c32214c70d459793de07443fd85c90d760be4b3186830b2e19da202c40517892cb611e84ac880b313c2028cba8d531e343db4583838e07ba202c5830d5210145b38b2d1046384cb3c8673132e12c490f87f5281a25ec8fd95590e492cb65968cb296cf08f4659440599761aa42028cb289db069c2764abd831a2d9a354c5830d52357465946a98d5220cc65d46a9994a1aa463c8abd1b1e37ac06d8c29195e386a63ccca51c3a160c11c8c4f1c26096c70c84a318f210740074ca59966160c3548deb194a2af46148e1d09865bfc7008671300132962c1823d17b5160e2c18bc4993b004c9db45838b062d92602c5c30d89160e70d8c050d52) (ReplayFast.packedGroup 6 0x46941a5903e9d3b456c18b919c9d33467c18b915c977f44a418b916e977b01448ff80ee97772eec5df884517793a5e39587488f331e647fd4e95857246e2749c13d2081393612982570c052f4e3988326800f39340034bcd979e2f2e5e88bab908a2f4a42bcbab1796215c4298bcc998f2b046638a9c9d231c5c9824e899ace12da743d38d04553a0e00e83089cff35944c04e4d828e05048074e199c323e2c09f8f409a6734cc1774c7f8096578a2c7cc6318fe2154642442f9c9a10bc2c74e7b9bea37bc4288df697972f2c42a8bd4850f1cb41434e798d662df273bc7470c362a42739c05100b215e2738d21f0eee20fa49fc0330111063e30d861d0e82515a074c18f01d224fa70dc0c71c35398e0cb8404807700ec7344baf975a2f3c4298bd097572ebc5d588511761397e5e797711791001e79c8145000d395672a8f39026e3d0272dcbb1175e21145d94e55827605047d44e5399fa393e67b885119fd3936bf28dba81ab2b0406a8ac29c93579cbb195951c6138f65628ac110a22b0a599cf1f1e2617bc743432d96660cb4195904e9c7738ec7b582cd22bd38ee16082bf1f1938e6243800e9c6b0cccacd4e278e521cb48bd4e1f8e52204425292b29c3b20dc5e94dc789fa371a70dc35d2d91067e27884f9033e479270cc147027641223cdc72d0f36569a70ac16d220d38163b483552cba1a244118fb90f1134e61aa87751a71380e1aa900480cb01943684e018e1e0114156806309f25d3cacd4d6380be04f40834b8ba5a61bbc37686e50dba0d4cbae815504ae03042b283931ac612b40778013171537b6171815b00d20d4c095970101525a249dd4dd785c61cdc1a895b294d70b6c5354dd580da0b6c6df4dd3806602ccbaa96af01c5371e01c87011b8b02e4a6395a09b7f011c0b495c69b3f367c6dec5b51f69169e2d38ab09b7351bcbaa4db78e3a3d926cfd6431561365638d93e299b703745dc4c0f8b22504a602c64f18092f8e5f18cdb01fa040c54d4be394ba303c0808be2971f2e3c6c8cbb90efe2f4265fccbf1c45341e37e93e6997f341c65f49bf8efe37e2474c3e107be5be2471c9bf11c60c3c4744d8fa9ae15d42b886792a6535f60189066958f25fc49a46698bb6132c56386689acf00c48834d61808e55da699c04727d5341e3bf8dee99c35b843b64cd38c7a4ed2477c8ef04ea01540f44cd1a5e2357413a47d98c9a4c7c3ec828a996f1dfc3db4ca596e61dfc5aa47d38fa6520c5bb4c5f877e3fe262cd161077e4732623c18712bd30f66e1877f1b512ff66d184c11b512a6606680d901be2a625f6cc6729262fa6b7092ae97cf03ac4d681c3038e03b25a5c77f271d231e11781c5237915de46393948a6b15dc0bc8535255114262f085089277107c5f4491b843e488246cd6c1276522d60ca83d0915f205c40c8d9e885f215c217487b8022265a3e5c7cb0f9a181463c484d915e323a424c0fd01fe594a415c1a107564e0a3cccf7d026a4102143c2872dd61e6228ac8112021140607a86a12a39033648d80cc825f21ec46140cd825e0334217c8531c4510967bf92b686f72c942608b2685331a5434c8dea84bf0654306412f819a213409741b991b22342097c6ad019a10942ed863903720a64328837b0d5638c4415823b2f1a19b43f894ab1c16377c12f84e1001e1fbc097920886f706e44158c3505320576bc698110ce6057214cc1b9084a14040dc837b053210bc6a78c34885f06e45a5429983720a64066842f14990dee1bd81b9053210940668acd187a2dec6d08235032a4d4c45389412f1e529c6f38c0119a50dee0dc837b0a2a07cc718882b1f3637dc17e84b7001e3294b6b482b853206e4562451583720dec45f8c3486f706e4212837b0a0320ac5b9437b83720a641bd8c3509be2b121bdc1b905322b3461e8bfd03720dea26fc23518950a6621282991056137c49d80cd10a61ab45b9841b0ca2003c3fd81c9132e598c205867b0f56156490e851489bf0a64212893b1056033442981f30d2a140426f8d9919fe2dcca2980fd1092194445888b5031a2294448935f269e01ec6fb8cd12da9140634a82fd001e140425b4b4b996e2dca14cc0cd10a630d4c028298927724ec0664425884a31e2588c6d5169503c602980f086e70dcc6e04aa597da57c2538c59929d1282e0a9941a94131c0479f499d9046341a13dc3d904f50bee01b82fa82a30544504493387b65982265c695099524be01c8d6085e7014c179491b90ae0332417c35b02c64b1a3dcc53b18b1141632185048f6f14ec3db4791adca4ec232bc345242116262d2942c8b0b1a6c5054425884a49ca28ace0b098637da284d1ff099d0f8e3c883e30c0111d62c0834b1fc9109606684250a2a1274066925f084b0a6406681b9084a11d426fc0cd0836003a23ad33d0b4606ac64a84bf0d3a18143ee8231186a08ec5628a31148619242f0912f03920bf4284937f09be3664a018ddf1f3211d403d864328ee140c7058b11123510960dc80cd084a3502299c5892d2514564268e3088f74c7c650429983722dcc21780cc8373214c06641138c9232ca066c0cd037231e2066c0cd0226163c93982990462249411d933d0b4619240078ac318661ee46fa8a910226003c90488b1114a11ec271c69b09c511ee7078657096d0a660898d32819b03347ca41a599e2)) (q (ReplayFast.packedGroup 6 0x12741c28ef70f5b3ba472787ac8e13034c15382df05c604ac0b782f30c5a334c38447e9a2c6477484c84a107f6076c1e589b48e13018c06982df054e3ba41438f3e8c5b3dac77c8f891e821c2470180c1008a3e449da8c0307963d2a095c0d305c60b7c153884700c6270c0aa88d301ea004c029804f125e0d4c397812b072658f4b0a84ad1c061fa4b80862d0c56102c00783fb212647540ed8b4f09f2475a497cef11d3a3dec27c892f2aea073a4e1c0d3054e0b7c171884718ee380c7788ec7027a270c1c2838b1dee29fa4e1c9c302d624fa63bc0d3054e0b7c171884718ee334e0608f851c9131de7788ec7098e04f463b8385071629fa63bccdd070e24fe52c80cd1539211e7c58ef91c063e443b184751e820d4c397921f2bda16f61a48f868b1f3dac1908f38855f01ac92942918dfa3cb2069c29101a612ac2c742878ec620dc1a482868523034c1489171055e0b2c8bd42af85220abc0699171057a5754894429181a60a441588e948a8b05948834541895610ba148c2af2baa0a42157c0d3055e45c41648f72855f034c15882b71ef90a4606982ab056244f2140c063127d034ebbf8281055e05d40698291251a15d47578e7a855f0a040698291096e3d94aea87210b7a397c71e80d91f250a4675a96890eba5f2c28b85410aea39ea140d77f19a60abc21780d308e6211c2a28389096e0c6414895df1aca487c729800f1d2234e414087210b79151606984731cbe31dc71e42afab72323415780d3096e15140ba80d501b23fac15c82ab202257547f04545896e56e464682af01a611cc06c80d502ee1512423d17d056e3e3a346d5b901be211a2a2d7cf218511ce7f582b71e710abe64680d3055e4a342ba8eaf108d0abe58c82af06aa3cba157c4b72b720abc2ba8f5316323ad434697cb1e4637b42398edd0b025c6c70342af9d9e211c75780df055e1512797c7790f660c9cabc8f6e9e4f0d241a38f532af23b72791ceb52ace1a32760c671261d380633893ce9b77033456e4b87819a36a2157d55d055d185e339940a8a8b3d3c9918617055a45842a28fe08c2f3e3c2a28f38852345bc15b8f7881a7034c060842f1f0a0a440b58167071251b436e95d91eee3232148c0d301823e1464680d32492011c060947b0d1909d663180cd170d034e74480d2833b36ec0668bc881a70e5c4bf819d00a259bc13a947b04f202fc36f8e490522034c6b984ad03ca3e0c1f54291833a57cc02888d32cde16f4148977e8b7b45f48bd925523010a4694682b71e5d067625b80f5072e0a4466980470c2e03bc76380bf033a034c79395410b7a3ad47604cd38d1a5dfa3d6c06307f60a0c46688fb086a10ec1de81d503b6334c7bd4291896e03d41c883970522011c30b80ef1d8e0674069971d30161eb47918ec08f5b0e441488617008e03bc06980f5033a5c7425b836d1dd21cc498286dd0f5a35cc8148ecc852312dc7788ecd01ea14ec1c883251df2018c148813d1d8e506c1ad8ee90d1a014c1fd8e9d05063804ba6892e85231a34536406581ea14ec0a8941b05223be402980649e4f14740ce48f19da255e4793473d8e7a23c418247b58e7654fc3da82a09f5b0bd4b3195b08f6b007417e87b49f2b3accaf64f9385724042793cf271db9211e6f78df7108e37e27c2ce031ce13e0eb3b83ba852f2dc414b8b729dd75c7c5b54ec198e629b407f8bd8900b3bac7604773acc620123b8c77300ef1cec4fb95b705421fec03b89970cfe1dc4aaa4f819dde32327bfc167008e59323b9c7310f661ebc7dc877327464c1a7bdd07d20e20c5c84b4f4f9e9e3e2a7bbd0c31eb20ab48564f6f8e72166a1dad55107691a3634697cd05563daa7afca31144621545014f5580e204aa794c5312afd3b967948ee49deb3c2c74e824f89fa1b4448a8971049d01967858ecd1d3a3c8439584fd00c93ad675a8ef50556457a7a7d15d055a45e279fd163062e469279dc6db05413cde7c58f3902723d0279ad1f322fa3cce1a491da9e5f3dcc7c78f8d1f123d047bc87071e5b20441d14e01a3e645847008f8e9d3b3a748f24efba3da468418c90109dcb13fc7c445418a8247942a08ee49def3bec77b4f2989ee13e47c64f27868e3b62791cef51e150abe7f082af20213c8637e870322c13c2e76591ec9d1305ac7444efb9df640ec19d903e9df70d1c1a0916e9df33dac7c783171ef13bde8229175067a466a77ac2b91d693bce0b58d669de33a648f54eef9dde457c1678f6a9ddf0b0c1628f8c9ddb47bc8d0834520953ba68cd9159062e476a773c29f053a1b6c00982789d5f15048f58eaf20253b962a190129dc74794806831923393b7e7c6971320953aee8f7834923b10a4675d82909dbb41347d4832120713b668ac91db0642402a755c29d053e0074af04ea79d4e3aac19091f30696413276bc83b10865d1a768d21f2e8e20fa767cea922f91e7eb31879f05453b365df917c9d97457c18b91a09d773aec15782bb1ed53b1e8268ec5a0720c5c81f4ec39ef23e441a28f409d77457c7c682ad22f53ace75d8eb322fe0cec8d24ebba336477419f91749d6b45ec16291289d670d241a1916e9d5f150c8f24eaba2c60d2c81c4ea99fd60c848944ea7a02a0d2c7d44541a3c215142a0900c9d3f45e47b9813d2075131e263917f22de0d1481d44c79d3e131c19f904e9d3f) (q (ReplayFast.packedGroup 6 0x19407b83590726074c8f6839105a212dc148873b054a2044153849d07e60bd47c780f50a7625fc02f813101e6479436884fd1226245c47d8879086a10ec0e783bd03aa4ae47bd4131893647aa07bc0f50a7612dc03091a300ca47cc07b82a705b20b4416b91ed1f1e1ca479088111dea1d24079805312d247ac46989510cae413207bc06507220d5c12a8291097a0e82030c065085e0d1c39d835900c20e2c0b782a1026203da030c065068e0d6403082d1088104c639d82a100ee3ca43d9406180ca0d1c1ac82f50f26018425b80f5072204c4765853b054e20440af8e9d01e6014c26488d31d89132674c849b827a38f21a3ce8900ca09541a382d128f6007401483a18f3e39221a3c06500c210bc12a84b701ea3cfc1a38ef928d601b416b8f7f02a25c0425e8ec530161e7c1d0434781ea14ec25b8ecb09360e441538ef501e6014c4698346893712dc79f876301ea14ec19283571dd20d1c43e80f3130a3a7494886d0888351ecaec801d1e7501d603f8b3e80c3019412a932505b257cc03081d3097a01d4a35816700da3dfc6ea980b0f3e488c25b8ec51e7e0e861d08ee883a70b6499283592b3256dcad781d30ee205bc64e84410ff6265c33d850a88833ee43d99225260d01d625b80612be6019416c8ef92efe3bccaf98f3f0ec620149928ec5093a0b6407a83910a760d1c19282f31dd23a7441b87071c7a00e439b82c31d7e44cc05d8081098a2434958890312a20bfc367843f088215f407f91490baa126c3e2851907e601d21a3cf3f1d8a3a64b20813d2b950a46009950280c312dcaf9806505220d1c0308ef8868f0b6419ec167072d0a4616c96ca80c357cc03293251d8a0b640308e99027a3cfc2c08291226602ec1a28d631116242436788371dd10a4649f816b27e90196032842e825739543cc406580ca12aa069c0c128f502c674991b680cb034c095806522fa45ec058838b096e0a447f58ea906320b748b78f7310222b0c06c81352076031cabc91751ce238748bf429181a602c425b838b025601948bd917d054e16f407a8bbf0a760b740288f73283620445618e9f01e645dc0afc4fd1abe1b42058c12b00ca02c48bd406581a601941c5812b0522057c05891048523034c095806507160e1c116829101632044250406581a604ac032842f0b7a12dc1c280b12af21cbc90f83470992404c79a833c89930b74abc84b7070a0a9c3b28ebb0e561bf4264806310221d244b492f326f20fcc1fd83f7239249e492a91de8ecb0cf480886fd0f010d1eabc84b7070a3d4c4da8d01106e3b62058c0d30256019421785bd096e0e140589013209a0cf4143c34723b502c6069812b00ca10bc2de84b7070a0a9c3b282dd01621cac37e8781050e018c44b8955026a411440883fb0e92562c9bc495590222b0a44bcfa9068e402a3c0c33d0f02018c79c478190224f9a058c4b720964044058833c8ecb270c25b45bd81824924a3d804705d513262de8f9089432ebc19dc0cd1b810a4682580b1868e4762032c0d300ca2c6416e812b054e02c41c284b70522468c809833b067b2e4406c8a7e85233bec39588f110221bf43a4896925e6536c1fd954a816304ac05891ed1022476c2508dc08163034c0328b1905ba04ac15384b70162018c47840b1896e0e4c77d8811064a341a032c12b016202f4a3d8065096d02c609580d3054e02c48f691a3209a1cac19e926d1192243c217838501ea14ec14882dd1f1e1b448f280f323d604f453f4291a3da3c8453e904c816304ac06982a715120b74148806301621bf452840b18256034c2178a8905ba0a44a3d80b1070a0a9c8d0904b2fda1d9403180f50a7609344ef8b9119ee29fc09e91e901e647648f183fb0e0e00e414188c912aa243c44b8781099220b40c88750951312dc1538f0b1d8a1bf453ec06714a3204477b93e693870a9c5ee84b71dba019c790881127ce26d67938ed891e33ce418c8f7885233e347bc82911e811eb61a983928257034c09582df096e3b3c6698ecc825704ac25b4155a09a04d449f412b81a60b7c0aa812b0f5a0e2c1c388f0925f057c88348f191e22c62480c177220d23c61168f2723b51eb606982df02aa2c64095901305c63e3c3d695790e5e487c80980d5108f0364adc47ad85be2c6476e81350f5a0e1453f8ea711e22f4a3d6c2df16320e4c1aa8f531db212841fd88371512598c551415582aa12da19dc33b23b5055606982e302563e3c16f9161006e3c6478d82a70f5a055446980f500a6013c29d91e5212e1c3c1e597931176230c9798915098a13e48f58b8b108e468c7ab91f28f5b04ac3d687e982d6441a3d6c12b209a034c1718f8f05be0a9c21783850f5a380caee91f3243e0d2caf647ad893a468c19e87ac8e1329f40668a50825704ac25b462d9f9604d4818458f8b1e403c09a90488b1f050c09e8fa8850f3d041a38f868257034c09582df16320a1c1aa8731064e359400783fb1db10a1e16f82e30b1e018c1538f53050e3b62098cef91c063e42095c0d305c60b7c153812b02de03d431688d3009e1c2403188470fd20d4c0988b8b1e3a0a1c78847e985be1fa2423c16f06b6164448047e99ef6076c15387e9072658f46b3822f1d662c223f4c063064a3ba414387e88e13390c7238b8b1df118b6095816f05e6034c17182df054e18b43848e03085e) (ReplayFast.packedGroup 6 0x1841c58e4905ee0a94b3187fb0ed251040f187b10b2a265c33885e3017a4ed41f8801081ef006c03b854100c20b444a486e503e101de03b801b04261504058c2d71f5a392203bc21300ee02c41c880f70162084c00d8e531c920d1c19640f78162084c03b80610722587471e829f2efd02c607b801b01620b64153821300ee01847298e491c7a598c90f878d08763b0c776812b1022057a095c53b0542157c12740f7803602c416c821300ee01843b4873b016a1ebc7298e3d0f121e3473f871b244a03dc0e9812b086a467c824834123ad04ae8258f8d027a47a207bc0b100c2006c39d8213016a1e3491285310ed21e2438d86e10f5e39fc61f84b700ee38f416882d9054e0954150827b1dbe163c2c680f702560a4c3fd89970d06033c43d8d5107d24cc41d583ff005e5f0c0d38654825720443c6853b0f121c6c95a842f093a0a9400f812b08b2208c1db845f077a53cc0ea843d11f222f448797970da2456a095d2b5187e0ed4aa8820f1a7d02c610980610256324c1b48061025601dc3b48e3d0162159c3c5841705dd04ae09580770956331a127cec3049e0d12109c42f003615041ac84bd04aa0e14109806d0741084e2a0838500360d6425e821304aa0184bbf8e492a1a1c74777429f8256551419342138426018400d8737080109862d38ac0842710bc00d82d90955074e2b385d680ef018400d834303a609840b3829f265e55141c7807704263e0214fc261071210ba130c06103a60984649829f06d30cb4729429f84c201841a181d32a8a006c39d95b31a920c9cbbf426180c20d0c0e98e4904c2487c1b4426180c255146a4842f095e5dfc0b2832683a7074c1a1801b00c21504724842f042710cc35883892cc61dcc14f86710d061b6c3b641d3803601841a181d300ef1cec3b483590f5e02d403b85c10f19074e00d834303a601843b4875b0e3a12ac2d585b9042609822dcc73b0f6256cc9c345ab83a616f43ad41d38e760d7c0e9415f8a7615b40af8345868a479a1a1c3430a810d1682383452339166681f83152071163e2c78f3884271cec12a87ab0425006e00d842e893716ac6ec8def0b4a381a21acee50869006e2dc80610956126c00d87690f1216641c88e530e3a352470182eb02a23bda24dc4ab0b723924030801b0ed212dc3c68d490f12078c36d871d016a14c4729868d0bc619c4375859b2afa5f144cb849b29d6365c3fd86fd890a003a375c06109561e3400d85b90ed21e2436d80b50a623924729868d0bc619c431589968d1b1ac42c885631dee3814a9686578c464f022ccc061003612ac6a4862d07161662316c76903e117564bf82028b7b1da43c545b99c92018400d87ab0f5216e425583851a9216622dcc76904a61c74109458f9ef20c547b5436ba12a17bc8f8401b80c2006c3b78e490b1e487c1b5458f9c92018400d876f1eea163c38e842f243e0c1c1c285999d6a5dfa2c7d57d097a095ca8645199d7e3bf418d8e68898f02f49de401b8036150201dc03b1df912067db900d0bde405a239c311207d001e0038f7d1ff6050c8db401b80c2120438e8253003611cc0b18599098e0e24a868f94898f006c23981630b320184240871d04a6543413044738036131c21783891ca5006e24080610e3a094c00d842f070a11cc75989e12a1911ce1c28f94803714640308481096e36dc38e825304f2006cbbf950d01aa211c239451989020144469806109025514263842f070a394a240c48106ce1462240c4810a333acc729448189020e14217450b801616e4734448189025dfa264d15f20220c548d0449ba2b2466c18a900a89033ad403087110dd6582ca868e4882631c5c09844418f7a592a21dc73d1dad10d66ee8ddf10a237621a6d75f1a7d0d1e1a3921f2cc6263a030c0610a810d1e1af87b4865b0cb468a43279c7644f47be82c7237103de01c8033201902c670c80b11ef9019616a851d00965932030c06500c20d4407b873b1cfe0c9a13dc62d1eb103de07b827b06870e2c217427b80ca03dc16c82d7054e018494b8351096e334c7a98bdd1e421ca413d91611f1e404c01b88110e9225ac45e890f2f2e24841de961107960efc84b91cd030e216c8f28ed123b64a5450488370ea2389213dc06500c24a5c07b84b705b2334c7a98bdd0e523c8415383510ec620443a4896912a20d0c768827a868712dc7aa857d1db220dc3cb427b80ca018466984b7252e0d4413d8edc85eb0d441c942a18b1e3cda07bc06500c20d4407b873b03a71ed419340f780ca018494b835118ba12dc755966301ee074c76e8f5304f73b641a695ea83a7019403083511d56598c1c8929702ce3e0207bc35101ee04c639b875881ef1b6c36e8e8305410186032806116320b440e984b700c2019458c82d10262468c8f980f71dce598caf683432a9503de09891a323e61d9c07b84b700c2019458c82d1251a3b8c8f69013016e0c94aa5887d130a260c94892cb05fe10fcb1b87c524f609ec42091f5171a1204346413180ca018458c82d10262074e1ac873b0542004c13c8391071e3ee4aa98076826303dc032806116320b4425b8efb026223c440882cf190504c6168825500da57dc1d040f780c22c640328737086d018603087e900c2019407a853b01ee0bd41ac8f8f0722074c15391ed102204c482688d300a6057c8f2413180c2)))) (q (q (ReplayFast.packedGroup 6 0x10ac1cd8d25095e10f421ac07f03bd0e6e5cc88451735080e548861b24961a7c2df86c3046e186499e85311cee4874232811f002a005cb1e82030f4a164c4149685256a0a1208fca0b023d053e0a78b710736053c524439b829e105c34f921d086a49cc32484a702be11f4008937f132e20fc3fc87f507361e0c43a86d508f60bbcae4897715ed11f693982370252119410c8b73137a2cd45808ae906522834584443588fa16ac20b847d296a10d42028695029e127434f921d08ca14443e696bf0b7a1b0430e84b715d216142ca88a28b7b48cc59a8ae91346323c00788a30ff616569f88b5c8a232d4c5b08aed167212dc2d697db191e2cc445187fb27e111f60a7815f96e621145ba414f829e057c561434584de5ab20afc14f082e11f4a5a84350d3e48741a2933d0b4638b434d851100224dfc4cb883f290a1fd43c98783031a057c2c681f30412228c453950f11421f5c6e7458d88262ffa288d4b51c5a04a42328219124a30cc0de83772cd2085450d832919e10dde34d8cf2868b053c20b847d296a10d490e84050c7606541a2837702be16342b48c2486ef065490e8465124a1efc45388a106ee373c61281bd0fad0dde23289250f7e228c934966918650d1621a8417080a06540a7847d296a48746f18e0f139a30e20a7c41708fa10d4094869f243a1ab42ca85e124e61924253814f158a0d1400894fd132e20fc9bf87f90fea0e6c3c188750daa0ddc02a84412e862364342437785de57244bb842b14cd0d1609494b508ca08644d88a5f14f22a4c19488192f6229fa0a7c4170b2a49cc253864908fa10d434f921d068a053c1bb8011132e20fc9bf87f90fea0e6c3c188750daa11ec17795c912ee31ca1bbd4b508ca08640948a171972308c6c5832901b25ff4677414f868a105c2ca9273094e4cf42d1864908fa52d421a81290d3e48740a78011132e20fc9bf87f90fea0e6c3c1818d10ea1b543c9847b05de57244bb84fb01b20814451950f17b1053e34d933d0b4652d490e84650432053c0f981bd0d6650f46c0884d1959053e60c89cb180e2f7c03f8329029e0dc45f243459c16105c2ca847d296a10d41a2801126fe34421a2d273094e487423283450a2212dc0c680d90c7e3e7459583e12cf60ddc6424595882e10d423e8595080a52d490e85bd25a207cc52f45bd8bb6191c55d8aad14c61a9c27081f30e6606f43df8801123116562ca8405296a16f4008937f0856107c68545bd88ca16e47054595880a0654a5a869f0b2a59e428885b9a5a2570c0f98c068a2312dc06c8205114649a42884595880a52d42ca85ab80224dfc6064595832a1274232923301b2081445188a724d2250496e85119b32314c61a447d88fa144470441df83e606f40ef451188fa10d420b921d0a222b0c93982371c5a165423289250d3612dc06c96cd1bba498c99f886e8b2b37746198c2b1a7d144623e8511158509ee2028a6104f61ccc2328a868a2310d420b847d243a14422c6c1950b1914462028195096e036410288a3115249a4448851124c64e5461945119bba21bc07d85108b1b057c2c68945115a1efc10281f301b22f822c6c1950a0e4f4c55289cd1bc511f621a847d0a83382c4228e0c88fb11f4a5744af880a08dc2a084af08ca2a1c422842b0e662fca2a0cacd129a2992257c84514c627ec54b447d882e12bc359847d080a49cc11b8533986e211461a447d8b5a01fc0ca847d114e197a288c237293512be90e94b0887b08dc21e447d8c8e242c4a0934d101a141a21ec405087a10ac691443d832a1274232923301b2081445188a724d2250496e9659183910d656e8bcf082e10d45e68a59178252d473c4435a43a2ed220bc0e9082e2a4430e93c108d5105e21a921d082e11f4120927318f22cfc5d68195087a2a7c6d28db1139a304a21ec43d076a2534550443d832a10f46d98da7139a305223ec435167e10d46e080e90876203a21ed5c31af5105e074869f082e0904b3c441781d2208c17e84350d3e487435693c103fa343c90f861d0c461fac3fc868501f61af4607852d0b46267420b8c79167e176c31d880f1b4a36c46aa86a709c24e840df94e48877598c64f8e2b119510d6250843390a6100220bc4d329dd10060668bd081631a4c058406b8c92496403580a687ff1dfc60f43ed864244fa037ca4916aa192c5ae406b80d601bc92641df8c761efc0ca81de829f03640a743b594ba0334527432d9a220cb21d0c48f1f990da692c85e1015a029c9f5806b0a650a860ca82a120cd0d1e6ce8b7713f630e21a2c0ad0d5a17843248219035a029c035969327d60f841ef8f9c868707dc56c4341901e2cfa196cb21082a2cc2193c5c524050a864358fd4853f1b8c37a87df07d90a4e31d819503be4d8213dca5b159629844fd8a94849f05bc1c941d383a635fc6ac42138bc233820e9ca1d03a5083eabc94d283e3517464741e3ac0e0bbc17285110e6e499207bc3e318f21a5407b41d388fa2fe207bc0f724e9057e5428bf11a422734698412b8f2a2d72040c231010103de45388ad128219a2058c6971bd5020632893f880fb214c570407780623d82038c07100fa02045a840719556020c525406194de2be200dc01b00ee150403083570161018621780f7003601dc2a08357264a01844fb95b52cc63e02030c0f7003601dc2a0835700e2) (q (ReplayFast.packedGroup 6 0x168c10e854d2036249c0b489411f4207a21e8cce51bb90dde2ed8e3316ee378c6ce84b70fe213040fa881b01be152c7074205884e074c5e680b1194610142ed807d053202341028e2d2c8e141c399893d186650741bb88af1c1211dc6cb4205884e01f45e681d30162328c14c840519ca023423284b701be065410284c107a2300433281f512863674494877f0aa108160ca85db1bc637946c1881703ea27ec32d8c1b11465074102442780fa02346fa40b1811a02c456141d3979a03340468dc0837707cc306408d80fa03a42138ce5194610140dd81d30ca21fc42a08e310f9a37e46f0808d10061d142fa881d190d074e0dd8b7501d22f342138ca3080a12bc03e81bb1bf20a642998f491282269c3e684b70efe074c1e8453399ca3782257c1bb00fa2f340748427194610146728dff1bce2dec257842b1a8d12be2328da1096e0e860fa83d0837703a45e68427194610142ed807d053233943f6884507421944c0887f10966377c2d18e0b098213842578d412c8e50cc2fa8745037512be2328d99096e07d440d80df0a950e864228b73179a03a42138533095e21141d044af908a328c202807d0532339423284b7095e2dca2a5c5a5184e248c91644af81be065425784c107a2300433281f303ea250c6058929283a152c2d28d8c895f06542ed8d8503ea206ca25865b183a228ca0e8c271ba1109e05894ae87a313040ca8aff0995078eb3d81e286ef08dc34592070c3e55bc0b186c4868f14bc578420d9032521c7a440b180fa03a4058961724e608dc2538bcd068e0ddc99e85a30d3a192409980f508f612dc559820d07a21a6c6fa877f095e30ca1e8c13316ee30e47198dfb1a8a522c2618497084e35d47078d031912170c58896ac86ef0d1c5e680e9016249cc2538237267a168c34e9617026601f423288e9124a03d42ac869b115e0ddc2c9934f115222b449489ab096e1dfc1e845939bfa2d5c61093e51b11156634e8649187238cc4f68d9d096e123c1064347979a0d1c07480b124e608dc99e85a32c2e01f425b80d90ab21a6c42285930efe12bc577842b17e9164e696842b16b515660af83a1885635021a3cbcd01d202c49398237267a168c03e83470d360e8406d8845096e1dfc61b84af8b0a22a44568929135619641e8c73f2d4e20c21d0c8451bf10d1e03e813301d202c493980f50d3a23a42328bcd094e08dc32484b701b208347188c35091e3662106c99317d2235a102cc271b9d02c603e834701d20814058823d07420832102c4af00fa37d2058c0e9068e01f410684af016208141d083d0840b0d1c03e80e9095e083405883d101b610140998237094e03d43f181b3040a2c7c3e981991f7d08163f18195040a3efc7d988a3154a49a40ef813b27290f463f181b3080a2d5c69489e5032a18ec2b49069046e3082058c34700fa08342578df501620e8609980f5096e1e343bf927c816302c41a3807d01d212bc2328df5080a2dc46ee88f51b2d02c610680e9068e101403e84af08ca37d445780b1046e24949a785db1146309c93483a116f230ec708939501f648a21d0cb711b2e27ec6194347895e2f3a106c4af01d201f45ea8299080a0d1c328823d1c6628dc6fd8a392f4e036c1d08d4503320f4461c9615118e36746ba81f5041a4d421e8c0db098607cca1a8e0f0b86378a1d0c07d1bf6036c11e813308ca367407a9805074230e21a3c0e9095e2f54202807d05320d1c202829916ee37ec6a281950c76036c10283d1114e378c4a084130a0e17cc6ba84bf0ab22a9411b8c9927a915660ca83d11bc6130c0ef96b51c1d0d1e2ed80e900fa11945bb8e331bf60d1c6ce84b70faa08dc40d81f511ea228c6f18c27180a383a257c59301d212bc2ac823d00fa12dc2ca877f0d5116562ac884500fa37e22c9cbab0ab303a42578bd100fa04cc07a84050ab2036c11e8593043a50ac6ef4593adfe19cc11e8c051c16130caa082028ab301f42598dfe895f057c5e584af01b631e40ca8205114e25044058506895f12bc03e8deb026614cc6ff8b5b082e259c25b453380fa12ce4228df6895f01f45dd447d83e612ca23bc1f5184d105e0ca945b25b901f620b807d0ffa128220bc41708fa11dc066869f00fa194435e85a315221ff4bc6921d0d5a24fc6d18daf1b86190c07f869b087a003c0e487fb05fa4fc44cb84691af6228c49e89a10cf620543e594810ab220c406884090efa380426984bf0be231e223ec417019a01f434f92870ffa304223bc07d0ffa03a221ec4e10c861aac0e087ef0cc224c220bc41700fa1ff45d6441780fa1ff408fc853080101f608f94a7047e105c03e8adf019a2d0203ec417023e529c11f807d019a2cfa03ec07d15a910d64058732882f047ca53823f0942047ca53823f08d6105c08f96511965105e20b811f294e08d411f85cd267a31e43e684350e66214c72d443590a6211460b4417823e529c11f84018802370a1cdcc15019a2e0213dc15f16e1080e2998c3283a7199c418414f88ee074a08fc69f243a105c0a785bf15221b0c99e861b0c3a18cc11b84052496047c101839b04f62b7c58f8aeb0ad22dda13dc405087a09ec21a8c3303be15a492d44359bc610d461c443d96fe2f545cb8bb714b606f403f93d6823f14c4a2f963d023d0e6e0a784170d3e16fc361933d243a080c0af8405046e) (ReplayFast.packedGroup 6 0x52d43568c1f0376170c1b481e31bea01f45aa807d086231b20ddc06f011a057423284d300fa03d434e933d0ba2016c08e8ab100fa05743c6869d11d2119493984a7011e32c46c3800f01b2047e24388d6823b04a4b31937f0ff65fc420384030cfe1a0c91395351c56033a037c08d02ba52d4047807d080a01bc008937f023a06ec08f980103a630345b841d388ee13ea0ddcae90a6616345f8411f83e6047c2ac951916ee2d7c2ee8a4a823f07cc23b863b07c24d742ad411d884e04746948dfb0bd62d5a037c15d011e101404694b500fa11943c681bb00de077c11d81d3023d08ee04784b714922d3c5b88b7310160d1a0efc07d011e057407a8465011a52d40668c05094e164a0e9c29904be06542a480fb116648a43d58aa901fa33ac2dc8ce880df057404694b500de2ba408fc08f02ba1194202808d296a30cc61a95c3180d01be0dd807d02ba1194047840505320234a5a806f03a612dc0f985db023e037c18541d380fa023c0ae840505320234a5a81950e661524405926280df023c0f981bb00fa03d43c680cd03a6077c91996d7115224a40378b7283bf1e3425b80df194a3f520e9c64f011e07cc03e815d01ea11942028299011a065439981df0a921efc03d88a3114e250426584bf03a6265c41f86230c561fe4291852704761ae425884b7086e54b424a423b82ba119404780cd0d5a4f54a9584a724661b3406f83df08dd074e04781f30d56057420285db00fa0a64338881527aa309c4a584a70a7a14fc7ff813b10162ae20ddc15d08ca023c202807d011a52d45aa8df70b7237d20aec08f011a057403e84690376137c17e80cd04765e343f882050d3a346c63c8c111b8236a46d1800f068636ba0ddc08f02ba11a4046807d047614bc19d8b870476074c0dd933d03e60bf449f83b3001e4d3c2e888a329ee49a49a0822c8377033468b8c79076606ea11dc2fd019a0c9a0ddc1f3019a24fc1bb8da282bb128404781bb18f249cc99e869d00fa23a4066815d04764df40bb817303c62cfc2188c6282bb023c0dd8c7924e61a74324933d02ba0844046807d048206ac5218605005a1f6c1a080cd14060ecc2e894372a1906ee0dd808f019a0d0428882053022168c20087cd1b460f44654451186820574047807d08021f3428881f3019a24fc5fe934f24625aea288c1bb011e057404683b38ca207cc066893f09864d3c6d788a32d522e7491484e524d219b43d580fb225e08b46718491001d06ee047815d019a023403e85110aee08440668b43032a107c0dd8d5707661feca4e45778f9a1ccc59f434180fa2e1c047415d811e03342bb8c1102ba02346a7808f019a0d022bbc08f019a304404780cd1952023403e846b01ea1e34687921f2ed6226c2ec899c8ab72a142618d30823b2fac08e8ae48ab328fc2618b168a6710ac49d44278c7214cc2138b150ad22d62299cbeb08562b92297c8bf08d114460f980cd1b564b4459d44fb8e66143ca5d84910826333223bc1f325a23442237ca731f61109e0f9842b25a234aa1f0ce0f09862b22185cb3716be2ddc5a888190efe16942a7411f81be1a6408f87cd061629145a483478b660f42185c5890986290208fc511149904762098bfa811f047c08e808f011a01f4651840519ca00449bf94b506161fc45dc8bb516fa003c5e7964717820d0e3f781c10be90c2e008937f172a2b742158413173d047e25b808f08da047423b807d01ea2964046921f0f2601f45c7878d011e00449bf94b501ba40645be800f023e1244a7b8b90823f047c5e88bc101fe14ca08fc5a917810476047846e816338241a38ddc811f023c18594ab24e6047c23b808d00fa2ebc2328405171e2f44058855b0ce24dfc5e787f1101e2b72058c11d0f9a2ed45e08ba3098214bc2d2881901610c2e03e808f084e11da08ec5771749023e047823f175d023e03e8baf0f1a03d4253823d08ca165404686ad068604742f0933d0c921a7447484d306d2078c3ae808f031659fc27d81230d99062e3e89662811f0234a2f87ab0ff61fe445989752dc6023c27d411d975e0d0c03e8477094e2f445c7878d01ea08f4232849d023e0234202829f2466023c2ac87cd023a048ea948ed0823b1b341f09023151629d41788906811f1194046980128be1eac34188210c5e18ac3fd87f911660474091830b0d9a0d9c1ef83d32dc6062c137826d2a1a023c4dc841f1391165608f8211011a01f45d7849d08ca08f425380f50f1a0d0c2c9c64f2d5248a45ce84e50b861eac3d086710d3a58f45fb975d004624744cb92332ce649fc13786cc868711dc5e8823d08ca047c108869715ba2e8c52c8819068515de5db8347178515665d28a5b141a2e4a08fc11f16fa0234a5a8bac823f047c2a8c49d10a6128208fcb8117aa0234a5a811f1761153640c854e84bf07cc12f454b9c16130c61a44278f1a03d45c78427096d0d0e5be8bc106862e8a2a4c1f30aed12be40c84ae8a67192c90694c2895f07d44a5447780fa2ee2213cfd501ba29621bbc69124624d3a102c5cf302106ee066839b0376369a0e9c0cd182102c634b892b0a91023621381d3179a02c4651840519ca0234102837716e260442d18e2d2c8e377425b83d181be2d2a1bbc205084e01f45e681d30162328c14c8405047e339404684650f1a0ddc1e884c1096e037c3bf8b713022))) (q (ReplayFast.packedGroup 6 0x26ac418880b1c4101f6232805b1b2601bc02d807d1be2016c5138a291032020c046840517b633e4bd8811f18610236041881903ea016c3df88a311fa2f6c67c97b119160234618408380b6289c40c869b094e08cc61897b119f2057404184050d4213443ee80b11e9a06341ea80af09d2121c6b5408380b6289c0ae81bd0d5620640fa87bf0526143c453807b090e25046b584cb0ff612fc4cb867101ee376c04183452efd03de2e580f70e22149208fce9b296606b203ec11f00f90576b8781290651047e0fa92d1080a206402d811f02ba203a08fc05b1446289435088190466047c61788b12f62229467b936106520634b69415d93de2f6c61797b119ed047e02d8a23144a1a841198c2f27e65ec40078cf70652036e26887dd1e9a18241ea84e880fb016c6f7406f896e01bc02d829680df01bc561807d00de119402d8e2118fa365a037c05b1c7a01f4232806f01a216d462d8d9881a3016c711406f80fa14ec3c680df01ea016c3bf8fd5094e090c037880e81631a84b69408d93de35aa03ec4b7011a01f402d829700b638f402d846501b202c46cc8e2318b607d434785af0b6e082c7058ddf11525c04b8188dd01a233fa058c0d908ca1a6c05888511b2e316c64785af0b6e22a47048ddd11ba5c04b818cfd01a354a4178837100620c8a058c69b00b611946c98e21191e228c934841f001e27bcb318c2f10924e52047c0c11f09023625b808d00b601f42328e2d158a2dcc6cc8e2318b607d42db8ddf07c6313c405899e811b016c121808d061a016c71e877d0d36119402d80d9011e38846cb8c5b191e16bc4548e0911ba049467e82f106e20c8a047c77d08ca214434d805b1b26206464788ad1356202c418408d80b60c3403e805b0486129c0468e3d12fe016c12184a708ca023c7108d9718b616bc2db8e091bba5c0491283e32a6e02f4627893528f60654471408f81a2105c20288511ece016c512841f001e598c21d82f91196327c5b18c970489023602d8e3d00de003c34d846500b6107c7108d9718b6206464785af1146382447e8125191633f203ec05b1cf501be23296630876198c46a95290bb1016e0ae808f00b6328c2028ce5011a52d403e806f00224dfc05880db023e1fc400885db186634fcb238ddd001e382435581990c6e1a440e084e10bbe24f4a568946823f036c0ae808d011e01bc008937f00b6328c202823f296a2f6c61981d316e104762238b3681b701f4046815d00b601bc058801126fe328c2028ce5296a036c3f8811d2c8e003c61a8ddf0686382a08ec05b01b660442d1808d02ba01f4047806f0162328c2028ce5296a12dc3e683d10376347c0f98b0281b701bc2d5808c816337d4008937f06f2349a037c15d011e016c651840519ca08fc04694b500fa1194037811d023e1fc4c0885a3096e38b406f8925080a176c14c877f01b602c46cb411f896e077c25b80df0f1a0a845b8411d80de0574232808f00b6328c202807d0532339411f808d296a04743f898110946168c5ed825b001e12dc08f841d1909047e3e685db01be06ec3bf83d103e636042a68dcc823b328c202829919ca52d425b811d16e630d412f8dde823b1f343bf811d0e66301c1d08c18823b1f3459a820d169d01be03e8df502ba016c65184050bb6339411f808d296a01f431c806f0fe2128c60f8df71b9637a400786ab09c21fbc0e08947127a10749738abd18d901be0ae808f00b6328c202808d296a01f460f8b55129a37da02dc11d00de0574047805b2c2e08f403e80f5096e037c3f196471fb1047603e8df500de02340ae805b011e585c20294b500fa18e46938c1f0ad237da037c15d00b608f432886c50b46023cb0b840500fa1e3407a806f0b86087408e811f096e1e3406f818b03bf1dfc716418b81ea406c26087b71551047e25b811f158a062c55441bb983230d40c5c7cd07a1047e06f87b71f9e1dfc2608dde823b02340ae805b2dfe19c4037980108ca52d403e84b7183e37dc5588d87141a33b2037c07d011e057407a878d00b608f404694b5096e01bc5598df51faa1dfc1f08c3481b730e4612854d181101be0ae805b047a01f432886c50ba212dc04780f50f1a0234a5a806f01be036c3bf854b1589036e408880b203e408c28e96fc80df057402d823d00fa12dc232808d0946023cb0b8405296a307c6fb8d87001e1f344d1405b811a0574a5a807d0d5a01bc2f0933d24e6192434e84a700b600449bf8509132e20fc31587f50f0621d431e80db0b8660042c8858b2d322ea426685ed0d0a5df42288b6881b718f42f085d10a721a140c294ed12ca216c3e387e080b705740379273094e1a74324933d011a52d4047807d0d5a119447484d30f1a03d40dd805b0b860da40f1818b03be047406d8c331982365c08f800e83bf02340ae806f24e6134c02d933d094e170c34e807d11d21ab4324836903c6062c0dd808f01ea003c616933d02ba49cc253869d00fa23a40f1875d0f1a134ca8d84b707ea235a0c5d72d031504765308a9514f608ec546405b811a0574037927308ca134c03e808f01ea1a7499e85d100b604740dd878d11d2129ca5a800f03be297c5498a79047730b408f41df80fa05743c684d30d3a23a493984a7011a52d404780db0a9612dc3bf88d707ea401a0ddc07d02ba01bc34e88e924e6129c324933d011a) (q (ReplayFast.packedGroup 6 0x14cc4db852f096e1bcc37087df0dde1e3c509978701ba583481145338a5e12ec503851f00b61bcc37087df047e442a297c4bb101628e225dc52f0a6614e4507851f196a12eca5a8a048a73147c37786e10a7214f63c48ca68a73285450845338dc214ec37787870a3e016c37987df2c1247d2297ccc9145d12ee09486f30dee12ec37087472496336401144bd896e1bbc0148b1918ce12f418445118ace4b3a064c6810ce617242b940c585723a5a039c0c9018a01cc093450f9406142606689c48a0b16b46d144fb87e21ad40dd44f3818e1de4921868489db319c9249414884b0f6c21244e9a51a352a270c71724cd134e98f8a46899b1a84b7044bd86aa0d4c25e428b8d420a2a265c1f327d252a2237c75f0cde11ba257c4af1b3e2b02263d04307ee40f2095c12b161112fe5488b5c81ab2dac06a8adc895f36f4257402397ee008c65e44af9bb216cc6f7411d96ee2cbc58f811d15d512a6049858289470d140c38342837706ec403448780b612aa242d4af15850fe61fc876a88ef208c42f845e88df173cb14886d282d10f607f843c88db49fc9e0446998a234fa212c3d9084a181a232c1bd112910ee1e090aa885b007c21643e988760fa420286350452111c0f996471349111e619885118690fbe11c84ac87db0f3482a42958c9a25841cc95248453033406a97e48397069c1f641c584b2094c1a140d581aa111cb0a81bf9b2e21446cc40d5888e0fc4aa081f901aa585434189970fea0eec11781c5045220fc4dd8341109d06b61dd820c8027004c00f8294823f0a7438240f784b21b8c12986f50fbe0d0a06ac447045e326c341937f088e585411781cb035a0ef43fb81c501ee217411486b5037e035425883572bda12dcbae811f01b22f1a0d6c447045e06b4b9040f7845e335c07b83ee888f0fa41f583f1002210ec9bf842088770fa421ac79d1a81109e30e87f5264d105e1a0801a87e31ad472443ef98860d04254838b0d6d0fb6136834487d71ad414b420f906a083cbf743e98d6a06ea1f1c69b095d0f8616a8130817f02fc2ea43df826a374a1ebc06f2aa10f56037938087a701bc46d40f7846603da193cb0f064d0f460ab84c687670d7c73f43a7859a371a1d0c05b16590ad615a8808871b016c256437985ae3dfa1bbc35d1ea90da61698c7e86c701bcbdd434f80de0fba1a3c06f07d50d1603783f0868701bc1f4434180de11b219dc56d1b290c8e0378fc0861b01bc81a430b80de44c215dc06f2c890a8603792fe8533016c3dc42958dd206ba149c36f1705096e33987e4848b01bc36c423b8bce33d210ec2bb1679085e4138726841b01bca32420b80de5c5a0fdc06f2c2507c603793fc8193189c06441e3857613ca0c1c2bb0305077e15a836283a71a743c141c98d365b320dfcd9b1096365a0ddc06f003506b603784ac831715ac061415d863e0fb208fc1c510ca4ed40f4406f80de036a08bc0cd16f904366dd8b3e81ef13b457e40db80b63922068c0cd093a016c42b40b186525cb409440af80fe1412041c1bf0fde0e9a037c06f00fb016c217406f896e01f4716807d17a201f42328d9900de02c4276807d010628c45198e9b1869020e041806f016208e4057807d18f633fc00784850382085c0c6841d280e5de2041c06f010602c6037846500fa02bc05880d1186a28c4519956281a31a3c6cc8ac503e2003a058c07d00de1fec0e480b1186a08bc41e40b180de07243fd807d08ca36640588ac519fe0bc407e945309160dc41a740b180fa02bcb31972d0f262b143058e0a815f016c711807d80fa2f3c03e84651b2e01f403780af09da08e4041881917b628b4517800f19fa3a6c178848511be30ca057c07d00de016c05780b1145a28bcab140b19c7a30cc046800e815f01bc251806f0ff602bc03e805b045e598c3c98c331c7a28343058cfd28be3822057c07d00b63882041c239094501f6428807d10a201bc057823909da016c04181c5045204540948a230219020e041805b185d02be0578851010601bc02d80b101a2101447981c5185d034602d80b101a20634a068997185e1a0caa040d183ea1a6c02d92e71c7a251406c95f8816308bc6174083810602be428846500b6364a041c06f010608e4057881900b6394c2518cab001d02be0378c7b01072144232805b1b26016c057806f0106128a057ce3d2ede0236a2e85848107129c40c869b08ca23ac6b9966326fe0f5c1e995350ce21f2c8b6877d1a9220c4455895880df01bc5e8806f179e214403ec05b179101be25b806f16e601bc14a805b16d501be037807d010638b402d84b1071610c4bbf4083846630d47168465010602344cb87fb101d023602d88151ca65ec46cc408397b608cc61a8e2d03e602bc1c480d1086a1014407812908ca1fecbf883292cc6020c4cb878d0ce223a404695352d86100c30f83d50059023632086cd086227e4638838d18e9020e35080da80fb01bc03e885108ca020c6cb881919fa0bc4bd88c33046627bc0fd86fd21a9020e2328d9717b602bc1198c3303ea04a4320869b145a020c7048329080a0e340468df4815f045c4d4408d8fba1a8405884d1031a0f547a680af09d238e2041c1f50d4a1a6c2ed81950f7e143c2a488a3114a121c257895b001e4dd4b96857f1c1101f6232805b1b2601f440c81f50efe1a6c02d96d7115a) (ReplayFast.packedGroup 6 0x3924358806f256a53d400b876f1eea0d049e0921f0896188c1d989db2efe0b9c2538e050d42111a1a6c22700b639240d7834d0ede3dd41a0805b243e049c22583b308225dfc17384a70add0d36113805b1c9201bc95a94f5035e0d049e0921f05fa208c72f861d0c5e1da43c4871b05da47ec303840507d2066420a907685db12dc037846313b619cc0ff8f4d036e257c0d9804904c2129c0f742278052016c724806f05ee006438e87891f321da441f409d85a25762015c3ff1869005e00b82ed0961005e0d7802b00de0ea494b82270896100c007841300560ea4037955b252e005cbe3830b069a0bb498f805b096e32946b488ef2bf6027455984af0bae3f421d4c2ed096e00c41a6401780520bb40158d771aa60054373806f0032005c39a84b7069a32940d7805b197e13ec210434d80520bb4015878d00de006402d834d0dce1c846bb8d53002a005c0258735075211c421ac029003259d423643a985da00ac1a686e700de1e3493d84b105a20e1420188b7113d0d3617681af00561e3421a83a900de016c258834d061649c40f4966d100e3baa238d66d1dd50ea621a82ed035e01bc015931f0f1a016c258830b03d259b47758add2782312c30e8ae90c0e10141f483a90ad22dba21ac2ed005601bc02d93150dbe0d04724880700224f0490f91fb0c3a10d423184b1061655649fd863c888f25ecaac84b0886b015433981ff09a606da1a6c34d079e0f048e942ed80b60bb4724434da1460f0c84742ed894e06bc037802b263e1e3402d84b70682201c00881272782487c72f861d0c5611043fa8cc3069a33446ae86071e9a09f40c691fd129e47ec33986fb08c614ac1d995792ed60bb4b8a82430c7a05cc05083092a92126c26b84c7086a32fc65289f3063e111c215974503be0ff47dd4435947a0fec8c2434d835e1e34037805b080a0fa40cc8cbf082a47dc85191fb0699105670b8470869b0fd48e9431ba2ce235c18d91c0866b2db48d7831b200d00ae01581af80de016c1a6402b80b6392401583410f1a01bc25b880727821fd40d783bf07960cd48c491fb11c50cd62258434835f0d0409393c1243e01bc403802b0f1a06bc8b39145096e0fec1fa912d22a60eccb128b0b1f9106be1a0802b0f1a12dc0d784150826329411c80f515663f8c36683fb07ea112c4c08fe8835f12dc573844b130215ba015c05b00565dfc02d81af197e13ec19a41af896e0974253878d216d049e0378807001d00ae1a0805b0f1a129c1c580f50056005472484b71902487a015c029068201bc00c805b097a00ac09391fb0dbe1bb4265412785fa3922015c4bd06820e2c253805b024e00ac0d784af0f4d132e2368e48835f133c31797e6805712f41a0838b01ea0e14253878d00de016c25b863d035e532c7ae84950f4e1de4aac859d0055049e1c580f5070a129c3c6806f00b612dc2e985d709ca133c3178f9f2fce18f443a84952ab2049c3bc85a0897b0d041c580f5070a129c3c6806f00b612dc25e89db0996133c30e86230c52331444984950ef2114c22886850d4617ec9f782d7080640a44d744cfa7823922265c5d7095e41ca25ec341071603d4253878d096e112c24a44ad91c60f3c8b6440d881a0c848e3831b08190c5684083151f7d125e835907506323eba0dfc1bf1b250c5e1e59665062e0efc83d4435886a14ac24b84ad0642317a256c3bf235d125e18d89dc886b279c4c4440f9d6e3f0c72e440da0460c74800429ba29e0f0c8b4426193e22d3212cc2592039089e45b8385044d096606c8cda805700ac13085a90b5e37ba015ce070b4e16d46f44019803200ac35a8f5e84ab1fec12a825903a21032015c5090032094c12c89ff13c6016c57986f50dc61f82013c25704a61d6a00cc9e90056103c14d802b0032009c25889632ee9103e12984b70de2095c37187890d990a6e14d8411081e016c4ea89cf10a2274a14dd7f1001d00ae01486f50de200ac00c80270dc60a6c007841113a21b8c378838b0f1212dc7b3825704a609647f783f50a51103e00d86f104ae094c00c80270dc612b411f80ef0f122c620ebcf5b081e2fbc21a8d3b046e49cc21a8d3b081e2fbc11b8497163a10d469d805b0366075c82f4497881e2fbc21a98051a75103e7ad840f1a8610d469d8b9503e612f458e81bd099e2a0c24b869d0996347cb54921d1a5e183c69344cb892e10d469d8b95267a168c32484b703e612f458e84cf150603640de84f10c8a01fc0a48d2f15220a64693414981fe0524b344497972a12dc0f984bd163a133c54180d9081e350c21a8d3b00b634d40eb86950996125c66594470399133e5ca84b7086a34ec651823f19ca34d40eb94a71a3e18ec69384c101be266a25ec1f3096e103c6a184351a7608f4b7f97a72c2e1ff46a0878d0d0e168c69a8d270efe205c2ed80df0f6e153c54187f11a5d103e21a8d3b097a2a0c2078d19096e2e54267823d0ffa35043c68cb71a4d133e4038c0d1a7d12f67ad84351a7612ee11f838c89731b6ca7d40918052095ca3c401d804202440f480138052007400942ed85da5c9417243d387ae0f4cbe88278825314ec06e877f0f1a03d48094029946628bc4288a25097604a425c86ef00521b8402d864914863254b03933d0d3a2a4468683e50b8e1e1c26784bc89775f6425d851f0dde1b8429e44bb8976))))) (q (q (q (ReplayFast.packedGroup 6 0xc544ed84b70026058c1878f69206e0a5c09a8af300b638f20b7c16f02ee0c3c855416f877a2bcc18a89db096e004c18780eb869a2db2009c019052605b400980eb01db3e5c00e807c81d705bc07585650aae159c0769189030a1a14229877685274ed407a897b0c7a1584145416382c625f40ab941a82c70c3c7b4816309ea0b2425b831b018e0c5457982970526264449b8553224e0b94229827b2296100c1fd8c5501be2e120b1c4b7061e0c6c579835302c60f441c9431b8712058c18d897d28350c6e18d8fee87a3129c855438984c246244be83d0861f12dc1df83cd062a2bcc1c4897d07d613d418e830f23a646649a489371922114c95f43eb95e60efc1e683b9094e43f21dcc07d15e50e261df83cd052e0c8418d91d285db0bb41e683bf1e1d0bb676a83c31d790a5e176829686370d345794309850a1c9214bcfdf07863f9a01fc4f7007e1c042a1845a84f7158c2aa425b83de210a11bc25b096e00c4069823684b712dc0378387006251b436e9451046f12dc0d7806f00620ea41d987c108960ee423595dd071225fa10bc3cf1af9068e0d1802e840f0654283923118ad072610b8688821b1dd418440d58e0213f410e408d811a2ba40888b75021a52d406a41bdaed65fba046c10d011a292425b8add052e016c651823f294e33945b28b550f1a32945a780df0982404ca0791e4811b2dcc0888b7502660fac0ae805b096e023400787fb05fa598c59a879303ee2b7409481c916aa2834451921d161249a4496945f16ba5afcb82408d838204445ba83eb02ba12dc02d8b7315ba07cc0de81c9011a2d544518b3524d24f04a1e861d097d044641980e981d20fc408842038b0a12da0dec133025212da0ddc11101d105265f684b682230574015c111029203d45e681bd0376080c02d84b704b23f2c11b878d202600ac103877f137e12cc6fa420783e638c46fb847d09864d3c0078e0b1146229c93488a1272a4f94c0380fb1b3233fc914889d1bbe11940eb4203822203d425b825900b62ac43c697b3158906f607a84b704b208f402d8fca837704440a484b700b62d54524812916e505263fe827b243a2f3425b81bb01b2080c0f981bd029231e40ca8c49040e202c12d4149a43a192499e8a910b460c6c6ee8e0900fe052218dc5410d6652c212dc8a711723772101c4b7179a06ec06c87fd0222016c101823724e631e40ca905f158e3f2a0ddc111090905760ae800f037639220ced3b5061a25ec35091fe82bb2f241f9819d02ba105c00d806f002e392467b8e23033a288c90f83291c42594c12d801d07f1096e90f879327821fd430e8e2110461ac40eb84b715820364aaf8e130d4213342688501084e363c7a6818d23f6168c12d8c570e4a228cbb5950f185d057620b819d003606bc0ae8c2f2c2a104c5b5415d9c46067425b93770cba22c45b588a5003a1614560407191ae057418d406180e2018223bc80d23d9097612e8471806242da237c031216e0f2c6be446d9382120418f909723ca17bc8fa4463ab9e09a2095d107215a0c7487241218eea04aa014c0290241111e014846c852b00a414a418f8052063a21dc0292a1910c60148e8681db00a4076411980520462194c029065110860148ea0882b00a43c8440d80525b1a203c0291a390fbe0149226853b00a453b42858052217a12fc0290ea508e6014943683df00a493f41e980523e620b3c0291049057e01487c2825700a437c402f805200ba088c15f0222383470488451c1504465e68ca3080a00743f9838902be059c095819519ca0e2c0f487951bc2321c7178745146a04446fc41e999ce33f46268745146a0444676412b82562dd20b3c7f30712057c3d9805b047e44220afc7f30716328c11f815f260211ba0afc23f283a2f343f983891946101400e816702be30dc5ba8de104be37e20afc7f319460e241c5941d179a101400e81e903de057c34a8b711866065463241efa4ae2bdc3998bd882bf10c40af41e999fa2c242188c4c82cf56147dc89d70509047e71687451bbd007600e838b0ffd007600e801707dd007600e8f9b2efd027e37188fe812f186431281ee80af00a423b401d87de00a411c87ff054e01bc4778019002e016c1c48227003a059c0ba809f012e056c208861700ae047c01289ad09b60a7436e940d1c920c240c387250681047e014809700de0064954853516520d0435081af0fc6112c0db89da80af18bc14e401d844e08e43ff82a700de23bc00b805b07124fec0f4801d023e070c0e3840d005201bc00c867f0d063b04700816300ae00bc06784532e8d047e11c87ff071201bc00b82a711de089c00e81e927f607bc326811f080e4b94700440780b6103208fc2a70ffe08e4961875d071201bc47781e927f6007c0c38407023d0a76760840c803b00a40f493fb00320a9c5f3895f003a311c0e1840725860a745eb441182ce32ea206c9971c910ffe206952e87db12dc58c955918cd0ea61d483cb160d0ece1d983cb08750ece82e83bf20a90ea61f69068869b089c03e4315862a25e47694315877e0f3478642ed877e0f3480442e79dfe4d8c742422786820b9c1a6822700b63924358806f256a53d40d78017096e4f0490f82fd1046397c30e862f0c461da43c4871b05da47ec2268607257e10141f48199082a0c52173c1af096e0d3412e822700b6) (ReplayFast.packedGroup 6 0x356a06fc5e100764a4c7358e59032e0dea04ed3330c4618942048edb1e060fdc2dd85e100764a4c5688b2706f6037c735409584a619f433d8051012a0774138809d02b2118494b80c111a60a6a04ec09503ba09c499995f30bc200ec94986230c4a3c947478f0905c23cac728872109fa076c04e840904923b820eec30d03b9025625b95f30bc200ec94982650016097c1868d771e323c4c78a8f1f101a09dc17882a1012a390c27e858718d60b4476d4095861a0252150c2cf0572390c1bc8eda84ef57cc78a880d1a6d097e02885e100764a4c13b82e11aa6097a13bc15904bd09c6b488347226109960288253252e030426e872f0dba3d9414d415980b60a8418582372666129c0ac425fabe6178401d92930c4618945998f131e063c543909691013a4ccc72185bb08123b6c27e824987ee2c920eec67d0cf611720dcc66d0bc200ec94986790af209da0dacf19063239a20d2c06f263d00ee01d931f00de1784b46921d0035055e2f0800b061e4c641884095943e3a8a01dc03b096d02067898f1f1e2a39a476d8547101a0ae4637403b83ba00ec1ec83e50c42186404080e10a4e36dc04086190c42077401d83e507b2038429382dd00de06d404a815706323c4c78f8f150016151c406929718de0ae476d415783ba01bc78c40e18e2e069204ac1dd00de0384734408181c200ec0ee806f01020fac0ab8e688103188c30c81dd00760f9404086210a4e01bc0708311001601540da85e704de025416980910646055c173877a82af099477e408183ba01bc0708311001600ec1ec80550bca17842f386230c4a575438b812104f24bd40d897e7010208f400d40818cf6188c2178081107619f433d845d029e3c42070c03b00aa077403781b504a6188430c80e103720c3cb8c80c104e2055c0b4829b0a4e0b54aed41b9836a188430c95f30a4e14840b480f481c300ec310861907d6038416f8db70a4d038601d83eb03ba0f641f2806f04a617947898f1f1dfa3c0c25a870b0f760924aea80e104be0b547218f1d0ec23b6c0dc837c8493188430c8448807712dc0ee8625049248e430c86210a4600ec03781b51dfa0cec0bb8ea2849300ec0ee82490e4201bc7b28efc85cf4fb43a0403b83ba0dbc1d482e700750ea60ee836f00de06d425b878d061d0b9e0da955a849309242f08c78807701bc01d42779e32178413b8b331bd509de73485471e2509260ee806f166507762f0824905ce077413b804b096e124ca4783a9035e0fe21d4c3c9075239641e78e6e87f311b463c42778c32188429387170fce0774312923904ee178459985bb16c909de30c86210a4e07740da86230c4a09dc91c801708160c9a1e4ce8f079e3cc21d4c31f1d0a0f3c78043139cb239bc1e48e6685cf188430c91312f8e149a124c6210c32092481685268493188430c89d90a4205a407a81b584a617842f386210c3209c42e585c9096e0ea41fc805129c223dc97f94510e2e149c04a9131014600bc0da80c100160b9c202824885cf0b8418982e687f30ea425b82710b9219e4310866d0c3215e4a47804b0a4e5f1c1fc8227085d0fe6188857a875301bc13885c900350c8e7378e6b1cca39847368e570e1620340ef43119cd20c4477e424984920c8a138c6210c32148caea852081a31784138805900aa09b406884050fce0fe2068c055012e178473e8ea3035e0344211432380fa3a8a006c6190cda003435e801b035e0c8c186807d094e0ea21f8c4c9025a0fc44088102885b3af4009442983562ad220bc417126a4db41a2852508d1105e1de8af3257a3d8a17bc2f70ed202d429885e2807313f43688039291106260c483ba87f33a9473e85ef1d610a6e31286210bce0a6a1f8c5991f510fae38e805504f10f4611f80f481f31ab42f0869d01f10ee61eb801087133b440918997021a188c510436b9022468219dc0f51cd216ec51d430590222f7207cc7792e8e03e4182432d8fea47ec213406b8d3a01aa0a5c3bd02950c862d6843c823f047c64240d58072035218dc4e909a50aee12a921a8243095c090429f853e00620e2c1c50031091615d8018834b07141224103834a2ae4530810315010c3e0058efd06263c62172d21d278d001e028804b000d081e3e68206853701e4017429787b25a1a07bc0f700310a4e0ec836a84c3488c2168a7084873d1c79e85ef1e85056e171815b072908ce3b380bb2db9079603186c706f906761428460830b003c209808c82df3c241e08e8e82c701bc3908341086a03a2090c731024103b68d78321227503ae0ce80f480270ee4009830f13b603ac0f290aa81d703b400984b7061e455c579805b2156058c0b7824302ca03aa0b7c3bd13b60124ba1863d0366259400c8233086225fc9e382970c022aca0b1c3bd0f9e10ac214832d101a2bec20182db22a1004e00980ed861e2bcc1e883b880272bcc03e8af3061e12dc009816302de276c1de91571ed20a6c27a897d01da4624295801d03661804ba19153062a0d04229880b105a062c8a684f91bc503b607682c90a7615b48a6870b007213e4262891710f202e481b8a0b215505be14d8f6909ea051c164826116da05ec4c89579224e455419980632b364bcc8a588e1093e0e0a0b1c4b713b60ef40b193b501ea25ec31e80c10c020a2c19d918882c712dc18780eb15e5004e0b783bd15e6)) (q (ReplayFast.packedGroup 6 0x553c1a283b681c3007c00687fb0fea0382052c01f001a1fec3fa805b074212ac1c280a507ae052c0e640a580b612ac1d081c50652007c25d800d0ff61fd4a5a8823243e0d5422f94eb1ade01763408158803f071425d800d0c3a18ac02d801f0ffa4874052832909561c8c38b8385015a5f1402e40a5803e0034a5a84bb0c3a2a4409687f900b612ac21b97c502060394825401f838a00343fc862b00b6007c411921f071a12ac05280790eea4b4c3bc83890d72555203cc05b0956487c41184bb001a1fec3fa862b0c5e1874a5a8d6f29d61af4417839105a20b74136807900ad029602d801f0956487c411800d096e12ec07a81c50ff61fe43fa842106aa10dc39197c508b235bcb038ab307b21204202401f801a187425d81c50ff61fd4315805b023a0e842558329070a1c8c38b96072f8a01748988273014a007caa681ac80bb149c030805c823b016c255838d047a003430e84bb0ff61fe43fa862b00b6047c99e86bd2d1a19c441f811d086e5f1208ec4b701ea0714a5a8ab3023a0e4416f826f0a4205ba08fc4bb07220e3435c805b096e003425d80f50246552c11e81c50ff61fd431194b50d620b7c16897c51566047c417811d04de07bc11c923b0312046208ec1d724e211ec08e81b31cc6271a08fc43b107e09bc00840e180b60f5c0a581d6819f59c43ef83070e422c62006c4bb096e016c06780e1001a0e844cb94b5090e2104338867f0022056439087170e4609bc08f80f52f8a2acc1c8945f06b6498c7d4411f80b648747008d6100ba5f14030405d80ba047c7c64159896e016c58c80f512fe086449a834503e21c7c7858571102216fc41792631d8d039682892552099003602d800d01c3053c255400d819e1c643c696c1243a1ff4388871d0e3612dc02d800d0eb6555c148897f0ace34cc20b400d819e1c7438887190f1a5b0490e869f0ffa4f04a5a805b001a5f140708385015a3bbc641400d8f1a1ac44bf855d001a02fc49a868503f60042070c78d0d3e033c36e86db10821ec42df82f6819f033c070809f00b6094c12b8f671631038600e8ca3053d033e02d84ab108203947b280e1243a1a7c3fe814f296a016c2708997103e07a40678cd904720e3439d9451047e008ca3d81590c924cf42b08d4a82b314ec94987df080a553cbe2810304863bdc82382932075033e070921d01ca12dc0ac884109c234f434f87fd029e4f04a5a805b0cfe1a0c40f81e91d8238047398cd9071a552c39c873b0b9a20bc949931f0d764934067842507de04640c7953b001d063e4078a4901b22b6c5688acf15ae5f6c56940e5829e056402d80e5163105663c489d729410396070921d0ffa265c420838d0652207c0f4829d047e1cec1c88d6105d503860a7805b0f1a038458c83d1071903860a780e501c1053e9e0952d10810396aec838b01e9038607286492782038441d9663103e1f7c00883d305be0b440c740e180b6039432784e10f1a12dc0a797c5278252d40ac8ab301c21aec4cb8329103e05be11c802324ba040c7d54159896e016c11f8d70829f0394324888103d2265a072c78d278252d425b805b0d62039411f80f5132e21041948123163219c433d867f0d06207c00881e9053a0e44aa58f650d7a08e4011826d0e761744b0c80cf09ce0fbcb46814f1266096408cc1190a2a040a0a7c0f516320f54be28f451566040c08ccfa71f46333c7d240e5a7821b04362867110765c34070c05b096e54b43c68d7081bf46d47be91b903b245c206bc721065103460668bb4813b1dd43b48602812f01a4017403b847e006a005c5e10016101401d409586aa0e4a01dc00b0bc22d9a005c03b001636dc03795110e3a09f40688081894e01f201dc0810016178401d929316661c742f285e10fbd02060058db70bc2179c02a8081012a0fac16882df054e035c6db85e100764a4c7fa816b01ea075429d8f131c863c5476d80630071020600580551b6e025c3168080812f17842f38095812e06c2040c62300160fac16882df0c421864312867504a636dc02a8081012a0274072968707b210246bb80d70cf620ec78880df070a038424688112ead03862f085e7045e06c206fc67d0bce18941c98119029d027633e86790139025616882df0c42188c3bd952d0e810206b4383d901ae19f433d947508c1002e2f085e701020254005409d819e0a6a005c5e100764a4c0058b3312220202005c09d0102178401d92930bca179c311862500de12dc0ac8363076e002c205831905a239ac72c92f10bde39ba04ec0810bc200ec949809d12220b8204ec5e10bce025602a83d9036d02060408f09012a06bc0b783c31aee3cc204acf1901030254040929700160b4404e81b5096d02760d784b712721b9c18c8312810317842f3809d00aa020403781b68103020404e86230c4a102433c866d0bc200ec94980950af23b6c7818d7707ee39a47898f1f1c86151c1e18d5b1a1213f40708f148103027433c866d0bc200ec94980950af20c2c16e968b2baa020204ec095013a0c2c16e81b90e42574a04ec0950cf219b42f0803b252615e425b93330c461894204809d00de06bcbe380df082607740cb8e6683bb0f041fb8e80832f178401d92931e0a38fc783854709fa2d1a06fc5e100764a4c06f81dd032e0f041bd8f0483bb178401d92931d163a3471b854709fa) (q (ReplayFast.packedGroup 6 0x3e472493c100221874a0693fb0952020404c830881f30e2c253834d002601bc0a780f90c7a4ed424a414f802606bc0378471092a0f2c95e8d7c81f30d3400981af2cce0c5c11b849707823fba04bc047017a025a06ec06d2f6901c60ae82291759004e25b8071035e0d0422580dd00fa03e400940dd80fa0d04229844b00e201bc25380e90d62053c41f861d0c5e188c1aa95590fc6110406e85fd03d606bc037863d0765004e253801282bf1584029950882b31c6495d402b89da539c500400d801a00aa0a5c5cf0b9a1362038c07100f9042e25b807180e212c2084c4dd2a5a2802004c1090012042a093d1bf063e405a091c603161a5764aed87212f89047e88e91151ec20764865411d87b25bc208cd1f522ca0c748df40eb806203aa012c701004904360058bbc81db018c36390de81d7085c89040c38352068a040c06f030e58944cb4013823a42ec1df82ed002501c603e80c301f20d3404080eb00e2247c08f918881d70d0400b806f00b60434074815d27820fa4350842680e302041a680f901d6030c03880c1276a04cc0764071835e01c408c8b6d023f0fd409380e882330c741df83348187030c07c834d0102046403e806f160a047c00e897f2ae2201c074411f86822c1400b81af00de016c95e88e3021a06640c984051dd61a8421393c081d701f407580c30682005c037805b0fc6392435093c1100e0cb2075c0c301f20d34040806f003206bc02d8341131203ac02780ed02660a449da8285018204463928e4881db013c03e80170682030c07c834d010201bc02d846728421f8cb3a8e491c7a17f49e0921f003a05943c28cc52e861ec4177872506be27acbbf40eb80fa06bc0868989068210fc24e806f00b62c144ca807108a603ac07683bf07ea451420780d91c7a00740d985e90bfa17fc06e9141064a261c486890302221262086c05b1cbd03ae62f8fdc818701f406180f9069a02040d784f5021a06bc03783410896113c58283cd079e3ae483680eb030e007495c410d823245b2061c0f9069a02040d7806f00b6043403e8341002e030c229844b08a20c5408f83ff0182013c077801d03661a84176818b1e9a5944724411f835e03e41a080c3089604761e683c30859030e086807d002e0d0407c834d010206bc037805b160a45b4186804f07860f345059189188e061c227844d0d424ae4145801d0186158471e8ec9027e39d2086c0f9069a02040d7810d095a04662258340821b276c0d741038d42134a07cc07d00de4c7c0b18017035e01bc02d80e902ba397c40383e905160612012c4fd0e5600943a640e5818e02f458240e182c623dc58640dd889611440e440d787b207b4067c2d32b7501e603796e504de0f6466c807908b102fe61e80cd1b2102d62828dae815b19449af40a59532295406e8ba6811f45f48d1904d074647b203cc2570606096a02ec031092a3ab4280402589fa25ac4b8890f10ee1b4406e82808047003402d802500ba17341278023037a60142cb897f1ece0ca436f83bb064e1b7c4bf8219126a0832011c05b004a1a7c02e8567001a093c2e683970aae15842df921d0046380c03c808f0482359a047c839103e208c3d486b10ca248ac966823b052200441dd84ef085208340f0867680f31ac44cb937f0c3a18bc31187f513ea47fc34280ef048202fc1cc8d6e8047003402e824f00b600942e685670b7e0e5c01180790522565c1b6407985b20b441ab8f0b1d8e20449314061a3da07648f2405d804a1a7c00692cf0d86187430f865102d60904420899711365e42012d70d004a187407a816b293a1b0a012c6c502d603d2011c0c11ce1007e4298d7a801b52d425b805b001a18743fa87f90ff612ec00f878d0a2248749678a912d4a157c01180b5243e597401283f10e3249e46bb8ca1041a1f82012c01f0046003430e878d15221fe405a921f2cba4874b528511097652d402d81c5004a1c7421d402587e212da011c00d0ff2007c3c6921d2d4a1a7c3fe861d0a2212ec3fd87f50c4612dc02d86b10956027c1c28329015a1c6438e97c500c2163c702921f077220fa00fc4bb001a1feca5a805b003e008c1d084ab00f2009441196e5243e10841aa97f908be53ac02e4025803e008c03c805b095600343fc8385073a12ec31594b5096e009458c8305250a1cbc1aa85a124c63b7203cc25301ad009602d84ab070a12ec006861d0ff61fe431194b50d62023c07a8291017e1a7c9678a910546155cacb868510720db2011c01f0976003430e87fb0ff218ac311862f296a016c358802500463d9c07a8291017e1ff434f921d259e0a946b0920b0aae057c255872105d60e42011c4b7001a1fd400f802500f212ec30e87fb0ff218bca5a805b161a2c64129872124f235dc0f48f6503da033c34e831b05be0b4441f954b0472008c08c80a501c2294c90e818e81c358dc18c836a814b54eca9c8cd509162ffa03cc05b2bba03e40674025803e12ec006862b296a12dc02d8823243e0e342558025011e1de41c495790d3a4ba435c924f1266166c18281031db9009602d84ab2dca0e8490f8823003e12ec006861d0ff61fd4a5a86b12ff2117ca7580790d022c640ac85010fbd007e25d800d0ff61fd4311805b0d62007c05280e11046487c1d08025163253ac6b7953306890096411805b0712043434e92e9004a) (ReplayFast.packedGroup 6 0x27c002969f209a47cc6398581017e47aa052c013054e46ec0528043059647b2052c013000a027cb4f80a5017f173c00d40a5802600148f9809f209a47ac2c080a1801a36bc0668bc0813b004c8dd83e123da02741668072813b004c00283e123da027c82691bb23e60ce4099809d01423e3c1d391e5256e4a342b0828d23d6000600784ff00010286009816905a647ac634928d09ee479204ec013000a0f848f691f32376027c826969f006a4a3463991e50b020e9c8f581691f1d00d600984f1000a47b404f904d237647cc19c813301420a347c7800f0003000420d841f2ee60e0a000c0010e9e10645914005802600148be809d07c2004c04e800522fa46ec04f8081014a00d405f817b161a491c2e3801a817f004c006809f209a40148d1832b045900d600991bb23b6127c00991ed000a45f404e8081014a3e3c1af8b0d02da47ac27f91bb059a003404f904d026600d463140a580261cec0b284d506be2c3204ec013000a45f430186d31401001600991070026027c82691bb0662019c04e81731f1e0acc002887125e60a0c1fd91da800b004c052809d02da280438b901302e63e3c01991bb05661cc404f904d00ce04cc04281db212e0014b91409d8026029404f809d02f6575450040b98026067a04ec013237605947c782b323d6029404f904d066202fc301809d0212476c05c871302421ef49e080e88173004c8b081651f1e027c826806723ea02e48e683fd078e0a0c96296da8173004c8b091f50e1a05947c79611002600dc09981d708c60ebc27c81210e2a4792002c0130e2e0acc04f904d0662019c6bb83d923ea47341fb82831192233c952887703ce00147b880b8817f004c0528717001a027c82691bb066209fc72680e9045a33643d187f5278213741b240a5802647b48dd809f209a04cc29b837e813f004c04f8013014a46ec0408153161a003400d98112af203a4b31826a814b004c497409f82c2441a04cce151401024e009933d00350206009910680fb14dc8dd407980261512039c5451f1d00d600991ed23760a9c1bf917d0da6468c039832b006a0e0c84b88e51aee25b4be2874e80e70cac0394077802613c427e84d923c901ce1c1958f017101760b8910680b71514500405785620fec58940278096033c16986db04f10036009800d0035008e35e816d0d81002e01380230016015c49f83710459015e00980771ff5009e009800b004610bc066805b1402009c23d8d1b0fc6049c8fa40278026002c011805b1402033402e806f085e015c1818027088e004c066826f0e461c841ba91bf1ff60364550866b153d016e00980cd00ba01bc21780230016015c32888230d6251d43c68159257614642668b8900b6115413d8bc480b70d0c68d40578026009c3288823161a1d6c38e805710fe4ad4316845f08b220ec206836703fe0edc31780d680af004c3ad8b0d00ae04b45f18fa908e6410202bc78d0c5a1a7c3a380732cf9002e02e842f0ca20e5c00580570726004cb17882306aa0d4c421862f0c560e646f9841480af004c066842f0016095c1cb802300ba0e4c180835506a6210c31587f51be6015c68d87e300f9015e32880c30d3a4c9a005c013072e008c02e842f0ca2208c358800b0d3a015c58c96e10726027c95a8213245635b40ff82011ade18bc14a40578d3a1f640d580808017004c1cb802300ba10bc32880cd00ae2c64005805b00f2346c8d391f50632405a03cc013072e008c02b8b19085e0174328800b00b61f240408079072502061cb82dd0ca228ac0f6405b8026094c41186b12ce21f8c39089331aee09b40f7805b0339015e55f80130046033402b8d1b00fb405c03bc0d9127d015e1cb805d085e19440e580572dee157c9674057872e01740e281cb004610bc1c980130ca2208c43f878d00ae117c22c81c7051e024c06481ed2d4a0a5c1754023885e008c32b80130d62208c02e842f00fa03040778053276a4cec328850101ea1a7c63c807705220334040809902322204b3887e30d124cd410593c105460dd43fa8013064a14ec3ef871301bd02660098d1b04160dd484285ef2369020600980c1276a1ac4411842f00ba194428080f50d3e31e403b80cd257e2afc22a8af3069e346203ec0130ca2140407a869f18f201dc288860280ef004c7b38291021a034ca3d8051033a47fc08e893302ae2cca037c0130379017602e8211048210bc06680770d3e0294037407780ba10bc41186b100ee18643248c79002607cc108807d01b209040668fcb2a66417c0ca8b3e80fb03345248a9f25a22a8203bc05d04220904360842e80df02fc07a878d1fa9017602e8013037a090202ec013085e033441186b1041e0ed45718c13073603641038c291f961924280405b838e0abc0f640318026091c09540178036004e009810b00f9004e03e80db044e005c253805d096e0c2c00981af00de00c49e0861d08824fec08181b301d500c602d81bf00fa005c29d8227094e017425b806f2f8e0694185801300b600c457a911d00ee047c16782d12efd017625b807d021601f41a68013094e125404084a7069a0174009846f035d01761a084a7002601bc02d804f00ba026400e974302210266027801300de00640d7805b05220a14392825d19190176009806f089e4af4623801d0c9a0172040c4a7002601bc00c805b0682)))) (q (q (ReplayFast.packedGroup 6 0x479417985610a265e148f682b523e900be0098015008e00cc30180c1237641348b08005005e45f403382a91c6a232445e803b04ce03c48f2403b802600cc01cc00509d900be0098015008e00cc30180c11c9a001478c8f1b00da59349b6802f0a3614340e19697225e03a2019c01300663e3c0068015008e4134002833d00720a9c16b91eb22fa11d43b39249234500e600980331f1e00548269161000a003407a80f3067a14ec8f282a705ae0114387917d2b3e300c46483bd079631644879097188e17a450c4033802600548269161000a017c01b800d072e25fc07a82a70a7600ec01980f323da4794381872909fa00e43688915118625c4bcb842b0e9900ce00982a705b245f4acf88c9117a243c179803323ca425c3878a19009e09a42f480e68077004c8268793000a47acb20813d0b022a6c0668a568067004c15382d905e645f48f283cb16350056009904d22c2404c5008b19002a00cc01d8f8f001a004c09a800500864e648be834b0e11010e009805f026a02cc002832506a245f4156959f119e21dc4448e29020a07541088241220d00ee0098a01006600342444033802645848f682c5002600cc8f291ed20262c64500800500763e3c27e975510e24bcc006959f05ea45f201dc0131632280401d82d706a2003401fc005072900ee009916123da404c01e917d2b3e232446888bd12a64e14009916123da1c0c18280c48067004c8b091ed0e06404c01e80b31402001416280331f1e04d402f89b3007e425c021808909e200ec22291f48087004c8b082c5202600f4125887110e6216445e817d2f2e0ef442d9610807f0b1401e83cb03b604bcbcb403b802647b416287290e0611dca6c89208067004c8b08005009a144cb27917d18060f2cb08801d888a425a00ac01304ae413480980b30f2600148f581390b0200547c7801d23da00fc8f2804d058a02648be82d704c229a200ec013002a3e3c002904d202647ac09c89b30b02095c01e80b304961e4c1718dd722fa019c1a58107110e2214948886110c600748f285750a862abc50c80e304c206440249096803b024cab34015802641348f58581202604e40598793002a47b400e8013209a404c8f58139000a47942ba86af0a86488c557401d802647ac38a82c30026413404c932d22f900563818729058e13fc6dc40058026027c8268005003a404c0199161008647b4381805500ba3e3c040817723d613fcbaa887912a60054ad091f2802b004c02e8f8f007602040028055008647b40199161013e413402f813302ee47ac00e8b190ef2404c01e8703014a479427f84631e323c6c1f6952d1e5e005406588230d0a016c8be92472c22589c38f85fb09b5016e009804323da00cc8b0805d1f1e04cc002808102ee47ac00e901309fe1c0c01e821c80ab004c02191ed0066458400282c700e5010e009803322c202747c782c30026016c02a8005013e0074019809d1f1e1c548f286fb2026458401e904d0086029627c85432eca5d5204ec013014a02748f940a58026027c002805b00aa0b8c25c801b24521d7204ec01300b6015438a91e5003a404c002817523d6150c06e917d0822027c826834b19d9016e009800500e600ee009809f209a00740198b19000a0d448be835523e6458480980b302660ab401d4055802600740198b19000a4cb48be8055054e016c8f9873107da4914087875680b7004c04f904d003a404c0598005026600ea02ac013000a01cc009809f209a0014996917d0066458400e9013016604cc156930523e600ee04c80428067004c01d871707c200cc8be403b802600ec84b8055000a47b402d803322fa0b4413c405b8026027c826805d1f1e016c00e9013000a1c8c8f284fd2eaa21cc4879295008500ce25b8013003a404c02e8f8f0066027c826805f0076425c02a805b000a04cc13c8d7704fa0b7c8fa83bd07b211dc8f691cd004a1cac37f83f70f76479414480ed119213c44ab93d125250266033834b1fad00ee02d800500760b4403cc00d04e900ee00980050086004c8be805d1f1e001404f801d0b4605e401d8079209a04cc1c782df23da0a1c0c140798026168c02d801d2026001404f904d070e4a348f285750a8613e463080cd07bd0176009805d0009016e009800500b601ce02e8f8e80b7004c16791ed054e04c415b917c808724048f5401d80261fa4002c013003a027c82691bb000a47cc19c8035801a08b200ec013003a280400291f32376027c826805b1f1e00d402191eb0b0200340398daf2d3e590405c8da280e7004c29b4035802600748b0803500b63e3c01b82a7140200148f991bb013e41348f687031b8a13fc70a91ea80b7004c02d4035802600745009161000a47cc8dd809f209a00d48f682c1008647ac2c08c732d3e167c2ce964118d2186c3378c6d09fe16c47c7815d02ca1afa021c013013100d6009801d1402001401a80791f1e385400991f3013e41348f5858118e65a7cb2080b918d100d6009801d140245848dd82bf00e5007600991bb003a45f41588013013e413400291f32b3e4bcc47091bb067204cc1c1801300f9007600980a5006a0274634804323da02fc7c780ab003a09d205fc01309fa4a348f2409d8026027404f904d237600148f982d505a647b47c7817b074e479402c87230296006a01ac0a5017e0b5401a40bf8026) (q (ReplayFast.packedGroup 6 0x754278851323da479438095a112de23ec0138a8f02460fcc1de84388073004c82691bb23460074004827f0e5a5d2c46488d12baa4a94965895323da08cc21f83b123ea35dc070927b212e0ef48e683f702fe0e9436580359022023a019c013001200948dd95d523da1ca401982d322fa00d48fa83b112d24bcc19791da806b004c004804b2baa47b4169917d006a4134063806901220ccc39480051aee124c84b83bd07b647349c1847907ee3db4ac488c911a215f4952890923b64b543678973093e123c5fc4035802600241f388c911a24a944a983b123ea35dc2499097077a0f6c8e683f702fe0e94365881103bd00ce0098025000a0dd48dd40258026002400280251f1e00c616e805a804b004c0188005004a47940af9013001a00bc1a98154804b004c0048031000a00341cb82df23da4a5c8be80250a7607641928392804b004c0048031096e0014006839705be47b494b917d003a5c648098811004900c6009801d0012468c01882dd05be0b447c791ed22fa389c031833f2b4e233c468887712a600cc01a91e50e0213f43a681cf08ee425c6bb91f4806b004c00e800900b21c8c98f8077039e425c1f2923d23e900ce0098009234600c416e8f8f05a245f419f801d2b4e232496582df0ece14ec030931f0ac2404c05b82ff00260ef48d1833f003a569c46688fb0012476cb1b83fb07b60f648fa909708ee076c21c4031801a007413a402b801a24fa00ec02b002646ec00480311f1e0b2c00e403180260b248dd402b854e001402d401dabaa47b2004c01322c2002400e8031054e00ac7c780690066280458c800d06a600fa019c013054e36fc16291ec8057004c16382bf055a00aa018c013003a00cc3018a01006227f47c74031802600d48be8081001200cc0728a010c0646ec00e9161000a3c6478d803706fa00e446497f3276a22f48f290972f3a1c3c8fa8269077a0f148e682910062087c4ae897f19f6115c9474031802628040029597001a00c42df895c806b004c01991bb0012180c8ed833706ba00d201cc013006628048dd801d22c20df49628038806700ec009916100663e3c01b801d00120014192835706a645f458c95a7017a232445e97f3009d00ce009800900a6075c0198b1900760d5c8be91db07f6003cbf884030756025a019c033001100ee006802f800a0e4a00ec0130012458400e82bd058a0aac015d1bb23da4c948be401d802600240178f8f00a601a48b08005007a425c0208043008a00ecbce801d04d247d438791e50a2e559c02680a90bf617dc171802a8077004c0178f8f001229ac01d917c808b004c0219161007a425c0208009005e3e3c029806923d600148f687030e525e5c0eb88c1118a0d1444c89530e9613c427b91e5009a1c7c26d93cb012217a40ea817d0335010e0099161007a425c0208245001200bc7c7805323d6001458c8047012e05f402e91ed0e061ca4bcb81d7118223141a2889912a61d2c27884f7278e47940ea871f09b617a40cd403d802600bc7c78005008647b402288bb00aa004c0178f8f00920024029806914d602448be817d030e47341fb805f23760604464803d254a56fa02fc00d06a6056a022c013008647b40178f8f00920024029806925e60174535809122fa075c00980490012001402283dd239a06841c0967305c646ea02ec013000a0156301800d2b9901160098069038a128c0224043802600240178f8f00a647ac8b087430e061ca401e88c512a61d243a58477008647d201ec01322c209a401e81512025014e009806922c20ef462c83cb0032425c0248187008b024404b8b188087004c27884f7088a479200ec01322c2099c9c2826323ca47b4b0883cb0a2e007201dd16100a622ea017c013005e46ec8f58009007601141a980432026050c02a405b801a0e5a02ac013264a45f400291db001a0d243844043802647ac01791bb0076011478d800906a63c643978793000a031c3bc808703fa13cc992917d00c64584156803709d6479427c8043011621c4029d2f30bf2476a022c01322c20024992917d055a00dc8d18b19017a010c19f95a7119e21dc3b38063011602142d6879a8077004c01791bb22c200dc8f58009000a47b43818729058e13fc3a5896b117a5e5c0198b19017a00ea019c00d000a1eb2017c01300f647ac00491610f2600141b78147057e180c01791ed14da3724174835d06ee1de4a0b402f802600241b78603000a00bc8be8e1b04a2262c15d80e8805f004c1b78a0122c20afc8f58147006e079427884f923ca1c54029809309b5005619b91da8013004c8b08015006646ec301802f1f1e00dc15f8045002646ec82680c10086004c8f585810276017c19c808510e221dc441895111ce002436783830906476a022c013209a00cc8dd802f1f1e04ec8b082bf006e017c00a86030182001402281d5010a21cc45e815f009f4794387826900770f2c01d40458026413401991bb005e3e3c09d80150c0603040028a490087004c00281db00774ed484b403980260bec13391ed05e64792017c013002a00cc30180c1237641343c98005005e47ac09f8581156e5904a62402f802600540238033209a46ec19c9161005e0a9c01d82db23da1c0c70f8013007100ee009802f054e00540238033237641348b0800522fa019c71a88c9117a13b400991bb04ce) (ReplayFast.packedGroup 6 0x7a01fc04b002e0024006803700923d4446a80e8806f07443288231105623b49ab8223034e03dc014400d802e00fc34086731236588a004c04b0c6203a2003c017008e1ab42be804b064a001c002864f03a21fecb3182f90ce219ec3419618800f00bc00380430bba00aa003c0e9006e00240218325003a15f4096802b0202012c066800d0f26263400d848b000d0036015804303e600dc017857d019a4874006847f114a138a025c017001e00ac074804d0066012c01180050642010a025c04d0096014490e803680a3130c015404b80960334c02802c809b012c066804d0046011400b85c32f82005c025804d0046194c06680450b8600cc007801d064a107403c80a318825acc3aa922915224cf4657404d81d2012c00b865109e20334002802b001e011402180fd03e6124410d88b1114a2a449a780368097003c0468419083e0092023c6b503750106034804b243a029a01fc00501d100ae015801d81d200740218005005e5e3c0ae88550061007600e802f006602342a88027007e00dc00b87f1040a35e4050802318f230b42c44001896e0134000401d802e0074019804718f100760ea8211006610ac0eb869d26fa007201fc0e9002e3e6c34f808d006600fc0218041008f00bc3e688530e66009a021c117005901060898c78807f5db400240379772033401d401f806631e401f801f008622d401b403f98f2211401f8041116a011a006c00d0169013e0068b3e809b003461e4047801a36b2022c00d1b5d010e0068daa808300345a2403f801a2eca01ec00d19bd00b60068c10804b00346e04021801a36d200dc00d1af500563fd81d126d5002690e8005801a00e45d6800d0072370c0068009000a31e400d81f500722cfc96880328013601400b4005802e1a74943800d002e00e40119273046a24fc03a800d002e192401e8a91267a00e49398235127e168c34e801b007e2cfc0108009002a0064002800d0bc21a6c0fa86b101f6088410f814d111a223c1f188a50a5a08244cc8685031a3d6c410802d03de0ca4b0c843a803300345014005801a001400b9273046a24fc00a864915224cf400680188043005c93982350d3a192403592590fea4f1c053802100da009410c86d503a5009600681ef0652344c3ba8025045900fe01e8017007200349398235267a165c59f803f001a4cf42cb800f0a1e104c1d68328807f00344078372807b003401c801724e608d449f933d0b461a7400d869b103207d401185d1024a2cfc322807f00764d3c14c8ba11146229c45686130c2218541b983e3121622844d580af2fee140a01dc00d1b5100e621980328037006c0174037801a2d0a01ac00d1b85007e0068bb08037003400f801b0aa200345d6800b801a002c25b401b806a003426f935b154e006c68781151a9900d6006801f803e365a019c00d0941008e068800d1b45007600686490d3a49cc12081130dae192434e933d24e6008c0bb801c80031e340004031801a01c2017c00d0801009e0068bac8027004c094402580263bda00ec0130291006e00997ee802b004c720400980263912003c013208900160098f408007004c2854001800a003449f80130036004c00191bb000e3e3c0a09013000a04ec826800123e6506c00980512af2180a003c007000a002400a85bf01e900560098009008e001c0018e4d000a00548268069012e55acacb81f90b9208949e340158026001c0068f17002a00662e480fb01d212842198daf1b4603fc608973f0b2e0234041800e802b004c003800d000646ec00285d10a3a47b440884a51b8100260098007000646ec00091f320262c3409b83612099001e0098017000646ec8f58145202604fc82681471f1e441c009956b017a00048f9800501d2001c68287ab2b11001e0238005043e08941724003801a004c001800123e600141cb80071f1e0b7404a8b18800f004c0019013000247cc002813511364132001c005072e000c16f80088007004c00280071f1e0e5c001917d056e018c00091f31c06468c1268f191e36458417580370e62226c8ed904d07f602ec09e902523d6232446782f3117a479449084b50e1e47d443497930e2605f41de83cb18b24a3c00c909729d6059ca99400981ea004c0038f8f000645f400091f3000a14ec1c9889b064a4134030813d0ac247aa003c013000247cc7018003000a0e5c44d82dd05c645848f687030069000e009800d000247cc1ac802e800300140048003000200540034001800600240028001002b0b4402d4001802646ec00a80132376001453f8013004a47ac001801d0012001453682d305aa0a347c7800123d9000e009917d0006001c8dd91db0666127c02b4007802646ec01291eb001200140a2813f000e404ca0d904c8007001402d80130062009c7c7802523d6007400482df23da13fc019904d08ea02643648003043900ce009802523d6009c7c7800905be47b427f80310066404c79981e28067004c0048031004e3e3c16f91ed01aa479402c88d28063004c0138f8f004a47ac0048143027a404c1cf904c804f00240028030804b004c0138f8f004a46ec0198141202604ec826800900a20014a0d4033801a00cc0028a9c8067004c012807c804f00340098009004a00cc5868027000a012ca0d402780260094019800900960074002803922fa0b4c1b4964d00ca))) (q (ReplayFast.packedGroup 3 0x442ee803b043231e4ae18905009e0634328912f015a5f4c35e40078006009a002c1330025000e0028003019a00b4015945311622294101802e800b0074066801b001603a2001c0070142012c00180170bc2192407480150009000e02580170012003401b941d064a007c0748255000a3114011864f244a0054bae80410886000c25b401f8096005c00f80e9004707443fd8255000a193c272963b2d66005433b87150bca08e49e4401f801a0024025803f1c96005c01b941d03a20c94122801f0ff60014465864f09ca08ac1b48677023607c4203978a803f00ac00f802324522e740148fb910ce026c982401f819a) (q (ReplayFast.packedGroup 2 0x75a004c005300a00c2003c0e900de001600b80390056001c01d8035000a12da003c02b0012001c01e4009806a010c0138009116222941014009808607cc004800f038203a4a1e821530060112004c0e9008600e401280350032202c40982fd003607dc0158027000600f4b9680b126fe011436d86710cf6) (ReplayFast.packedGroup 1 0xcc2198005006203a401280070036009c00c8003007a00d4004808d2b86008499e83290002165c10c800f0826)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38791 : (runProg 6 (evenMask 217) (s38791,get4 s38791 0) p38791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h30 h56 h64 h78 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u28 Z3056 28),Z6980,(R u1 Z3 1)⟩,⟨(R u109 Z664 109),Z4572,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1401,Z5257,Z1401,Z1401⟩,⟨Z2202,(R (R Z5839 u56 56) u120 120),Z2202,Z2202⟩⟩,⟨⟨Z160,Z3378,Z7225,Z160⟩,⟨Z941,(R Z4823 u124 124),Z941,Z941⟩,⟨Z1581,(R Z5410 u126 126),Z1581,Z1581⟩,⟨(R u109 Z2326 109),Z6178,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z310,Z3595,(R (R Z7363 u16 16) u30 30),Z310⟩,⟨Z1082,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1082,Z1082⟩,⟨Z1858,(R (R Z5583 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2525 49),Z6486,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z429,Z3818,(R Z7537 u30 30),Z429⟩,⟨(R Z1224 u56 56),(R (R Z5071 u78 78) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2006,(R (R Z5721 u56 56) u120 120),Z2006,Z2006⟩,⟨(R Z2755 u56 56),Z6824,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u109 Z3145 109),Z7029,(R u65 Z26 65)⟩,⟨Z755,Z4692,Z755,Z755⟩,⟨(R u28 Z1424 28),(R Z5289 u124 124),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u107 Z2232 107),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z186,Z3434,Z7285,Z186⟩,⟨Z985,(R Z4866 u126 126),Z985,Z985⟩,⟨(R u64 (R u28 Z1632 28) 64),(R Z5444 u86 86),(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u109 Z2360 109),(R Z6244 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z344,Z3656,(R Z7393 u16 16),Z344⟩,⟨Z1114,(R Z4989 u126 126),Z1114,Z1114⟩,⟨Z1884,(R Z5622 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2557 113),(R Z6614 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z488,Z3873,(R Z7600 u30 30),Z488⟩,⟨Z1275,(R Z5140 u78 78),Z1275,Z1275⟩,⟨Z2048,(R Z5752 u126 126),Z2048,Z2048⟩,⟨Z2827,(R Z6885 u16 16),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3262 u95 95) u128 128),(R Z7109 u30 30),(R u1 Z43 1)⟩,⟨(R Z824 u78 78),Z4742,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1477,(R Z5314 u86 86),Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z5993 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3493,(R Z7309 u16 16),(R u65 Z226 65)⟩,⟨Z1002,(R (R Z4894 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1742,(R (R (R (R Z5503 u56 56) u86 86) u120 120) u124 124),Z1742,Z1742⟩,⟨(R Z2484 u128 128),(R Z6316 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z365,Z3710,Z7427,Z365⟩,⟨Z1162,(R Z5018 u124 124),Z1162,Z1162⟩,⟨Z1955,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1955,Z1955⟩,⟨Z2626,(R Z6739 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R u43 Z531 43),(R Z4142 u78 78),(R Z7663 u95 95),(R u43 Z531 43)⟩,⟨(R u28 Z1310 28),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2079,(R (R (R Z5783 u56 56) u120 120) u124 124),Z2079,Z2079⟩,⟨(R u113 Z2928 113),(R Z6917 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,(R Z7181 u16 16),(R u1 Z90 1)⟩,⟨Z898,(R Z4781 u124 124),Z898,Z898⟩,⟨Z1517,Z5374,Z1517,Z1517⟩,⟨(R u45 Z2308 45),Z6046,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z268,Z3545,(R Z7330 u16 16),Z268⟩,⟨Z1031,(R (R Z4919 u78 78) u126 126),Z1031,Z1031⟩,⟨(R u43 Z1789 43),(R Z5548 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z388,Z3765,(R Z7457 u30 30),Z388⟩,⟨Z1190,(R Z5040 u126 126),Z1190,Z1190⟩,⟨Z1982,(R (R Z5689 u56 56) u120 120),Z1982,Z1982⟩,⟨Z2681,(R Z6775 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z592,(R (R Z4408 u56 56) u120 120),(R Z7776 u30 30),Z592⟩,⟨Z1351,(R (R Z5219 u86 86) u124 124),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5813 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6937 u30 30),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3063 64),Z6990,(R u1 Z8 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4600,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1410 u92 92),(R Z5265 u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,(R (R (R Z5847 u56 56) u120 120) u124 124),Z2206,Z2206⟩⟩,⟨⟨Z164,Z3388,Z7236,Z164⟩,⟨Z960,Z4839,Z960,Z960⟩,⟨Z1585,(R (R Z5415 u124 124) u126 126),Z1585,Z1585⟩,⟨(R u45 Z2330 45),(R Z6202 u95 95),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z324,Z3613,(R (R Z7367 u16 16) u30 30),Z324⟩,⟨(R Z1091 u86 86),(R (R Z4975 u56 56) u120 120),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1867,Z5590,Z1867,Z1867⟩,⟨(R u49 Z2529 49),Z6518,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3825,Z7567,(R u65 Z449 65)⟩,⟨Z1235,(R (R Z5085 u78 78) u124 124),Z1235,Z1235⟩,⟨Z2021,(R Z5729 u124 124),Z2021,Z2021⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z6849 u30 30),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3153 u126 126),(R Z7053 u16 16),(R u65 Z30 65)⟩,⟨(R Z775 u95 95),(R Z4700 u124 124),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u28 Z1428 28),(R (R Z5299 u56 56) u120 120),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u107 Z2236 107),(R Z5867 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z190,Z3455,(R Z7295 u16 16),Z190⟩,⟨Z990,(R (R Z4872 u56 56) u120 120),Z990,Z990⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R (R Z5469 u56 56) u86 86) u120 120),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6274 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z348,Z3675,(R Z7402 u30 30),Z348⟩,⟨Z1150,Z4996,Z1150,Z1150⟩,⟨Z1888,(R Z5629 u124 124),Z1888,Z1888⟩,⟨(R u49 Z2576 49),Z6646,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,Z3878,(R Z7608 u95 95),Z500⟩,⟨Z1281,(R Z5151 u78 78),Z1281,Z1281⟩,⟨Z2053,(R (R Z5764 u56 56) u120 120),Z2053,Z2053⟩,⟨Z2831,(R Z6892 u30 30),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3268 64),(R Z7139 u30 30),(R u65 Z63 65)⟩,⟨(R Z829 u78 78),(R (R Z4747 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1490 u30 30),(R (R Z5324 u86 86) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2269 107),Z6002,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3500,(R Z7315 u16 16),(R u65 Z233 65)⟩,⟨(R u28 Z1006 28),(R (R Z4901 u124 124) u126 126),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1756,Z5515,Z1756,Z1756⟩,⟨(R u49 Z2491 49),Z6328,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3719,(R Z7435 u30 30),(R Z375 u16 16)⟩,⟨Z1166,Z5022,Z1166,Z1166⟩,⟨Z1964,Z5653,Z1964,Z1964⟩,⟨(R Z2650 u56 56),(R Z6748 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4180 u78 78) u124 124),(R (R Z7697 u30 30) u95 95),(R u107 Z548 107)⟩,⟨Z1317,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1317,Z1317⟩,⟨Z2086,(R Z5787 u124 124),Z2086,Z2086⟩,⟨Z2942,(R Z6921 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,(R Z7186 u16 16),(R u65 Z115 65)⟩,⟨Z907,Z4792,Z907,Z907⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z5386 u56 56) u120 120),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2312 45),(R Z6066 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z273,Z3551,(R Z7337 u16 16),Z273⟩,⟨Z1038,(R (R Z4933 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u107 Z1819 107),(R Z5556 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),(R Z6414 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z392,Z3793,Z7477,Z392⟩,⟨(R Z1198 u95 95),(R Z5045 u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z1986,(R (R Z5698 u56 56) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2708 113),Z6782,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4454 u56 56) u120 120),(R Z7782 u30 30),(R Z612 u92 92)⟩,⟨(R Z1355 u92 92),Z5235,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,(R (R Z5819 u56 56) u120 120),Z2155,Z2155⟩,⟨(R (R Z2998 u124 124) u126 126),Z6948,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u28 Z3070 28) 64),(R Z7004 u30 30),(R u1 Z18 1)⟩,⟨Z724,(R Z4640 u124 124),Z724,Z724⟩,⟨(R u28 Z1415 28),(R (R Z5273 u56 56) u120 120),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u43 Z2218 43),(R Z5851 u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z172,Z3395,Z7246,Z172⟩,⟨Z969,Z4851,Z969,Z969⟩,⟨Z1589,(R Z5419 u86 86),Z1589,Z1589⟩,⟨(R u45 Z2334 45),Z6222,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z331,Z3635,(R Z7377 u16 16),Z331⟩,⟨Z1098,Z4981,Z1098,Z1098⟩,⟨Z1875,(R Z5596 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2549 113),(R (R Z6570 u30 30) u95 95),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z466,Z3845,Z7576,Z466⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R (R Z5111 u56 56) u78 78) u120 120),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2032,(R Z5740 u124 124),Z2032,Z2032⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z6853 u30 30),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(R Z3183 u30 30),(R (R Z7059 u16 16) u30 30),Z35⟩,⟨Z810,(R (R (R Z4714 u56 56) u120 120) u126 126),Z810,Z810⟩,⟨(R u28 Z1433 28),(R Z5304 u124 124),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u107 Z2241 107),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z194,Z3462,(R Z7300 u16 16),Z194⟩,⟨(R u28 Z994 28),(R (R Z4879 u56 56) u120 120),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z5484 u56 56) u86 86) u120 120),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6286 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z352,Z3683,Z7412,Z352⟩,⟨Z1154,(R Z5000 u126 126),Z1154,Z1154⟩,⟨(R u109 Z1918 109),(R Z5635 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),Z6694,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4034 u56 56) u120 120),Z7641,(R Z507 u78 78)⟩,⟨Z1292,(R (R Z5155 u78 78) u126 126),Z1292,Z1292⟩,⟨Z2060,(R Z5771 u124 124),Z2060,Z2060⟩,⟨(R Z2836 u120 120),Z6904,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3276 64),(R Z7143 u30 30),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4754 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,(R (R Z5348 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u107 Z2275 107),Z6014,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z247,Z3506,(R Z7321 u16 16),Z247⟩,⟨Z1016,(R Z4909 u78 78),Z1016,Z1016⟩,⟨Z1774,Z5522,Z1774,Z1774⟩,⟨(R u49 Z2496 49),Z6338,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z380,Z3733,Z7439,Z380⟩,⟨Z1175,(R Z5026 u124 124),Z1175,Z1175⟩,⟨Z1968,Z5662,Z1968,Z1968⟩,⟨(R Z2654 u56 56),(R Z6765 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4298 u56 56) u120 120),(R Z7708 u95 95),(R u107 Z557 107)⟩,⟨Z1327,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1327,Z1327⟩,⟨(R Z2098 u120 120),(R Z5800 u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2962,(R Z6926 u16 16),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R Z7193 u30 30),(R u65 Z126 65)⟩,⟨Z925,(R Z4799 u86 86),Z925,Z925⟩,⟨Z1573,(R Z5395 u126 126),Z1573,Z1573⟩,⟨(R u109 Z2316 109),Z6102,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3559,(R (R Z7344 u16 16) u30 30),(R Z295 u78 78)⟩,⟨Z1044,Z4939,Z1044,Z1044⟩,⟨Z1837,(R Z5569 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z396,Z3799,(R Z7503 u30 30),Z396⟩,⟨Z1204,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1204,Z1204⟩,⟨Z1990,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1990,Z1990⟩,⟨(R u113 Z2718 113),Z6794,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4503 u124 124),(R Z7789 u30 30),(R Z617 u92 92)⟩,⟨(R Z1359 u92 92),(R Z5244 u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2176,(R Z5829 u124 124),Z2176,Z2176⟩,⟨(R u43 Z3011 43),(R Z6962 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3115 45),(R Z7012 u95 95),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z4660 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u28 Z1419 28),(R (R Z5281 u56 56) u120 120),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2226 107),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z181,Z3417,(R Z7262 u30 30),Z181⟩,⟨Z980,Z4860,Z980,Z980⟩,⟨Z1594,(R Z5431 u86 86),Z1594,Z1594⟩,⟨(R u45 Z2338 45),(R Z6235 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z340,Z3649,(R Z7383 u16 16),Z340⟩,⟨Z1105,Z4985,Z1105,Z1105⟩,⟨Z1880,(R (R Z5613 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2553 113),(R Z6586 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3854,Z7586,Z478⟩,⟨Z1254,(R (R Z5125 u78 78) u126 126),Z1254,Z1254⟩,⟨Z2043,(R (R (R Z5748 u56 56) u120 120) u126 126),Z2043,Z2043⟩,⟨(R Z2809 u56 56),Z6869,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3248,(R Z7073 u30 30),(R u1 Z39 1)⟩,⟨Z820,(R (R Z4724 u124 124) u126 126),Z820,Z820⟩,⟨(R u28 Z1437 28),(R (R Z5310 u124 124) u126 126),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u43 Z2245 43),(R Z5966 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3467,(R Z7304 u16 16),(R u1 Z201 1)⟩,⟨(R u28 Z998 28),(R Z4886 u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5490 u56 56) u86 86) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,Z6304,Z2476,Z2476⟩⟩,⟨⟨Z357,Z3691,Z7421,Z357⟩,⟨Z1158,(R Z5010 u126 126),Z1158,Z1158⟩,⟨Z1939,(R Z5641 u126 126),Z1939,Z1939⟩,⟨(R u113 Z2613 113),(R Z6722 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4052 u78 78),(R Z7655 u30 30),(R Z511 u78 78)⟩,⟨Z1305,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1305,Z1305⟩,⟨(R Z2070 u56 56),(R Z5777 u126 126),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨Z2893,Z6911,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R Z7175 u16 16),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1513 u95 95),(R (R Z5359 u56 56) u120 120),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 Z2300 45),Z6034,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z261,Z3522,(R Z7326 u16 16),Z261⟩,⟨Z1022,(R Z4913 u78 78),Z1022,Z1022⟩,⟨Z1780,(R Z5539 u124 124),Z1780,Z1780⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z384,Z3758,(R (R Z7453 u30 30) u95 95),Z384⟩,⟨Z1181,(R Z5034 u126 126),Z1181,Z1181⟩,⟨Z1975,Z5671,Z1975,Z1975⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6770 u16 16) u30 30),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u28 Z573 28),(R (R (R Z4354 u56 56) u86 86) u120 120),(R (R Z7771 u30 30) u95 95),(R u28 Z573 28)⟩,⟨Z1341,(R (R Z5204 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2102,(R (R Z5807 u56 56) u120 120),Z2102,Z2102⟩,⟨Z2971,(R Z6930 u16 16),Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z139,Z3359,Z7215,Z139⟩,⟨(R Z932 u86 86),(R (R (R Z4809 u56 56) u86 86) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1577,(R (R Z5404 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u109 Z2322 109),(R Z6134 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3582,(R Z7348 u16 16),(R (R Z299 u78 78) u86 86)⟩,⟨Z1064,(R Z4949 u124 124),Z1064,Z1064⟩,⟨Z1850,(R Z5578 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z6442,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z401,Z3813,(R Z7533 u30 30),Z401⟩,⟨Z1215,(R Z5055 u124 124),Z1215,Z1215⟩,⟨Z1994,(R Z5707 u126 126),Z1994,Z1994⟩,⟨(R u113 Z2726 113),(R Z6809 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4540 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1364 28),Z5248,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2197,(R (R Z5834 u56 56) u120 120),Z2197,Z2197⟩,⟨(R u107 Z3042 107),Z6971,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3057 64),(R Z6983 u30 30),(R u1 Z4 1)⟩,⟨(R Z665 u78 78),(R (R Z4574 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5258,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨Z2203,(R Z5840 u124 124),Z2203,Z2203⟩⟩,⟨⟨Z161,Z3382,Z7227,Z161⟩,⟨Z957,(R (R Z4834 u56 56) u120 120),Z957,Z957⟩,⟨Z1582,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z6182,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z320,Z3606,(R (R Z7364 u16 16) u30 30),Z320⟩,⟨Z1083,(R (R Z4963 u86 86) u124 124),Z1083,Z1083⟩,⟨Z1859,(R (R Z5584 u124 124) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R Z6498 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,Z7552,(R u65 Z434 65)⟩,⟨(R Z1226 u56 56),(R Z5075 u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2017,(R Z5722 u124 124),Z2017,Z2017⟩,⟨(R Z2756 u56 56),(R Z6830 u30 30),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 Z3147 109),Z7032,(R u65 Z27 65)⟩,⟨Z772,(R (R Z4694 u56 56) u120 120),Z772,Z772⟩,⟨(R u28 Z1425 28),(R (R Z5294 u56 56) u120 120),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u107 Z2233 107),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z187,Z3451,Z7288,Z187⟩,⟨Z986,Z4867,Z986,Z986⟩,⟨(R u64 Z1634 64),(R (R (R Z5450 u56 56) u86 86) u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z6258 u16 16) u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z345,Z3671,(R Z7395 u16 16),Z345⟩,⟨(R Z1119 u30 30),Z4992,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1885,(R Z5623 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2558 113),Z6634,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z3874,(R Z7601 u30 30),Z489⟩,⟨Z1276,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1276,Z1276⟩,⟨Z2049,(R (R Z5757 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2828,Z6887,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3263 u95 95),Z7122,(R u1 Z44 1)⟩,⟨(R Z825 u78 78),Z4743,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1487 u30 30),(R Z5315 u86 86),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2250 43),(R Z5994 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3495,(R (R Z7311 u16 16) u30 30),(R u65 Z227 65)⟩,⟨(R u28 Z1003 28),(R (R (R Z4898 u56 56) u120 120) u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1752,(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),Z1752,Z1752⟩,⟨(R Z2485 u128 128),(R Z6318 u95 95),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z366,Z3712,Z7429,Z366⟩,⟨Z1163,(R Z5019 u126 126),Z1163,Z1163⟩,⟨Z1956,(R (R Z5649 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2628,Z6741,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z542 107),(R Z4144 u78 78),Z7676,(R u107 Z542 107)⟩,⟨(R u28 Z1311 28),(R (R Z5175 u78 78) u124 124),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2080,(R (R (R Z5784 u56 56) u120 120) u126 126),Z2080,Z2080⟩,⟨(R u113 Z2930 113),(R Z6918 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3322,(R Z7182 u16 16),(R u1 Z91 1)⟩,⟨Z904,(R Z4782 u126 126),Z904,Z904⟩,⟨(R Z1518 u95 95),(R (R Z5378 u56 56) u120 120),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2309 45),Z6050,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z269,Z3546,(R Z7332 u16 16),Z269⟩,⟨Z1034,Z4927,Z1034,Z1034⟩,⟨Z1807,(R Z5549 u126 126),Z1807,Z1807⟩,⟨(R u113 Z2510 113),Z6394,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z389,Z3767,(R Z7458 u30 30),Z389⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨Z1983,(R Z5691 u126 126),Z1983,Z1983⟩,⟨(R u49 Z2682 49),(R Z6777 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z593,Z4430,(R Z7777 u30 30),Z593⟩,⟨Z1352,Z5225,Z1352,Z1352⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5814 u124 124) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6938 u95 95),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u28 Z3065 28) 64),(R (R Z7001 u30 30) u95 95),(R u1 Z9 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4608 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5266 u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u43 Z2212 43),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z165,Z3390,(R Z7239 u30 30),Z165⟩,⟨Z962,(R (R Z4845 u56 56) u120 120),Z962,Z962⟩,⟨Z1586,(R Z5416 u124 124),Z1586,Z1586⟩,⟨(R u45 Z2331 45),Z6206,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z325,Z3620,(R (R Z7368 u16 16) u30 30),Z325⟩,⟨(R Z1093 u86 86),(R Z4976 u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1869,Z5591,Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z455,Z3830,(R Z7569 u30 30),Z455⟩,⟨Z1244,(R (R Z5091 u78 78) u86 86),Z1244,Z1244⟩,⟨Z2025,(R (R Z5734 u56 56) u120 120),Z2025,Z2025⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z6850 u30 30),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3160 64),(R Z7054 u16 16),(R u65 Z31 65)⟩,⟨(R Z776 u95 95),(R Z4704 u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u28 Z1429 28),(R Z5300 u124 124),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u107 Z2238 107),(R Z5868 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z191,Z3456,(R Z7296 u16 16),Z191⟩,⟨(R u28 Z991 28),(R Z4873 u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R Z5472 u86 86),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z349,Z3677,Z7406,Z349⟩,⟨Z1151,Z4997,Z1151,Z1151⟩,⟨Z1889,(R Z5630 u126 126),Z1889,Z1889⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z501,Z3879,Z7628,Z501⟩,⟨Z1283,(R Z5152 u78 78),Z1283,Z1283⟩,⟨Z2054,(R Z5766 u126 126),Z2054,Z2054⟩,⟨Z2833,Z6895,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3270 64),(R Z7140 u30 30),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4748 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1497,Z5333,Z1497,Z1497⟩,⟨(R u107 Z2270 107),Z6006,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3501,(R Z7316 u16 16),(R u65 Z237 65)⟩,⟨(R u28 Z1007 28),(R Z4902 u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1768,(R (R Z5517 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2492 49),Z6330,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3721,(R Z7436 u95 95),(R Z377 u16 16)⟩,⟨Z1167,Z5023,Z1167,Z1167⟩,⟨Z1965,(R (R Z5659 u56 56) u120 120),Z1965,Z1965⟩,⟨(R Z2651 u56 56),(R Z6755 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4238 u56 56) u120 120),(R Z7699 u30 30),(R u107 Z551 107)⟩,⟨(R u28 Z1321 28),(R (R Z5184 u78 78) u124 124),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2088,(R (R Z5792 u56 56) u120 120),Z2088,Z2088⟩,⟨Z2946,(R (R Z6923 u16 16) u30 30),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,Z7189,(R u65 Z116 65)⟩,⟨Z908,Z4793,Z908,Z908⟩,⟨(R (R (R Z1569 u78 78) u86 86) u126 126),(R Z5387 u124 124),(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2313 109),Z6074,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z277,Z3553,(R Z7338 u16 16),Z277⟩,⟨(R Z1039 u92 92),(R Z4934 u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1827 107),(R Z5557 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),(R Z6416 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z393,Z3794,Z7481,Z393⟩,⟨(R Z1199 u95 95),(R (R Z5047 u56 56) u120 120),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z1987,(R Z5699 u124 124),Z1987,Z1987⟩,⟨(R u113 Z2712 113),(R Z6784 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4464 u126 126),(R Z7783 u30 30),(R Z614 u92 92)⟩,⟨(R Z1356 u92 92),Z5239,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2170,(R (R Z5824 u56 56) u120 120),Z2170,Z2170⟩,⟨Z2999,(R Z6950 u30 30),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u28 Z3071 28) 64),(R Z7005 u30 30),(R u65 Z19 65)⟩,⟨Z738,(R Z4644 u126 126),Z738,Z738⟩,⟨(R u28 Z1416 28),(R Z5274 u124 124),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u43 Z2221 43),(R (R Z5853 u56 56) u120 120),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z175,Z3401,(R (R Z7257 u30 30) u95 95),Z175⟩,⟨Z970,(R (R Z4855 u56 56) u120 120),Z970,Z970⟩,⟨Z1590,(R Z5421 u86 86),Z1590,Z1590⟩,⟨(R u45 Z2335 45),Z6226,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z334,Z3637,(R Z7378 u16 16),Z334⟩,⟨Z1099,Z4982,Z1099,Z1099⟩,⟨Z1876,(R (R Z5604 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2550 113),(R Z6574 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,Z3847,(R Z7579 u30 30),Z471⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R Z5112 u78 78) u124 124),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2035,(R (R Z5743 u56 56) u120 120),Z2035,Z2035⟩,⟨Z2787,(R Z6854 u30 30),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,(R Z7061 u16 16),(R u1 Z36 1)⟩,⟨Z811,(R (R (R Z4716 u56 56) u120 120) u126 126),Z811,Z811⟩,⟨(R u28 Z1434 28),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨Z2242,(R (R Z5872 u124 124) u126 126),Z2242,Z2242⟩⟩,⟨⟨(R u1 Z195 1),Z3463,(R Z7301 u16 16),(R u1 Z195 1)⟩,⟨Z995,(R Z4880 u124 124),Z995,Z995⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5485 u86 86) u124 124),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6294,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z353,Z3684,(R Z7414 u30 30),Z353⟩,⟨Z1155,Z5001,Z1155,Z1155⟩,⟨(R u109 Z1924 109),Z5638,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),Z6702,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4035 u56 56) u120 120),(R (R Z7652 u30 30) u95 95),(R Z508 u78 78)⟩,⟨Z1301,(R Z5156 u78 78),Z1301,Z1301⟩,⟨Z2062,(R Z5772 u126 126),Z2062,Z2062⟩,⟨(R Z2837 u120 120),Z6905,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3277 64),(R Z7150 u95 95),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1501,(R Z5350 u126 126),Z1501,Z1501⟩,⟨(R u107 Z2277 107),Z6018,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z255,Z3517,(R (R Z7323 u16 16) u30 30),Z255⟩,⟨Z1018,(R Z4910 u78 78),Z1018,Z1018⟩,⟨Z1775,(R (R Z5528 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u49 Z2497 49),Z6342,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z381,Z3735,Z7440,Z381⟩,⟨Z1177,(R Z5027 u126 126),Z1177,Z1177⟩,⟨Z1969,(R (R Z5668 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2664,(R Z6766 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z558 107),(R Z4302 u124 124),Z7728,(R u107 Z558 107)⟩,⟨Z1338,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1338,Z1338⟩,⟨(R Z2099 u120 120),(R (R Z5803 u56 56) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2965,(R Z6927 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,Z7196,(R u65 Z127 65)⟩,⟨Z929,(R Z4800 u86 86),Z929,Z929⟩,⟨Z1574,(R (R Z5399 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u109 Z2317 109),Z6110,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z296 u86 86),Z3560,(R (R Z7345 u16 16) u95 95),(R Z296 u86 86)⟩,⟨Z1045,Z4943,Z1045,Z1045⟩,⟨Z1840,(R (R Z5573 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z397,Z3800,Z7507,Z397⟩,⟨Z1209,(R (R (R Z5052 u56 56) u120 120) u126 126),Z1209,Z1209⟩,⟨Z1991,(R (R Z5704 u56 56) u120 120),Z1991,Z1991⟩,⟨(R u113 Z2719 113),(R Z6797 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4508 u126 126),(R Z7791 u30 30),(R u45 Z622 45)⟩,⟨Z1360,(R Z5245 u126 126),Z1360,Z1360⟩,⟨Z2177,(R Z5830 u126 126),Z2177,Z2177⟩,⟨(R u43 Z3015 43),(R Z6963 u95 95),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3121 45),Z7018,(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R Z4662 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u28 Z1420 28),(R Z5282 u124 124),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2228 107),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z183,Z3418,(R Z7263 u30 30),Z183⟩,⟨Z982,Z4861,Z982,Z982⟩,⟨Z1597,(R Z5433 u86 86),Z1597,Z1597⟩,⟨(R u45 Z2339 45),(R Z6236 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z341,Z3652,(R Z7386 u16 16),Z341⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨Z1881,(R Z5614 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2554 113),(R Z6588 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z483,Z3861,(R (R Z7597 u30 30) u95 95),Z483⟩,⟨Z1255,(R Z5126 u78 78),Z1255,Z1255⟩,⟨Z2044,(R (R Z5749 u56 56) u120 120),Z2044,Z2044⟩,⟨(R Z2810 u56 56),Z6870,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3258 u128 128),(R Z7086 u30 30),(R u1 Z40 1)⟩,⟨Z821,(R Z4733 u78 78),Z821,Z821⟩,⟨(R u28 Z1438 28),(R Z5311 u124 124),(R u28 Z1438 28),(R u28 Z1438 28)⟩,⟨(R u43 Z2246 43),Z5970,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3488,(R Z7305 u16 16),(R u1 Z206 1)⟩,⟨Z999,(R Z4887 u126 126),Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5495 u56 56) u86 86) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,Z6306,Z2479,Z2479⟩⟩,⟨⟨Z359,Z3694,Z7423,Z359⟩,⟨Z1159,Z5013,Z1159,Z1159⟩,⟨Z1943,(R (R Z5643 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z6725,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z4088,(R Z7656 u30 30),Z512⟩,⟨Z1306,(R (R Z5169 u78 78) u124 124),Z1306,Z1306⟩,⟨(R Z2072 u56 56),(R (R Z5779 u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u49 Z2902 49),Z6912,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z87,Z3318,(R Z7176 u16 16),Z87⟩,⟨Z883,(R (R Z4765 u78 78) u124 124),Z883,Z883⟩,⟨(R Z1514 u95 95),(R Z5360 u124 124),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2301 45),(R Z6038 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z262,Z3524,(R Z7327 u16 16),Z262⟩,⟨Z1025,(R Z4914 u78 78),Z1025,Z1025⟩,⟨Z1781,Z5544,Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R Z6366 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z385,Z3759,(R Z7454 u30 30),Z385⟩,⟨Z1184,Z5035,Z1184,Z1184⟩,⟨Z1976,Z5672,Z1976,Z1976⟩,⟨(R Z2677 u120 120),(R Z6772 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u28 Z579 28),(R (R (R Z4356 u56 56) u86 86) u120 120),(R (R Z7772 u30 30) u95 95),(R u28 Z579 28)⟩,⟨Z1342,(R Z5208 u86 86),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5808 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2982,Z6933,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z141,Z3372,Z7216,Z141⟩,⟨Z933,(R (R Z4810 u86 86) u124 124),Z933,Z933⟩,⟨Z1578,(R Z5405 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z300,Z3585,(R Z7349 u16 16),Z300⟩,⟨Z1065,(R Z4950 u126 126),Z1065,Z1065⟩,⟨Z1852,(R Z5579 u126 126),Z1852,Z1852⟩,⟨Z2522,Z6452,Z2522,Z2522⟩⟩,⟨⟨Z402,Z3814,(R Z7534 u30 30),Z402⟩,⟨Z1218,(R Z5056 u126 126),Z1218,Z1218⟩,⟨Z1995,(R (R Z5713 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2731,Z6812,Z2731,Z2731⟩⟩,⟨⟨(R u109 Z659 109),(R Z4548 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 Z1365 28),Z5250,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2198,(R (R Z5835 u124 124) u126 126),Z2198,Z2198⟩,⟨(R u107 Z3044 107),(R Z6973 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u28 Z3059 28) 64),Z6987,(R u1 Z5 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4576 u56 56) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1408 u92 92) u95 95),Z5262,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2204,(R Z5841 u126 126),Z2204,Z2204⟩⟩,⟨⟨Z162,Z3384,(R Z7229 u30 30),Z162⟩,⟨Z958,(R Z4835 u124 124),Z958,Z958⟩,⟨Z1583,(R (R (R Z5413 u56 56) u120 120) u126 126),Z1583,Z1583⟩,⟨(R u109 Z2328 109),Z6186,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z321,Z3608,(R (R Z7365 u16 16) u30 30),Z321⟩,⟨(R Z1089 u86 86),Z4967,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1862,Z5588,Z1862,Z1862⟩,⟨(R u49 Z2527 49),Z6506,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3821,Z7553,(R u65 Z437 65)⟩,⟨Z1232,(R Z5076 u78 78),Z1232,Z1232⟩,⟨Z2018,(R Z5723 u126 126),Z2018,Z2018⟩,⟨(R Z2757 u56 56),Z6833,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z3150 109),(R Z7037 u16 16),(R u65 Z28 65)⟩,⟨(R Z773 u95 95),(R (R Z4696 u56 56) u120 120),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u28 Z1426 28),(R Z5295 u124 124),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u107 Z2234 107),(R (R Z5865 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z188,Z3452,(R Z7293 u16 16),Z188⟩,⟨Z988,Z4868,Z988,Z988⟩,⟨(R u64 (R u28 Z1643 28) 64),(R Z5456 u86 86),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6266 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z346,Z3672,Z7399,Z346⟩,⟨Z1148,Z4993,Z1148,Z1148⟩,⟨Z1886,Z5624,Z1886,Z1886⟩,⟨Z2574,Z6638,Z2574,Z2574⟩⟩,⟨⟨Z495,Z3875,(R Z7602 u30 30),Z495⟩,⟨Z1278,(R (R Z5145 u78 78) u124 124),Z1278,Z1278⟩,⟨Z2050,(R Z5758 u124 124),Z2050,Z2050⟩,⟨Z2829,Z6888,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3265 64),(R (R Z7137 u30 30) u95 95),(R u1 Z45 1)⟩,⟨(R Z826 u78 78),Z4744,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1488 u30 30),(R Z5317 u86 86),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2251 43),(R Z5995 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3496,(R Z7313 u16 16),(R u65 Z231 65)⟩,⟨(R u28 Z1004 28),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1754,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1754,Z1754⟩,⟨(R Z2486 u128 128),Z6322,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z369,Z3715,Z7430,Z369⟩,⟨Z1164,Z5020,Z1164,Z1164⟩,⟨Z1959,(R (R Z5650 u124 124) u126 126),Z1959,Z1959⟩,⟨Z2648,Z6742,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4174 u56 56) u78 78) u120 120),Z7680,(R u107 Z545 107)⟩,⟨Z1315,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1315,Z1315⟩,⟨Z2082,(R (R Z5785 u56 56) u120 120),Z2082,Z2082⟩,⟨(R u113 Z2934 113),(R Z6919 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3323,(R Z7183 u16 16),(R u1 Z92 1)⟩,⟨Z905,Z4783,Z905,Z905⟩,⟨Z1546,(R Z5379 u124 124),Z1546,Z1546⟩,⟨(R u45 Z2310 45),Z6054,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z270,Z3547,(R (R Z7334 u16 16) u30 30),Z270⟩,⟨(R Z1036 u92 92),Z4929,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1815 107),Z5551,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z390,Z3773,(R Z7459 u30 30),Z390⟩,⟨(R Z1195 u95 95),(R (R Z5043 u56 56) u120 120),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1984,(R (R Z5694 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u49 Z2688 49),Z6779,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z602,Z4436,(R Z7778 u30 30),Z602⟩,⟨Z1353,(R (R Z5231 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5815 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2996 u124 124),Z6942,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u28 Z3067 28),(R Z7002 u30 30),(R u1 Z12 1)⟩,⟨(R Z696 u30 30),(R Z4616 u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1412 u95 95),Z5267,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2214 43),(R (R Z5849 u56 56) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z166,Z3392,Z7242,Z166⟩,⟨Z967,(R Z4846 u124 124),Z967,Z967⟩,⟨Z1587,(R Z5417 u126 126),Z1587,Z1587⟩,⟨(R u45 Z2332 45),Z6214,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z328,Z3632,(R (R Z7370 u16 16) u95 95),Z328⟩,⟨Z1094,(R Z4977 u126 126),Z1094,Z1094⟩,⟨Z1870,(R (R Z5594 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u49 Z2531 49),Z6526,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z459,Z3842,(R Z7570 u95 95),Z459⟩,⟨(R Z1248 u86 86),(R (R Z5096 u78 78) u86 86),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2028,(R Z5736 u126 126),Z2028,Z2028⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z6851 u30 30),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3169 64),(R Z7055 u16 16),(R u65 Z32 65)⟩,⟨Z808,(R (R (R Z4710 u56 56) u120 120) u124 124),Z808,Z808⟩,⟨(R u28 Z1431 28),(R Z5301 u126 126),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u107 Z2239 107),(R (R (R (R Z5869 u56 56) u120 120) u124 124) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z192,Z3458,(R (R Z7298 u16 16) u30 30),Z192⟩,⟨Z992,(R Z4874 u126 126),Z992,Z992⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z5477 u56 56) u86 86) u120 120),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z350,Z3680,Z7407,Z350⟩,⟨Z1152,(R (R Z4998 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1890,Z5631,Z1890,Z1890⟩,⟨(R u49 Z2588 49),Z6682,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z505,Z3881,Z7637,Z505⟩,⟨Z1286,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1286,Z1286⟩,⟨Z2056,Z5767,Z2056,Z2056⟩,⟨(R Z2834 u120 120),(R Z6901 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3271 64),(R Z7141 u30 30),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4749 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1498,(R (R Z5336 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u107 Z2272 107),Z6008,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3503,(R Z7318 u16 16),(R u65 Z239 65)⟩,⟨Z1008,(R Z4903 u126 126),Z1008,Z1008⟩,⟨Z1771,(R Z5518 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2493 49),Z6334,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3722,Z7437,(R Z378 u16 16)⟩,⟨Z1168,Z5024,Z1168,Z1168⟩,⟨Z1966,(R Z5660 u124 124),Z1966,Z1966⟩,⟨Z2652,Z6758,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4240 u56 56) u120 120),(R Z7701 u30 30),(R u107 Z554 107)⟩,⟨(R u28 Z1322 28),(R (R Z5185 u78 78) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2090,(R (R Z5798 u56 56) u120 120),Z2090,Z2090⟩,⟨Z2958,(R (R Z6924 u16 16) u95 95),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,Z7190,(R u65 Z117 65)⟩,⟨Z923,(R (R Z4795 u56 56) u120 120),Z923,Z923⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R Z5393 u56 56) u120 120),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2314 109),Z6082,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z286,Z3555,(R Z7339 u16 16),Z286⟩,⟨(R Z1040 u92 92),(R Z4935 u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1828 107),(R (R Z5562 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),(R Z6418 u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z394,Z3795,Z7484,Z394⟩,⟨(R Z1200 u95 95),(R Z5048 u124 124),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1988,(R Z5700 u126 126),Z1988,Z1988⟩,⟨(R u113 Z2713 113),Z6787,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4498 u56 56) u120 120),(R Z7787 u30 30),(R Z615 u92 92)⟩,⟨(R Z1357 u92 92),Z5241,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2172,(R Z5825 u124 124),Z2172,Z2172⟩,⟨(R u43 Z3005 43),Z6959,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3105,(R Z7006 u30 30),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4648,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1417 28),(R Z5275 u126 126),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u43 Z2223 43),(R Z5854 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z177,Z3412,(R Z7260 u30 30),Z177⟩,⟨Z971,(R Z4856 u124 124),Z971,Z971⟩,⟨Z1591,(R Z5424 u86 86),Z1591,Z1591⟩,⟨(R u45 Z2336 45),(R Z6233 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z335,Z3639,(R Z7379 u16 16),Z335⟩,⟨Z1101,Z4983,Z1101,Z1101⟩,⟨Z1878,(R Z5605 u124 124),Z1878,Z1878⟩,⟨(R u113 Z2551 113),(R Z6582 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z472,Z3848,(R Z7580 u95 95),Z472⟩,⟨(R Z1252 u120 120),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2038,(R Z5745 u126 126),Z2038,Z2038⟩,⟨Z2807,(R Z6857 u95 95),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3213 64),(R Z7066 u16 16),(R u1 Z37 1)⟩,⟨Z812,(R (R Z4720 u56 56) u120 120),Z812,Z812⟩,⟨(R u28 Z1435 28),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u43 Z2243 43),Z5903,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u1 Z199 1),Z3464,(R Z7302 u16 16),(R u1 Z199 1)⟩,⟨Z996,Z4882,Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5486 u86 86) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,Z6298,Z2435,Z2435⟩⟩,⟨⟨Z354,Z3688,(R Z7415 u95 95),Z354⟩,⟨Z1156,(R (R Z5008 u56 56) u120 120),Z1156,Z1156⟩,⟨(R u109 Z1925 109),(R (R Z5639 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),(R Z6715 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z509,(R (R Z4036 u56 56) u120 120),(R Z7653 u30 30),Z509⟩,⟨Z1302,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1302,Z1302⟩,⟨Z2064,(R (R Z5775 u56 56) u120 120),Z2064,Z2064⟩,⟨(R Z2838 u120 120),Z6906,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3280 64),(R Z7173 u16 16),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4758 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1509,Z5355,Z1509,Z1509⟩,⟨(R Z2294 u124 124),Z6022,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z256,Z3519,(R (R Z7324 u16 16) u95 95),Z256⟩,⟨Z1019,(R Z4911 u78 78),Z1019,Z1019⟩,⟨Z1778,(R Z5529 u124 124),Z1778,Z1778⟩,⟨(R u49 Z2499 49),Z6344,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z382,Z3741,Z7441,Z382⟩,⟨Z1178,(R (R Z5032 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1972,(R Z5669 u124 124),Z1972,Z1972⟩,⟨Z2670,(R Z6767 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z565,(R Z4306 u126 126),(R (R Z7769 u30 30) u95 95),Z565⟩,⟨Z1339,(R (R (R Z5190 u78 78) u124 124) u126 126),Z1339,Z1339⟩,⟨(R Z2100 u120 120),(R Z5804 u124 124),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2968,(R Z6928 u16 16),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,Z7198,(R u65 Z128 65)⟩,⟨(R Z930 u86 86),(R Z4802 u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1575,(R Z5401 u126 126),Z1575,Z1575⟩,⟨(R u109 Z2318 109),Z6112,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3561,(R Z7346 u16 16),(R (R Z297 u78 78) u86 86)⟩,⟨Z1050,Z4946,Z1050,Z1050⟩,⟨Z1841,(R Z5574 u124 124),Z1841,Z1841⟩,⟨(R u113 Z2519 113),Z6434,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z398,Z3810,(R (R Z7531 u30 30) u95 95),Z398⟩,⟨Z1212,(R (R Z5053 u56 56) u120 120),Z1212,Z1212⟩,⟨Z1992,(R (R Z5705 u124 124) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2720 113),Z6800,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4516,(R Z7792 u30 30),(R u45 Z628 45)⟩,⟨(R u28 Z1361 28),Z5246,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2178,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2178,Z2178⟩,⟨(R u107 Z3037 107),Z6967,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3124 45),Z7023,(R u65 Z24 65)⟩,⟨Z750,(R (R Z4680 u56 56) u120 120),Z750,Z750⟩,⟨(R u28 Z1422 28),(R Z5283 u126 126),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u107 Z2229 107),(R (R Z5859 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z184,Z3420,(R Z7270 u95 95),Z184⟩,⟨Z983,(R (R Z4864 u56 56) u120 120),Z983,Z983⟩,⟨Z1625,(R Z5435 u86 86),Z1625,Z1625⟩,⟨(R u109 Z2356 109),(R Z6238 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z342,Z3653,(R Z7388 u16 16),Z342⟩,⟨Z1108,(R (R Z4987 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1882,(R Z5615 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2555 113),(R Z6590 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z484,Z3866,(R Z7598 u30 30),Z484⟩,⟨Z1260,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1260,Z1260⟩,⟨Z2046,(R (R Z5750 u124 124) u126 126),Z2046,Z2046⟩,⟨(R Z2811 u56 56),Z6871,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3260 u95 95) u128 128),Z7089,(R u1 Z41 1)⟩,⟨Z822,(R Z4736 u86 86),Z822,Z822⟩,⟨(R u28 Z1439 28),(R Z5312 u126 126),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨(R u43 Z2247 43),Z5978,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3489,(R Z7307 u16 16),(R u65 Z221 65)⟩,⟨(R u28 Z1000 28),(R (R Z4890 u56 56) u120 120),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5496 u86 86) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),Z6308,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z360,Z3707,(R Z7425 u30 30),Z360⟩,⟨Z1160,Z5015,Z1160,Z1160⟩,⟨Z1949,(R Z5644 u124 124),Z1949,Z1949⟩,⟨(R u113 Z2616 113),Z6731,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4106 u56 56) u120 120),(R Z7657 u30 30),(R u43 Z519 43)⟩,⟨Z1307,(R (R Z5170 u78 78) u126 126),Z1307,Z1307⟩,⟨Z2076,(R Z5780 u124 124),Z2076,Z2076⟩,⟨(R u113 Z2921 113),Z6913,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z88,Z3319,(R Z7177 u16 16),Z88⟩,⟨Z894,Z4774,Z894,Z894⟩,⟨(R Z1515 u95 95),(R (R Z5369 u56 56) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2305 45),Z6042,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z263,Z3531,(R Z7328 u16 16),Z263⟩,⟨Z1027,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1027,Z1027⟩,⟨Z1782,Z5546,Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z6370 u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z386,Z3761,(R Z7455 u30 30),Z386⟩,⟨Z1186,(R (R Z5038 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1979,(R (R Z5676 u56 56) u120 120),Z1979,Z1979⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6773 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u28 Z581 28),(R (R Z4359 u86 86) u124 124),(R (R Z7773 u30 30) u95 95),(R u28 Z581 28)⟩,⟨Z1343,(R Z5214 u86 86),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2992,Z6934,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z158,Z3373,(R Z7218 u30 30),Z158⟩,⟨(R Z934 u86 86),Z4816,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1579,Z5407,Z1579,Z1579⟩,⟨(R u109 Z2324 109),(R Z6170 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z308,Z3589,(R Z7351 u16 16),Z308⟩,⟨Z1067,(R Z4954 u86 86),Z1067,Z1067⟩,⟨Z1853,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R Z6458 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z406,Z3816,(R Z7535 u30 30),Z406⟩,⟨Z1222,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1222,Z1222⟩,⟨Z1996,(R Z5715 u126 126),Z1996,Z1996⟩,⟨Z2734,(R Z6820 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z660 109),Z4552,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1371,(R (R Z5254 u56 56) u120 120),Z1371,Z1371⟩,⟨Z2200,(R Z5836 u124 124),Z2200,Z2200⟩,⟨(R u107 Z3045 107),(R Z6974 u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u28 Z3061 28),Z6988,(R u1 Z6 1)⟩,⟨(R Z693 u16 16),(R Z4584 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z5264 u56 56) u120 120),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2205,(R (R Z5843 u56 56) u120 120),Z2205,Z2205⟩⟩,⟨⟨Z163,Z3385,Z7234,Z163⟩,⟨Z959,(R Z4836 u126 126),Z959,Z959⟩,⟨Z1584,(R (R Z5414 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2329,(R Z6198 u30 30),Z2329,Z2329⟩⟩,⟨⟨Z323,Z3610,(R (R Z7366 u16 16) u30 30),Z323⟩,⟨(R Z1090 u86 86),Z4974,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1863,Z5589,Z1863,Z1863⟩,⟨(R u49 Z2528 49),Z6514,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7555,(R u65 Z440 65)⟩,⟨Z1233,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1233,Z1233⟩,⟨Z2020,(R (R Z5728 u56 56) u120 120),Z2020,Z2020⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6848 u30 30) u95 95),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z3151 109),Z7051,(R u65 Z29 65)⟩,⟨(R Z774 u95 95),(R Z4698 u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u28 Z1427 28),Z5298,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u107 Z2235 107),(R (R Z5866 u124 124) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z189,Z3454,(R Z7294 u16 16),Z189⟩,⟨Z989,Z4870,Z989,Z989⟩,⟨Z1665,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1665,Z1665⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6270 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z347,Z3674,Z7400,Z347⟩,⟨Z1149,Z4994,Z1149,Z1149⟩,⟨Z1887,(R (R Z5628 u56 56) u120 120),Z1887,Z1887⟩,⟨Z2575,Z6642,Z2575,Z2575⟩⟩,⟨⟨Z499,Z3876,(R Z7603 u30 30),Z499⟩,⟨Z1279,(R Z5149 u78 78),Z1279,Z1279⟩,⟨Z2051,(R Z5759 u126 126),Z2051,Z2051⟩,⟨Z2830,Z6890,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3267 64),(R Z7138 u30 30),(R u65 Z62 65)⟩,⟨(R Z827 u78 78),Z4745,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1489 u30 30),(R (R (R Z5323 u56 56) u86 86) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2252 43),(R Z5996 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,(R Z7314 u16 16),(R u65 Z232 65)⟩,⟨Z1005,(R (R Z4900 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1755,Z5509,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6326,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z372,Z3716,Z7432,Z372⟩,⟨Z1165,Z5021,Z1165,Z1165⟩,⟨Z1962,(R Z5652 u126 126),Z1962,Z1962⟩,⟨(R Z2649 u56 56),Z6746,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4176 u56 56) u78 78) u120 120),Z7683,(R u107 Z547 107)⟩,⟨Z1316,(R (R Z5180 u78 78) u124 124),Z1316,Z1316⟩,⟨Z2084,(R (R Z5786 u124 124) u126 126),Z2084,Z2084⟩,⟨(R u113 Z2937 113),(R Z6920 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3324,(R Z7184 u16 16),(R u1 Z100 1)⟩,⟨Z906,Z4786,Z906,Z906⟩,⟨(R (R Z1566 u78 78) u86 86),Z5384,(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u45 Z2311 45),Z6058,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z272,Z3550,(R Z7336 u16 16),Z272⟩,⟨(R Z1037 u92 92),Z4932,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1818 107),(R (R Z5555 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),Z6406,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z391,Z3774,(R Z7464 u95 95),Z391⟩,⟨(R Z1196 u95 95),(R Z5044 u124 124),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1985,(R Z5695 u124 124),Z1985,Z1985⟩,⟨(R u49 Z2694 49),Z6781,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z606,Z4440,(R Z7779 u30 30),Z606⟩,⟨(R Z1354 u92 92),(R Z5232 u124 124),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5816 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2997 u126 126),Z6944,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u28 Z3068 28),(R Z7003 u30 30),(R u1 Z14 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4636 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u28 Z1414 28),Z5270,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u43 Z2216 43),(R (R Z5850 u124 124) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z167,Z3393,Z7244,Z167⟩,⟨Z968,(R Z4847 u126 126),Z968,Z968⟩,⟨Z1588,(R Z5418 u86 86),Z1588,Z1588⟩,⟨(R u45 Z2333 45),Z6218,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z330,Z3633,(R (R Z7373 u16 16) u95 95),Z330⟩,⟨Z1096,Z4979,Z1096,Z1096⟩,⟨Z1873,(R Z5595 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z463,Z3843,Z7574,Z463⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2029,(R (R Z5739 u56 56) u120 120),Z2029,Z2029⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z6852 u30 30),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3172 64),(R Z7056 u16 16),(R u65 Z34 65)⟩,⟨Z809,(R (R (R Z4712 u56 56) u120 120) u124 124),Z809,Z809⟩,⟨(R u28 Z1432 28),(R (R Z5303 u56 56) u120 120),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2240 107),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z193,Z3460,(R (R Z7299 u16 16) u95 95),Z193⟩,⟨Z993,Z4876,Z993,Z993⟩,⟨(R (R Z1675 u95 95) u128 128),(R Z5482 u86 86),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6282 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z351,Z3682,Z7411,Z351⟩,⟨Z1153,(R Z4999 u124 124),Z1153,Z1153⟩,⟨(R u45 Z1892 45),(R (R Z5634 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2591 49),Z6690,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4016,Z7639,(R Z506 u78 78)⟩,⟨Z1287,(R (R Z5154 u78 78) u124 124),Z1287,Z1287⟩,⟨Z2058,(R (R Z5770 u56 56) u120 120),Z2058,Z2058⟩,⟨(R Z2835 u120 120),Z6902,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3274 64),(R Z7142 u30 30),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4751 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1499,Z5346,Z1499,Z1499⟩,⟨(R u107 Z2273 107),Z6010,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z244,Z3505,(R Z7320 u16 16),Z244⟩,⟨(R u28 Z1009 28),(R Z4904 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1772,Z5521,Z1772,Z1772⟩,⟨(R u49 Z2495 49),Z6336,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3724,Z7438,(R Z379 u16 16)⟩,⟨Z1169,(R (R Z5025 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1967,(R Z5661 u126 126),Z1967,Z1967⟩,⟨(R Z2653 u56 56),(R Z6764 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4294,(R Z7703 u30 30),(R u107 Z556 107)⟩,⟨(R u28 Z1323 28),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2093,(R Z5799 u124 124),Z2093,Z2093⟩,⟨Z2959,(R Z6925 u16 16),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z7191,(R u65 Z118 65)⟩,⟨Z924,(R Z4796 u124 124),Z924,Z924⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z5394 u124 124),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2315 109),Z6094,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3557,(R Z7341 u16 16),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1041 u92 92),Z4936,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1833,(R (R Z5568 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z6422,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z395,Z3797,(R Z7492 u30 30),Z395⟩,⟨Z1201,(R Z5049 u126 126),Z1201,Z1201⟩,⟨Z1989,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z6788,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4500 u56 56) u120 120),(R Z7788 u30 30),(R Z616 u92 92)⟩,⟨Z1358,(R (R Z5243 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2175,(R (R Z5828 u56 56) u120 120),Z2175,Z2175⟩,⟨(R u43 Z3009 43),Z6960,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3108 45),(R Z7007 u30 30),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R Z4658 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u28 Z1418 28),Z5276,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2225 43),(R Z5855 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z178,Z3413,(R Z7261 u30 30),Z178⟩,⟨Z979,(R Z4857 u126 126),Z979,Z979⟩,⟨Z1592,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1592,Z1592⟩,⟨(R u45 Z2337 45),(R Z6234 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z336,Z3641,(R Z7381 u16 16),Z336⟩,⟨Z1102,Z4984,Z1102,Z1102⟩,⟨Z1879,Z5611,Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R Z6585 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z475,Z3849,Z7584,Z475⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z5124 u78 78) u124 124),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2041,(R (R (R Z5747 u56 56) u120 120) u124 124),Z2041,Z2041⟩,⟨(R Z2808 u56 56),Z6863,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3220 64),Z7071,(R u1 Z38 1)⟩,⟨Z813,(R (R Z4722 u124 124) u126 126),Z813,Z813⟩,⟨(R u28 Z1436 28),(R (R Z5309 u56 56) u120 120),(R u28 Z1436 28),(R u28 Z1436 28)⟩,⟨(R u43 Z2244 43),Z5962,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3465,(R Z7303 u16 16),(R u1 Z200 1)⟩,⟨(R u28 Z997 28),(R (R Z4885 u56 56) u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5487 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),Z6302,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z356,Z3690,Z7419,Z356⟩,⟨Z1157,(R Z5009 u124 124),Z1157,Z1157⟩,⟨(R u109 Z1931 109),(R Z5640 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),Z6719,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4044 u126 126),(R Z7654 u30 30),(R Z510 u78 78)⟩,⟨Z1304,(R (R Z5162 u78 78) u124 124),Z1304,Z1304⟩,⟨Z2067,(R Z5776 u124 124),Z2067,Z2067⟩,⟨Z2839,(R Z6908 u30 30),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3283 64),(R Z7174 u16 16),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1510,Z5356,Z1510,Z1510⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z257,Z3521,(R Z7325 u16 16),Z257⟩,⟨Z1021,(R Z4912 u78 78),Z1021,Z1021⟩,⟨Z1779,(R (R Z5538 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2502 49),Z6350,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z383,Z3756,Z7442,Z383⟩,⟨Z1180,(R Z5033 u124 124),Z1180,Z1180⟩,⟨Z1973,(R Z5670 u126 126),Z1973,Z1973⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6768 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4319 u86 86),(R (R Z7770 u30 30) u95 95),(R u28 Z568 28)⟩,⟨Z1340,Z5201,Z1340,Z1340⟩,⟨(R Z2101 u120 120),(R Z5805 u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2970,(R Z6929 u16 16),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,Z7200,(R u65 Z130 65)⟩,⟨(R Z931 u86 86),(R Z4806 u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1576,Z5402,Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3581,(R Z7347 u16 16),(R (R Z298 u78 78) u86 86)⟩,⟨Z1063,(R (R Z4948 u56 56) u120 120),Z1063,Z1063⟩,⟨Z1849,(R (R Z5577 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2520 113),Z6438,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z399,Z3811,(R Z7532 u30 30),Z399⟩,⟨Z1213,(R (R Z5054 u124 124) u126 126),Z1213,Z1213⟩,⟨Z1993,(R Z5706 u124 124),Z1993,Z1993⟩,⟨(R u113 Z2725 113),Z6801,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4536,(R Z7813 u95 95),(R u45 Z634 45)⟩,⟨(R u28 Z1362 28),Z5247,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2195,(R (R (R Z5833 u56 56) u120 120) u126 126),Z2195,Z2195⟩,⟨(R u107 Z3041 107),Z6969,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3143 109),Z7027,(R u65 Z25 65)⟩,⟨Z752,(R Z4688 u126 126),Z752,Z752⟩,⟨(R u28 Z1423 28),(R (R Z5288 u56 56) u120 120),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2230 107),(R (R Z5860 u124 124) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z185,Z3433,Z7276,Z185⟩,⟨Z984,(R Z4865 u124 124),Z984,Z984⟩,⟨(R u28 Z1630 28),(R (R (R Z5439 u56 56) u86 86) u120 120),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 Z2357 109),(R Z6242 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z343,Z3654,(R Z7390 u16 16),Z343⟩,⟨Z1111,(R Z4988 u124 124),Z1111,Z1111⟩,⟨Z1883,(R (R Z5621 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u113 Z2556 113),(R Z6594 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z485,Z3868,(R Z7599 u30 30),Z485⟩,⟨Z1270,(R (R Z5135 u78 78) u124 124),Z1270,Z1270⟩,⟨Z2047,(R Z5751 u124 124),Z2047,Z2047⟩,⟨(R Z2812 u56 56),Z6872,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3261 u95 95) u128 128),(R Z7098 u30 30),(R u1 Z42 1)⟩,⟨Z823,Z4738,Z823,Z823⟩,⟨Z1466,(R Z5313 u86 86),Z1466,Z1466⟩,⟨(R u43 Z2248 43),Z5986,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3491,(R Z7308 u16 16),(R u65 Z225 65)⟩,⟨Z1001,(R Z4891 u124 124),Z1001,Z1001⟩,⟨Z1731,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1731,Z1731⟩,⟨Z2483,(R Z6314 u30 30),Z2483,Z2483⟩⟩,⟨⟨Z363,Z3708,(R Z7426 u95 95),Z363⟩,⟨Z1161,(R (R Z5017 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1950,(R (R (R Z5647 u56 56) u120 120) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2617 113),(R Z6732 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4108 u56 56) u120 120),(R Z7658 u30 30),(R u43 Z522 43)⟩,⟨(R u28 Z1309 28),(R Z5171 u78 78),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2077,(R Z5781 u126 126),Z2077,Z2077⟩,⟨(R u113 Z2924 113),Z6915,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R (R Z7179 u16 16) u30 30),(R u1 Z89 1)⟩,⟨Z895,(R (R Z4780 u56 56) u120 120),Z895,Z895⟩,⟨(R Z1516 u95 95),(R Z5370 u124 124),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2306 45),Z6044,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z267,Z3540,(R Z7329 u16 16),Z267⟩,⟨Z1028,(R (R Z4918 u78 78) u124 124),Z1028,Z1028⟩,⟨Z1784,(R (R Z5547 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2508 113),Z6374,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z387,Z3763,(R Z7456 u30 30),Z387⟩,⟨Z1187,(R Z5039 u124 124),Z1187,Z1187⟩,⟨Z1981,(R (R Z5683 u56 56) u120 120),Z1981,Z1981⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6774 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4407 u56 56) u120 120),(R (R Z7774 u30 30) u95 95),(R Z587 u16 16)⟩,⟨Z1350,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6935,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z3375,Z7223,Z159⟩,⟨Z936,(R (R Z4822 u56 56) u120 120),Z936,Z936⟩,⟨Z1580,(R (R Z5408 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u109 Z2325 109),Z6174,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z309,Z3591,(R (R (R Z7362 u16 16) u30 30) u95 95),Z309⟩,⟨Z1068,(R Z4958 u86 86),Z1068,Z1068⟩,⟨Z1856,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2524 49),Z6466,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,(R Z7536 u30 30),(R u1 Z414 1)⟩,⟨(R Z1223 u56 56),(R (R Z5070 u78 78) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2000,Z5716,Z2000,Z2000⟩,⟨Z2754,Z6823,Z2754,Z2754⟩⟩,⟨⟨(R u109 Z663 109),Z4570,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1400,(R Z5255 u124 124),Z1400,Z1400⟩,⟨Z2201,(R Z5837 u126 126),Z2201,Z2201⟩,⟨(R Z3047 u124 124),Z6978,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38791 ok38791)
