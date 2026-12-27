import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s40692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 855774096402137124) (lf 57349)) (node (lf 123705863954577) (lf 684626310076760080) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356244535) (lf 9150422822457658785832) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826975) (lf 855758700152291336) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869319544422404) (lf 3260781) (lf 103361341259824) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 9150512881256066826256) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377215173) (lf 9150512902146787754038) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016101) (lf 76973062160396) (lf 16712016101) (lf 16712016101))) (node (node (lf 13892837519) (lf 1144021517937393688) (lf 13892837519) (lf 13892837519)) (node (lf 130854635782286) (lf 9150485864056349065240) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644900102929465358) (lf 74773166489608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641205973) (lf 7010528441314304147476) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268893319) (lf 1116987276527599660) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161174) (lf 1144050653250650140) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827033) (lf 122608163455024) (lf 1827033) (lf 1827033)) (node (lf 3187075) (lf 134151156957232) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1098969576328593446) (lf 1335443)) (node (lf 1351843) (lf 900799095143366672) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 7379517379178834346028) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876163) (lf 6051198665889813790732) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 9002866889763781591090) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 1116976278524887064) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 9371846811632964010042) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 738668407435853838) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750792) (lf 123156241842204) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 1144001175226662940) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 122606285078542) (lf 14027448521) (lf 14027448521)) (node (lf 9372063017957968363702) (lf 8781451901190661357588) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028832560971784) (lf 1116999922186387510) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8120705081) (lf 9371720695450234617886) (lf 8120705081) (lf 8120705081)) (node (lf 5973385289) (lf 122608298065982) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 1098992669026058320) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 8560090984400371990570) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 7084306408210998558736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114325151) (lf 9150449846254446313516) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 878296495001272336) (lf 134148204101688) (lf 11476885643)) (node (lf 33538393350181) (lf 9150341748868272947224) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668971721) (lf 7822347334334842257472) (lf 128107668971721) (lf 128107668971721)) (node (lf 17114718443) (lf 738678309751390228) (lf 17114718443) (lf 17114718443))) (node (node (lf 936836693155233928) (lf 954870333990141982) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852154901) (lf 1116987273641295900) (lf 7852154901) (lf 7852154901)) (node (lf 123709085524113) (lf 122608298491966) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523833403) (lf 1098959680724369428) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378259) (lf 1144021520219095098) (lf 1946378259) (lf 1946378259)) (node (lf 94905178115550791936065562) (lf 9150449838557864919070) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885001) (lf 738678308946083848) (lf 16711885001) (lf 16711885001)) (node (lf 3490077) (lf 801730896981262372) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 855781789896425520) (lf 13355786375)) (node (lf 26940786663433) (lf 8264961079325340647440) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624304800) (lf 9372062976718496792620) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257831) (lf 765688909715030028) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 774708756306296856) (lf 1171471) (lf 1171471)) (node (lf 95119165653132) (lf 8264961083723387158552) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027415749) (lf 9371954905720602493000) (lf 14027415749) (lf 14027415749)) (node (lf 1949904) (lf 6567779561946705330196) (lf 1949904) (lf 1949904))) (node (node (lf 117108257235077) (lf 819749701120606252) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930803) (lf 927847081589604380) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 1071979317867429924) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 846768000148668454) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 954876383787122766) (lf 1302559) (lf 1302559)) (node (lf 4362575931) (lf 7379472340983537303592) (lf 4362575931) (lf 4362575931)) (node (lf 1728715) (lf 747672308692598792) (lf 1728715) (lf 1728715)) (node (lf 3260711) (lf 801730900873592868) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1098968476817391652) (lf 1106053)) (node (lf 123708011454609) (lf 6715299469142098378768) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956087) (lf 8265006128515753967656) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 7010609499510527197192) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 92918464454791) (lf 3285391) (lf 1099005860212703280) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 9150593946049359642640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670170696942895236) (lf 9150593966940080570422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016073) (lf 846753703007846412) (lf 16712016073) (lf 16712016073))) (node (node (lf 26939175854093) (lf 94568939094044) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 9371900836136794882072) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405666967695) (lf 1004417075240370184) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523817079) (lf 81367618945044) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546503) (lf 1144021519279570988) (lf 10671546503) (lf 10671546503)) (node (lf 4362543159) (lf 7084306415907579953182) (lf 4362543159) (lf 4362543159)) (node (lf 1728711) (lf 950363986925699122) (lf 1728711) (lf 1728711)) (node (lf 3318163) (lf 936846589766008882) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8560136018197622521894) (lf 872488965)) (node (lf 1351717) (lf 1143993478645252112) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9371765739143089799212) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 666609714423037964) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3441023) (lf 1098976173398786098) (lf 1138699)) (node (lf 8633913990596238000266) (lf 6715326495137909162008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933166948361) (lf 9371873833230728282170) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126030764498567338) (lf 6936723447322287325198) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 114908697059469) (lf 139648916504604) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 864783491727163420) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573321) (lf 1004392886789505044) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306077753) (lf 936830091722686484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954912905) (lf 878307492936286266) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953443865) (lf 7822239229252087496734) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967257) (lf 6936606350433440595976) (lf 8120967257) (lf 8120967257)) (node (lf 3522833) (lf 6936723459416915230756) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 1044928579018096682) (lf 11074183301)) (node (lf 100616656707719) (lf 9371702673355143708688) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356260913) (lf 8265042159511796252716) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 6936714439023520940044) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 864780748316999696) (lf 882808888305942588) (lf 24740957888523)) (node (lf 59927477755949) (lf 7084324427007554584600) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911055) (lf 801728704534691860) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 1116999920575774750) (lf 10403094675) (lf 10403094675)) (node (lf 3825508373) (lf 954863182198259740) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 116009482977316) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 801730904363253796) (lf 2056379) (lf 2056379))) (node (node (lf 10671579283) (lf 954868685058244672) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559963) (lf 9150485867354883948574) (lf 105016045559963) (lf 105016045559963)) (node (lf 761931) (lf 936836692550746120) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 882795691481890852) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1098976173398310960) (lf 1122313)) (node (lf 57727112241161) (lf 7822257235954015617040) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 7822257256844736544822) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 846753699786522636) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 878304192119652376) (lf 9731956875) (lf 9731956875)) (node (lf 11476983951) (lf 7600896311467144855576) (lf 11476983951) (lf 11476983951)) (node (lf 13960298692) (lf 9371900865823608832078) (lf 13960298692) (lf 13960298692)) (node (lf 16443662515) (lf 7674584206371291693076) (lf 16443662515) (lf 16443662515))) (node (node (lf 954846693886673028) (lf 864785697394393132) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65425170161703) (lf 1144019866924613660) (lf 65425170161703) (lf 65425170161703)) (node (lf 9002984002601856041108) (lf 116009885696042) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443678942) (lf 882798996190953514) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960982613777367054) (lf 1008922875703066708) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094124061) (lf 9150359772062875484200) (lf 4094124061) (lf 4094124061)) (node (lf 2056347) (lf 6567806576947399835656) (lf 2056347) (lf 2056347)) (node (lf 3195179) (lf 855774093315080228) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 846767993437683750) (lf 1597573)) (node (lf 1008911880453079184) (lf 8264825971336519286800) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 69823216705567) (lf 9371846801737359360040) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976446263456) (lf 8781496930589865377800) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 92918464454789) (lf 3375481) (lf 936846584397103154) (lf 92918464454789)) (node (lf 10994520700901422022666) (lf 756688302966538264) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15503794375) (lf 7600923351756606799930) (lf 15503794375) (lf 15503794375)) (node (lf 9150634525732254580904) (lf 1098955282677858316) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44533509398543) (lf 102265520603164) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369129474381414440) (lf 756691601501437980) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8781650092566125297806) (lf 1004392886252634124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114800375) (lf 81371108605972) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253401) (lf 878307492667850806) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 9371702681051725103134) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 1098994319501459506) (lf 2023647) (lf 2023647)) (node (lf 3293449) (lf 104464342564920) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 93462246850602) (lf 2483134469)) (node (lf 774711505958748292) (lf 6862900443329807499280) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015911309471) (lf 7822257251347178405932) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 8781316788803793485836) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033517067) (lf 3277185) (lf 1098981670956531768) (lf 5033517067)) (node (lf 26941055131661) (lf 8264852997332330070040) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135164195684672269221896) (lf 9150593969139103825978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 200118431989804) (lf 801718802756026382) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 88520417976457) (lf 819744752982736926) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825623077) (lf 1144006672784883740) (lf 3825623077) (lf 3825623077)) (node (lf 14027448465) (lf 116009483894820) (lf 14027448465) (lf 14027448465)) (node (lf 136905641238745) (lf 7231970434992514236436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 720660063086346376) (lf 954870335869190202) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 7084387480700872769566) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 6936615357632695353352) (lf 8120901657) (lf 8120901657)) (node (lf 3424537) (lf 765702099828031524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3359063) (lf 8560136020396645777450) (lf 1105927)) (node (lf 127005875298439) (lf 7379472327789397770256) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592305) (lf 8265069181109560524844) (lf 4362592305) (lf 4362592305)) (node (lf 1099005867796758692) (lf 8781388846397831544844) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9887652997285959254020) (lf 954870333050617872) (lf 9003056047545201262654) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9371954901322555981888) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 936836693356052500) (lf 1958095) (lf 1958095))) (node (node (lf 7748434236364146507923) (lf 878296496611885096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236837) (lf 864793387331960860) (lf 7852236837) (lf 7852236837)) (node (lf 1744981) (lf 116009483042852) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 936838893184614436) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 1116998271643877440) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 9150539910550412492830) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007699) (lf 6567779555349635563528) (lf 1007699) (lf 1007699)) (node (lf 3178789) (lf 1071946878650023972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271621) (lf 3178857) (lf 127550328602672) (lf 13745036271621)) (node (lf 31338833158153) (lf 7379562399781945344016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 1098955282677366796) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671497359) (lf 927848735823216664) (lf 10671497359) (lf 10671497359)) (node (lf 16040419471) (lf 9371783742546483036184) (lf 16040419471) (lf 16040419471)) (node (lf 13960249484) (lf 9150593983432754987092) (lf 13960249484) (lf 13960249484)) (node (lf 9224480056519836713138) (lf 747678905225494548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910035) (lf 900827139401121836) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 1008919572671741980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 116009886122026) (lf 974937) (lf 974937)) (node (lf 9408965512754617893054) (lf 97867272699952) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843104918) (lf 1144030864524427348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 7822239234749645635624) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241820701) (lf 846751500763267080) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 90167201693732) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3326271) (lf 846767993437749286) (lf 1597575)) (node (lf 303139) (lf 774698303697944592) (lf 303139) (lf 303139)) (node (lf 11732696719620923899934) (lf 9371954888128416448552) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 106994141370981130044981282) (lf 936823496532164616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3506553) (lf 1098976173398360114) (lf 110512261177481)) (node (lf 12550774955) (lf 864774695634042904) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 9371810782835944980538) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 87970460073998) (lf 7449960523) (lf 7449960523))) (node (node (lf 44533509398537) (lf 109964249595932) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132547092496) (lf 864777994168942620) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 122604942196748) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880247) (lf 6936777493816350752788) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 954870335600754742) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279136297) (lf 7379472335485979164702) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 14966161464) (lf 2023575) (lf 2023575)) (node (lf 3244301) (lf 134151156957240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 1098971775351783466) (lf 4630814725)) (node (lf 1026915284114751620) (lf 9150296708473952649232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551866527) (lf 7379562415175108132908) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258149) (lf 87970325856268) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 89619861569552) (lf 1098982770468175928) (lf 13624254603)) (node (lf 59926403964965) (lf 6715371531134182948888) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 7822320312737077985344) (lf 114912455614601) (lf 114912455614601)) (node (lf 1648386740300103782) (lf 7231970431693979353102) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 720655664502898824) (lf 864780749256523806) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094058517) (lf 900814488306286620) (lf 4094058517) (lf 4094058517)) (node (lf 1843409) (lf 122607493185586) (lf 1843409) (lf 1843409)) (node (lf 1121531563521933528) (lf 855765300309114900) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711134344) (lf 1116999922454822970) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 94902964506261946789871642) (lf 9371783745845017919518) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368537) (lf 6272559592575707807752) (lf 14564368537) (lf 14564368537)) (node (lf 3375389) (lf 7010528450110397169700) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 9003056036550084984874) (lf 4764852231)) (node (lf 31338833174565) (lf 9371720687753653223440) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362543153) (lf 9150539918246993887276) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 6567806579146423091212) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940485) (lf 1144003925214478352) (lf 9731940485) (lf 9731940485)) (node (lf 95119232770189) (lf 7084369463003828371480) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 8265096218100487585864) (lf 1925323) (lf 1925323)) (node (lf 16040927441) (lf 1098966279941685268) (lf 16040927441) (lf 16040927441))) (node (node (lf 5704458261) (lf 900827139132686376) (lf 5704458261) (lf 5704458261)) (node (lf 11363716799950966112276) (lf 1008908577555300380) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 102762974726248130400632852) (lf 1004410480049553444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16779215036) (lf 765703206855852070) (lf 16779215036) (lf 16779215036))) (node (node (lf 10478164998020038606868) (lf 954873085252239432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 138001260109995) (lf 9372062969021915398174) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 7674584199774221926408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326245) (lf 7010564478907416199204) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926016521) (lf 3342697) (lf 855787287454646320) (lf 40134926016521)) (node (lf 57728186064937) (lf 9150449830861283524624) (lf 57728186064937) (lf 57728186064937)) (node (lf 11953940565910645915652) (lf 8265042165009354391606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016103) (lf 801717706734059532) (lf 16712016103) (lf 16712016103))) (node (node (lf 113810124955787) (lf 1008913529116033048) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040583311) (lf 9150449835259330035736) (lf 16040583311) (lf 16040583311)) (node (lf 61028197556295) (lf 1004392885984198664) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114419) (lf 747678909252026388) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080563207) (lf 954870334929666092) (lf 2080563207) (lf 2080563207)) (node (lf 105015642742935) (lf 1117009263874179100) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 122607492284464) (lf 581655) (lf 581655)) (node (lf 8120967233) (lf 107762877497392) (lf 8120967233) (lf 8120967233))) (node (node (lf 88521357598865) (lf 1144037461594194016) (lf 88521357598865) (lf 88521357598865)) (node (lf 12685107373) (lf 7084387486198430908456) (lf 12685107373) (lf 12685107373)) (node (lf 778271) (lf 7010564463514253410312) (lf 778271) (lf 778271)) (node (lf 3326257) (lf 7231970443788607258660) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 9002866882067200196644) (lf 90117)) (node (lf 123708011454623) (lf 5829855753602429288464) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244511) (lf 9371783751342576058408) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 936823494652919816) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209030) (lf 3309933) (lf 1071960072789655600) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 8265096187314162008080) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 8265096208204882935862) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241481) (lf 1098955282677432332) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600770206283894702214) (lf 89620801110044) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130854635749518) (lf 9371846792941266337816) (lf 130854635749518) (lf 130854635749518)) (node (lf 100949364644900102929432590) (lf 122604673761288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443547861) (lf 765693307761541140) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282175639) (lf 1116987273641484332) (lf 12282175639) (lf 12282175639)) (node (lf 1107986125593821334) (lf 6346436652957855711262) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 116011227922480) (lf 1777863) (lf 1777863)) (node (lf 3219847) (lf 97867272749106) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3506497) (lf 7010609516003201613862) (lf 1597587)) (node (lf 1368227) (lf 954842291477118992) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 7822239236948668891180) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 6272559594774731063308) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 1044932977333436466) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 1143997876691763224) (lf 12550758539) (lf 12550758539)) (node (lf 57729259986953) (lf 7822347331036307374138) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 6567779558648170446862) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605734408) (lf 123158389325852) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133602945163411) (lf 774711497837576220) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101206735) (lf 87970863013908) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 1144014371850010678) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825541145) (lf 6863008537417445982238) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 6051162634893771505672) (lf 8120901717) (lf 8120901717)) (node (lf 3408145) (lf 747687701318516772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 801734199408476202) (lf 10000375941)) (node (lf 12282306727) (lf 7822176171160722800656) (lf 12282306727) (lf 12282306727)) (node (lf 9371810785588751548574) (lf 9371810775139363586092) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6778560549) (lf 738667307924226060) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 878301992559493136) (lf 1099009158747635768) (lf 13624500363)) (node (lf 26941055082509) (lf 9371702677753190219800) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 8265069192104676802624) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943823) (lf 747685509006147604) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155217544) (lf 1008895937332641822) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4094107685) (lf 1144008871808172060) (lf 4094107685) (lf 4094107685)) (node (lf 14027399313) (lf 14966587500) (lf 14027399313) (lf 14027399313)) (node (lf 2089211) (lf 747687708834709540) (lf 2089211) (lf 2089211))) (node (node (lf 1946378251) (lf 900827140743299136) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124557991190806554) (lf 9371810767442782191646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564270233) (lf 765699906710355976) (lf 14564270233) (lf 14564270233)) (node (lf 3522845) (lf 90163711967268) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 1044932977064558640) (lf 11208351879)) (node (lf 57727649128487) (lf 9150404794865009737744) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624304800) (lf 7084387493895012302902) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911047) (lf 9002776796880513089548) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789811215) (lf 878296495538143256) (lf 43432789811215) (lf 43432789811215)) (node (lf 103365704237196) (lf 9150404799263056248856) (lf 103365704237196) (lf 103365704237196)) (node (lf 14027415693) (lf 9372062992111659581512) (lf 14027415693) (lf 14027415693)) (node (lf 15973810384) (lf 738671706507608084) (lf 15973810384) (lf 15973810384))) (node (node (lf 83572884127876) (lf 878301994438541356) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638441930791) (lf 954868679756480540) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109380) (lf 1098994318561935396) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523735103) (lf 1044926383753330726) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960965571011592206) (lf 1008919579315667022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222026797) (lf 7600833269868454576168) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056403) (lf 6936723444023752441864) (lf 2056403) (lf 2056403)) (node (lf 3309863) (lf 8781451909986754379812) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 9003083054849314373668) (lf 1138821)) (node (lf 864779649745617040) (lf 6862873421732043227152) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 69823350956063) (lf 9150449844055423057960) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709958062288) (lf 7231970428395444469768) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 92919001325703) (lf 3342703) (lf 134148204101680) (lf 92919001325703)) (node (lf 127554691580040) (lf 9371954874934276915216) (lf 127554691580040) (lf 127554691580040)) (node (lf 1630279) (lf 9371954895824997842998) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 855760902262603788) (lf 16712016041) (lf 16712016041))) (node (node (lf 44531361898509) (lf 107213926793244) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605713) (lf 9150593950447406153752) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532684431) (lf 950340894631034892) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 846758097833033748) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 837769597188259894) (lf 12282224791) (lf 12282224791)) (node (lf 3825655849) (lf 7822176178857304195102) (lf 3825655849) (lf 3825655849)) (node (lf 2023635) (lf 1004407182454145074) (lf 2023635) (lf 2023635)) (node (lf 3326211) (lf 97867273175090) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 846767996659007526) (lf 1409359877)) (node (lf 3020234789) (lf 6198817656675055681552) (lf 3020234789) (lf 3020234789)) (node (lf 17114341567) (lf 7084387488397454164012) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 6936642381429482881036) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3506559) (lf 9003083062545895768114) (lf 1006739467)) (node (lf 1417261) (lf 6862900447727854010392) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 8265096210403906191418) (lf 57729259970569) (lf 57729259970569)) (node (lf 200118431989860) (lf 7010510423617259749390) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 88520417992841) (lf 139651063988252) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089973376418857106) (lf 954855485616750620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14027448521) (lf 950352989795991572) (lf 14027448521) (lf 14027448521)) (node (lf 8121032761) (lf 81371108671508) (lf 8121032761) (lf 8121032761))) (node (node (lf 119307817394325) (lf 900827140340645946) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524816023593) (lf 8264961087021922041886) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288921) (lf 7674476113383164837896) (lf 6510288921) (lf 6510288921)) (node (lf 3358995) (lf 7674593222366639472676) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 93465736577066) (lf 13221666949)) (node (lf 127005875314855) (lf 6715389541134645952528) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592317) (lf 9150485875051465343020) (lf 4362592317) (lf 4362592317)) (node (lf 16443547845) (lf 7010501415318493364236) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 878307490117713936) (lf 8781532987974186729532) (lf 24740957921293)) (node (lf 59926672416781) (lf 7379472332187444281368) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 9150539929242110165056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1958119) (lf 87970862792724) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 12013707411) (lf 12013707411)) (node (lf 7852204069) (lf 1008906378532012060) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 122606552743972) (lf 1728707) (lf 1728707)) (node (lf 17114816755) (lf 90170691354660) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 954870336271843392) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648939) (lf 9371846796239801221150) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007709) (lf 1044923083607834632) (lf 1007709) (lf 1007709)) (node (lf 3473695) (lf 936838887815643172) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 103358120001584) (lf 13745036271623)) (node (lf 31339370061861) (lf 8264979093723850162192) (lf 31339370061861) (lf 31339370061861)) (node (lf 614467) (lf 8264979114614571089974) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 855760899175481356) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 864780748853870616) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040419495) (lf 7822257240352062128152) (lf 16040419495) (lf 16040419495)) (node (lf 114362766885004) (lf 9150593980134220103758) (lf 114362766885004) (lf 114362766885004)) (node (lf 16846348531) (lf 738671709997269012) (lf 16846348531) (lf 16846348531))) (node (node (lf 116558232961156) (lf 864785690951942188) (lf 116558232961156) (lf 116558232961156)) (node (lf 93694038668630720082395158) (lf 954873077803057180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 950362886877184042) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148555360443547838) (lf 1044928582776586282) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 86441664369572064459407374) (lf 1008922877850550356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064438813) (lf 9371720700947792756776) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126021966727823514) (lf 6936741458422261956616) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3244331) (lf 882795691481956388) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 936839987327270950) (lf 1138823)) (node (lf 8265006124671624741008) (lf 9150269686876188377104) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823216672799) (lf 8265096200508301541416) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 7674701293364533772296) (lf 843877) (lf 843877))) (node (node (lf 92919001325701) (lf 3408249) (lf 1044932977064607794) (lf 92919001325701)) (node (lf 10994736881380184383522) (lf 774702701744455704) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13490512007) (lf 7822284280641524072506) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 6272559595874242691086) (lf 1925227) (lf 1925227))) (node (node (lf 26939175837705) (lf 107214866432028) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227708629008) (lf 774706000279355420) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8781650092566125265038) (lf 950352989259120652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130791) (lf 1071938082557001748) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301641) (lf 900827140072210486) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 6715389548831227346974) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 116011227922488) (lf 1826967) (lf 1826967)) (node (lf 3326217) (lf 114359947362360) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 846770192460939306) (lf 4630618117)) (node (lf 1026915284316102818) (lf 7084261372214724771856) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140200551866551) (lf 8264979109117012951084) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 9002677717688710758412) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3342721) (lf 882809985133166648) (lf 9597722763)) (node (lf 59926672416811) (lf 9150296712871999160344) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877768) (lf 9371954898024021098554) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 200118431940652) (lf 846754799298215950) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 114908697043081) (lf 878301993499017246) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825623061) (lf 819749693805658140) (lf 3825623061) (lf 3825623061)) (node (lf 15101206729) (lf 122606553661476) (lf 15101206729) (lf 15101206729)) (node (lf 1121531563521933528) (lf 846758101054357524) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7969714099905612644488) (lf 1008908582051905594) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33539064487979) (lf 7822257243650597011486) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 7674485120582419595272) (lf 15101272277) (lf 15101272277)) (node (lf 3473689) (lf 6567806592340562624548) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 846770195682263082) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 7822194185559232315408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738222010417) (lf 9150512896649229615148) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 9002749775282748817420) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605188) (lf 1008895936393117712) (lf 1098982770468552766) (lf 9887652997286160605188)) (node (lf 59927477723149) (lf 9150359763266782461976) (lf 59927477723149) (lf 59927477723149)) (node (lf 7181295691) (lf 9372062987713613070400) (lf 7181295691) (lf 7181295691)) (node (lf 17114718443) (lf 1044923084413141012) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 878301994170105896) (lf 1220629) (lf 1220629)) (node (lf 7852236821) (lf 900822184887795740) (lf 7852236821) (lf 7852236821)) (node (lf 64327135043605) (lf 122606552809508) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 1044925284241702948) (lf 16846250171) (lf 16846250171))) (node (node (lf 837756402512576650) (lf 1116999922857476160) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001394393259) (lf 9371900839435329765406) (lf 138001394393259) (lf 138001394393259)) (node (lf 679963) (lf 738665109437841416) (lf 679963) (lf 679963)) (node (lf 3195173) (lf 1098968476816900132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852209157) (lf 3211625) (lf 7248216112) (lf 40133852209157)) (node (lf 57728185999397) (lf 7600923328666862616592) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 801717703244398604) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124972175) (lf 954852741401444376) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819161231) (lf 7379562404179991855128) (lf 12819161231) (lf 12819161231)) (node (lf 44535523139599) (lf 9371954912317672259668) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007157) (lf 6567788569145960087572) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 927836092177694764) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841255) (lf 1117005965339246620) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 122606955888682) (lf 729111) (lf 729111)) (node (lf 8523817057) (lf 10737877040) (lf 8523817057) (lf 8523817057))) (node (node (lf 8191210140627843104910) (lf 1144030866671910996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094009373) (lf 8264961092519480180776) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 936823494652854280) (lf 794719) (lf 794719)) (node (lf 3178801) (lf 1071946878650089508) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 936839987327336486) (lf 1204363)) (node (lf 319523) (lf 819734300642738192) (lf 319523) (lf 319523)) (node (lf 106115691405495) (lf 9372062974519473537064) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892581) (lf 9002947931467330224136) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 3539321) (lf 7231970451485188653106) (lf 110512261243017)) (node (lf 11611234443) (lf 927825091356753944) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 846764700405825550) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035244958226898321416) (lf 113262784528412) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466419) (lf 954849988058529820) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 950363984375562252) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783975) (lf 7010564470111323176980) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988180) (lf 1008906383028650038) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136281) (lf 7822194193255813709854) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 134154579509304) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293453) (lf 855787294031331388) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3539273) (lf 801734195918815274) (lf 9463472261)) (node (lf 1368103) (lf 9371657637358869921808) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 7600923344060025405484) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 87970325921804) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 107212047613968) (lf 1071984262045827128) (lf 10403045515)) (node (lf 33538124898317) (lf 6862945483724127797272) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 1648378493627318350) (lf 8560136005003482988558) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7674566190327676371080) (lf 878307491057238046) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852236851) (lf 927836086473162780) (lf 7852236851) (lf 7852236851)) (node (lf 15101206673) (lf 14161281080) (lf 15101206673) (lf 15101206673)) (node (lf 136905708339416) (lf 9002866873271107174420) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 972865490711117960) (lf 1144016568389681187) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 94905178124558541550665770) (lf 7379562407478526738462) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272265) (lf 666607515399782408) (lf 15101272265) (lf 15101272265)) (node (lf 3391773) (lf 765702103854563364) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 1098971775352274986) (lf 9597689991)) (node (lf 22542605918217) (lf 6863008529720864587792) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 9371900847131911159852) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 765688906225369100) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611021453) (lf 1144021517400522768) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059277) (lf 7379517368183718068248) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663115) (lf 9150539933640156676168) (lf 1663115) (lf 1663115)) (node (lf 15973810384) (lf 6125057704176870785044) (lf 15973810384) (lf 15973810384))) (node (node (lf 1946329093) (lf 1008898686447255592) (lf 1946329093) (lf 1946329093)) (node (lf 11363716799950563344404) (lf 1116994970222805020) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 102762974708232082422267924) (lf 116009483468836) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2048188) (lf 91270202916902) (lf 2048188) (lf 2048188))) (node (node (lf 10478164998020038606860) (lf 1008916280780783688) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150619963546) (lf 6715389554328785485864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827019) (lf 8560027915313891016712) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 7231925407792333471780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 882808885621522480) (lf 40134926082057)) (node (lf 57727649128457) (lf 9371810759746200797200) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295834821) (lf 9150485880549023481910) (lf 14295834821) (lf 14295834821)) (node (lf 15638257865) (lf 9002812825677532119052) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892706443) (lf 1116982327987077144) (lf 13892706443) (lf 13892706443)) (node (lf 104465014505614) (lf 9371810764144247308312) (lf 104465014505614) (lf 104465014505614)) (node (lf 61028197556239) (lf 950352988990685192) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662549) (lf 765693303735009300) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691241495) (lf 1008900885470511148) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 1144030862041055260) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 14160429104) (lf 974871) (lf 974871)) (node (lf 211114689232960) (lf 114359947362352) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 106113677910169) (lf 1144037463741677664) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559213) (lf 7379535391378320605224) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 7674647250169005228040) (lf 1843423) (lf 1843423)) (node (lf 3375413) (lf 846766897147379748) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 9002947946860493013028) (lf 90119)) (node (lf 106113677861009) (lf 6198790635077291409424) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823350956091) (lf 7379562412976084877352) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288977) (lf 1071931485487300616) (lf 6510288977) (lf 6510288977))) (node (node (lf 79791760605869320014209028) (lf 3342701) (lf 104460852903984) (lf 79791760605869320014209028)) (node (lf 92919873962120) (lf 9150539902853831098384) (lf 92919873962120) (lf 92919873962120)) (node (lf 15369674949) (lf 9150539923744552026166) (lf 15369674949) (lf 15369674949)) (node (lf 15638241449) (lf 7674692288364302270476) (lf 15638241449) (lf 15638241449))) (node (node (lf 1187857) (lf 107212987154460) (lf 1187857) (lf 1187857)) (node (lf 1071961176328683662) (lf 8265096191712208519192) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644899552838074382) (lf 950362884595482632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1117027414004498644) (lf 9002776801278559600660) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671546515) (lf 1116999921515298860) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220062870) (lf 6715371534432717832222) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023641) (lf 116010422566962) (lf 2023641) (lf 2023641)) (node (lf 3227907) (lf 846774597218435122) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7231970444888118886438) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1008885487810871312) (lf 1400995) (lf 1400995)) (node (lf 106115691372703) (lf 8264961094718503436332) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990887) (lf 666609713886167052) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 9003056040948131495986) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 6198817661073102192664) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874309) (lf 8265069188806141919290) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 738668407972724750) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 136350381572124) (lf 79724190736521) (lf 79724190736521)) (node (lf 837769598262853778) (lf 819747494782369820) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1712335) (lf 116009215361044) (lf 1712335) (lf 1712335)) (node (lf 8121131113) (lf 846758097833099284) (lf 8121131113) (lf 8121131113))) (node (node (lf 84122774184073) (lf 1144021519950659638) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639529) (lf 7084369466302363254814) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 630578717843881992) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 6567788577942053109796) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 9002812842170206535722) (lf 11074117765)) (node (lf 11342766215) (lf 8264898028930557345808) (lf 11342766215) (lf 11342766215)) (node (lf 1581121) (lf 7600959372857044434988) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 6567779557548658819084) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 837759150552727568) (lf 855787290541670460) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 6715389545532692463640) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 9150512907644345892928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958123) (lf 765699907515662356) (lf 1958123) (lf 1958123))) (node (node (lf 82814444134824463330082835) (lf 1008913529518686238) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094107669) (lf 837769590141796380) (lf 4094107669) (lf 4094107669)) (node (lf 15101206673) (lf 950352990869733412) (lf 15101206673) (lf 15101206673)) (node (lf 2056435) (lf 765702107344224292) (lf 2056435) (lf 2056435))) (node (node (lf 3959660571) (lf 927847087293972544) (lf 3959660571) (lf 3959660571)) (node (lf 105016045559987) (lf 7822320294045380313118) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711884953) (lf 87970057420808) (lf 16711884953) (lf 16711884953)) (node (lf 3359007) (lf 846766893926055972) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 97863783039024) (lf 13355835527)) (node (lf 31338833174537) (lf 9371765723749927010320) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953567392) (lf 7379535399074901999670) (lf 12953567392) (lf 12953567392)) (node (lf 16040911015) (lf 801717702841729036) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593089371192508422) (lf 878301993096364056) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103365704188044) (lf 9371765728147973521432) (lf 103365704188044) (lf 103365704188044)) (node (lf 13624713357) (lf 8265096221399022469198) (lf 13624713357) (lf 13624713357)) (node (lf 1900752) (lf 6936714443421567451156) (lf 1900752) (lf 1900752))) (node (node (lf 954846693886673028) (lf 837764099630121004) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65425170178103) (lf 1008911876090232860) (lf 65425170178103) (lf 65425170178103)) (node (lf 972894631594852500) (lf 116009885630506) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 115457101795695841518534718) (lf 93469226172458) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399830) (lf 1117005970372755534) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222026781) (lf 7822194198753371848744) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056395) (lf 7674593206973476683784) (lf 2056395) (lf 2056395)) (node (lf 3326247) (lf 9002812838871671652388) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 6936741474914936373286) (lf 1204357)) (node (lf 1008894837821472912) (lf 7084234350616960499728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576148511) (lf 9371810772940340330536) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709958062240) (lf 7674692286165279014920) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 110511187370119) (lf 3482023) (lf 846774590507515954) (lf 110511187370119)) (node (lf 127554691563656) (lf 9372062961325334003728) (lf 127554691563656) (lf 127554691563656)) (node (lf 5302198343) (lf 9372062982216054931510) (lf 5302198343) (lf 5302198343)) (node (lf 15638012073) (lf 9002866868873060663308) (lf 15638012073) (lf 15638012073))) (node (node (lf 26939175854089) (lf 100066497314844) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 9371954879332323426328) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297862) (lf 1004384090159480844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800631) (lf 855765297221992468) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 878304194132918326) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 8264898036627138740254) (lf 3825655833) (lf 3825655833)) (node (lf 1728663) (lf 116010422992946) (lf 1728663) (lf 1728663)) (node (lf 3350935) (lf 1098976176351641650) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 8781496947082539794470) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 6346391609265000529936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 7379535393577343860780) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 7010429357724455305228) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3539327) (lf 855787287454646328) (lf 2885787659)) (node (lf 26941055131685) (lf 7084261376612771282968) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 9150539925943575281722) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639370194860933164) (lf 6936741461720796839950) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114908697059465) (lf 774708756708950046) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 1008898681950502940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101206735) (lf 122605479002132) (lf 15101206735) (lf 15101206735)) (node (lf 113643491687329514818043960) (lf 1071938082557067284) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119307280490633) (lf 927848738104918074) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524816023577) (lf 9150404802561591132190) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 630578721870413832) (lf 8120901705) (lf 8120901705)) (node (lf 3375385) (lf 8560036937906308562980) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 1071950177184972842) (lf 13221798021)) (node (lf 12282290311) (lf 6862963493724590800912) (lf 12282290311) (lf 12282290311)) (node (lf 35738356228145) (lf 9371846803936382615596) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443547813) (lf 7674584201973245181964) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 900827137522073616) (lf 1044938474891575356) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 7600833261072361553944) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 9371900858127027437632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718415) (lf 846764700808478740) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 12013723795) (lf 12013723795)) (node (lf 7852204053) (lf 1116992771199516700) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 950357388916310052) (lf 1990867) (lf 1990867)) (node (lf 17114816747) (lf 846766900637040676) (lf 17114816747) (lf 17114816747))) (node (node (lf 12550660251) (lf 1008911880586788928) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648923) (lf 9150512888952648220702) (lf 103916399648923) (lf 103916399648923)) (node (lf 761883) (lf 6125057697579801018376) (lf 761883) (lf 761883)) (node (lf 3490079) (lf 1044925280483147812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 104457765847088) (lf 22541666164743)) (node (lf 26940786647049) (lf 9150422809263519252496) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 9150422830154240180278) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 936825693676109836) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956871) (lf 878307490654584856) (lf 9731956871) (lf 9731956871)) (node (lf 12819193999) (lf 8264979098121896673304) (lf 12819193999) (lf 12819193999)) (node (lf 13960298636) (lf 9371954909019137376334) (lf 13960298636) (lf 13960298636)) (node (lf 16577880243) (lf 8781388850795878055956) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558434312324) (lf 878307491996762156) (lf 116558434312324) (lf 116558434312324)) (node (lf 93696104730989123407855654) (lf 1117002666804314140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778329) (lf 950367284923760682) (lf 778329) (lf 778329)) (node (lf 1148555359906676926) (lf 93469226663978) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105014166282383) (lf 1117009266760155220) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575917) (lf 6863008542915004121128) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 7674611221371986198536) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 936838887815708708) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1044926379994775590) (lf 1204359)) (node (lf 1008911880453030032) (lf 9371630615761105649680) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11732696719620923932726) (lf 9371900844932887904296) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 876645) (lf 7674728314962298044424) (lf 876645) (lf 876645))) (node (node (lf 92919001391241) (lf 3424633) (lf 97863783088178) (lf 92919001391241)) (node (lf 10994736873683535806474) (lf 819738698689249304) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15503843527) (lf 8265006138411358617658) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 666610817424326670) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 105564055535644) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369129474381414416) (lf 819741997224149020) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8781650092016033906830) (lf 1004396184787566604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 1098959680723877908) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 927848737836482614) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 6862963501421172195358) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 122608297689144) (lf 2023623) (lf 2023623)) (node (lf 3178765) (lf 127554087092280) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 855777391849898026) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 7822131135164449013776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 9150422824656682041388) (lf 12819325087) (lf 12819325087)) (node (lf 7315726437) (lf 738678309214519308) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403029131) (lf 105564055560256) (lf 1044939574134423608) (lf 10403029131)) (node (lf 33538124898341) (lf 9371657641756916432920) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485861384) (lf 9372062984415078187066) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 855761998687174670) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817677) (lf 837759151492251678) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852204083) (lf 837764092583575580) (lf 7852204083) (lf 7852204083)) (node (lf 1712329) (lf 116009886548010) (lf 1712329) (lf 1712329)) (node (lf 136905708437736) (lf 9002857866071852417044) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 972865490711134356) (lf 1008913531397734458) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576115755) (lf 8264979101420431556638) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 720657313366704136) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 765702100364902436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 855777394937020458) (lf 2617319431)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1384489) (lf 1384489)) (node (lf 4362575929) (lf 9371873825534146887724) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 6936723446222775697420) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 1099005860212736104) (lf 9731940491)) (node (lf 90671650296583557193433100) (lf 9371720692151699734552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12175328513094792527882) (lf 7822347338732888768584) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17114718439) (lf 87970863218708) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946361877) (lf 878304193193394216) (lf 1946361877) (lf 1946361877)) (node (lf 7852040213) (lf 927843783054671900) (lf 7852040213) (lf 7852040213)) (node (lf 102762974726248130400632900) (lf 950363985986175012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332093) (lf 90170691780644) (lf 16846332093) (lf 16846332093))) (node (node (lf 10478020865789331144716) (lf 1144019869408149568) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015911276715) (lf 9150593953745941037086) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 6936714436824497684488) (lf 614427) (lf 614427)) (node (lf 3227941) (lf 801730897383931940) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3228009) (lf 130849266139184) (lf 22541666230281)) (node (lf 57727112224777) (lf 7822284257551779889168) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940559313576148996) (lf 9150449851752004452406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757367775272) (lf 7010564465713276665868) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13892722831) (lf 954870333587488792) (lf 13892722831) (lf 13892722831)) (node (lf 16040583335) (lf 7822284261949826400280) (lf 16040583335) (lf 16040583335)) (node (lf 44535523106831) (lf 9372062998708729348180) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679253) (lf 747678905762365460) (lf 7852679253) (lf 7852679253))) (node (node (lf 3691192343) (lf 927848737165393964) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 1144027563506122780) (lf 100617327796375) (lf 100617327796375)) (node (lf 680007) (lf 1098994318964588586) (lf 680007) (lf 680007)) (node (lf 8523817025) (lf 103364830920752) (lf 8523817025) (lf 8523817025))) (node (node (lf 8191210140627843072142) (lf 1117015863829921888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187757) (lf 9150404808059149271080) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 1044909887320358920) (lf 778319) (lf 778319)) (node (lf 3211569) (lf 1098968476816965668) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1044926379994841126) (lf 1335435)) (node (lf 352291) (lf 837748699420655632) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 6863008545114027376684) (lf 12953575611) (lf 12953575611)) (node (lf 1925349) (lf 6936615359831718608908) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 9002857882564526833714) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 954846689523630104) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 8265042167208377647162) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 855771899660582926) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389073414974177288) (lf 116559171977244) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3959873587) (lf 1008893184392282140) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412305) (lf 1004407179904008204) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114783927) (lf 7674647256766074994708) (lf 17114783927) (lf 17114783927))) (node (node (lf 84628054252196339615170568) (lf 1008913531129298998) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543145) (lf 8264916051025648255006) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 103361341448252) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 103364831313980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 7010564482205951082538) (lf 10000343173)) (node (lf 10846928731713944436742) (lf 6346436645261274316816) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114325175) (lf 7822284272944942678060) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 855771899526365196) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 878288798419763216) (lf 1099005860212703288) (lf 11476787339)) (node (lf 59927477723179) (lf 7084306412609045069848) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 9150485886046581620800) (lf 128107132035269) (lf 128107132035269)) (node (lf 1648386740300103758) (lf 846754802519474190) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 936828446616682632) (lf 900827138461597726) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3422855189) (lf 954857684640038940) (lf 3422855189) (lf 3422855189)) (node (lf 1712273) (lf 14966587448) (lf 1712273) (lf 1712273)) (node (lf 136905574121688) (lf 8560226080294565445652) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1269787) (lf 1144016570873266234) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 7822284265248361283614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950553) (lf 6936642379230459625480) (lf 16711950553) (lf 16711950553)) (node (lf 3440925) (lf 8781415881189735350308) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 97860293378096) (lf 10134560903)) (node (lf 57727112241189) (lf 7084369458605781860368) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691421857) (lf 9150593961442522431532) (lf 106115691421857) (lf 106115691421857)) (node (lf 16577798375) (lf 6936741460621285212172) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 107212584484888) (lf 11610988677) (lf 11610988677)) (node (lf 103915460010125) (lf 7600878297068635340824) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772278987) (lf 9371900862525073948744) (lf 15772278987) (lf 15772278987)) (node (lf 1949928) (lf 6272631656766815633428) (lf 1949928) (lf 1949928))) (node (node (lf 5704491029) (lf 1008913530189774888) (lf 5704491029) (lf 5704491029)) (node (lf 11363716799950965997588) (lf 1144016568389681180) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 102762974726246480931749908) (lf 122606553235492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16779215036) (lf 801732003874881574) (lf 16779215036) (lf 16779215036))) (node (node (lf 85837127663780156267462668) (lf 1117002671837872200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 6862963506918730334248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056415) (lf 738665112927502344) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 7674647265562168016932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79790579942186610048679940) (lf 3195245) (lf 936852081955274800) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 7822320286348798918672) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369576645) (lf 9371846809433940754486) (lf 15369576645) (lf 15369576645)) (node (lf 15638257833) (lf 846753699786588172) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671480967) (lf 1116999920173121560) (lf 10671480967) (lf 10671480967)) (node (lf 130854635782310) (lf 7822320290746845429784) (lf 130854635782310) (lf 130854635782310)) (node (lf 100949364644900102929465414) (lf 122604673695752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712114405) (lf 6567806583544469602324) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1008913530458210348) (lf 10268893331) (lf 10268893331)) (node (lf 855784546461073558) (lf 1117015860944044060) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038938879508502) (lf 14965735472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 211114689036352) (lf 127554087092272) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 123705863954585) (lf 1144050655733727352) (lf 123705863954585) (lf 123705863954585)) (node (lf 105565801365676) (lf 7822257249148155150376) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827023) (lf 9002812823478508863496) (lf 1827023) (lf 1827023)) (node (lf 3391797) (lf 8781496945983028166692) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 1071946878650515492) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 6346364587667236257808) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356211743) (lf 7822284270745919422504) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 1098953083654176776) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84122371432583) (lf 3244399) (lf 1098982770468175920) (lf 84122371432583)) (node (lf 127554691580068) (lf 9371900831738748370960) (lf 127554691580068) (lf 127554691580068)) (node (lf 14295801989) (lf 9371900852629469298742) (lf 14295801989) (lf 14295801989)) (node (lf 136904835899561) (lf 8560136003903971360780) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9346855575561) (lf 107213658325020) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605737) (lf 9150539907251877609496) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967751) (lf 950373879711924232) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 801722100888240148) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 1144008874291871788) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 6862945487022662680606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 122607492333618) (lf 1777815) (lf 1777815)) (node (lf 3252619) (lf 855781796473192498) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3547567) (lf 7674692302657953431590) (lf 1089541)) (node (lf 1466531) (lf 1116971880478375952) (lf 1466531) (lf 1466531)) (node (lf 140200686117047) (lf 9150404810258172526636) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892547) (lf 6567707499954620760076) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3408255) (lf 1071954575231909938) (lf 7379454317793767399556)) (node (lf 15771984011) (lf 6346391613663047041048) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 9150512904345811009594) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 6936714440123032567822) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992845) (lf 136352529055772) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089973376620322978) (lf 837761893560287260) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027448465) (lf 87970863112212) (lf 14027448465) (lf 14027448465)) (node (lf 8121131065) (lf 855765297222058004) (lf 8121131065) (lf 8121131065))) (node (node (lf 88520954929289) (lf 864793393975787578) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 7379517371482252951582) (lf 8120639513) (lf 8120639513)) (node (lf 6510288969) (lf 630578718380752904) (lf 6510288969) (lf 6510288969)) (node (lf 3457297) (lf 747687701855387684) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 855777391849963562) (lf 13221601413)) (node (lf 15503532199) (lf 9150341744470226436112) (lf 15503532199) (lf 15503532199)) (node (lf 35738356260921) (lf 7822320301741961707564) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 738667308461096972) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 878304191582781456) (lf 8781505966376422457404) (lf 1155085)) (node (lf 33538393350157) (lf 6862963498122637312024) (lf 33538393350157) (lf 33538393350157)) (node (lf 7969930299079227113608) (lf 9371873836529263165504) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718439) (lf 87970862727188) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 1116982328389730334) (lf 10134659219) (lf 10134659219)) (node (lf 7852236857) (lf 864791188308672540) (lf 7852236857) (lf 7852236857)) (node (lf 696403) (lf 1004396186398179364) (lf 696403) (lf 696403)) (node (lf 2056427) (lf 90170691289124) (lf 2056427) (lf 2056427))) (node (node (lf 3959676955) (lf 927848738507571264) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559979) (lf 8265042151815214858270) (lf 105016045559979) (lf 105016045559979)) (node (lf 778333) (lf 87970057486344) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 855774093315014692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 1071954575231434800) (lf 13356032135)) (node (lf 57728185999399) (lf 7084387473004291375120) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953551008) (lf 7600896327959819272246) (lf 12953551008) (lf 12953551008)) (node (lf 16577781927) (lf 76969572433932) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 837759151089598488) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819194023) (lf 7084387477402337886232) (lf 12819194023) (lf 12819194023)) (node (lf 14027366541) (lf 9150539936938691559502) (lf 14027366541) (lf 14027366541)) (node (lf 16577896691) (lf 7010501419716539875348) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558434312338) (lf 864785690750451747) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638307680295) (lf 1116998268757737500) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109332) (lf 950357389318963242) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204310388927) (lf 93469226237994) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551960982613777399822) (lf 1144027568137027662) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094124077) (lf 8264916056523206393896) (lf 4094124077) (lf 4094124077)) (node (lf 1663131) (lf 8560036922513145774088) (lf 1663131) (lf 1663131)) (node (lf 3162411) (lf 846766893926121508) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 91263223595046) (lf 1335429)) (node (lf 1008911880453079192) (lf 7822104113566684741648) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823216705591) (lf 7822320299542938452008) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709957996704) (lf 846751503984590856) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 84122371432581) (lf 3252619) (lf 855781789896474674) (lf 84122371432581)) (node (lf 1400875) (lf 711652306021744664) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 7379562422871689527354) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 936825695555420172) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361898505) (lf 107214597963804) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132547092496) (lf 9372062965723380514840) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8191291231262545068174) (lf 950349690724188172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130803) (lf 936830091722620948) (lf 16712130803) (lf 16712130803))) (node (node (lf 6715326495144419672198) (lf 864791194952532022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639543) (lf 9150341752166807830558) (lf 8120639543) (lf 8120639543)) (node (lf 1827015) (lf 122607492759602) (lf 1827015) (lf 1827015)) (node (lf 3547567) (lf 103364830920760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 801734195516145706) (lf 4630585349)) (node (lf 125905692598437) (lf 6715326490739862650896) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 7600896322462261133356) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 666609717912698892) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3211649) (lf 1071960072789655608) (lf 2885804043)) (node (lf 33538393350187) (lf 7822131139562495524888) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877828) (lf 9371900854828492554298) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1639370194860933164) (lf 846754799298150414) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114909770817679) (lf 878296495940796446) (lf 114909770817679) (lf 114909770817679)) (node (lf 4094107699) (lf 1116985074618007580) (lf 4094107699) (lf 4094107699)) (node (lf 123709085573265) (lf 1004406080929234964) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905775554793) (lf 1098959680723943444) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 119307817394313) (lf 954865386523361338) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524279021593) (lf 9371765731446508404766) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 720654014831771656) (lf 5973286937) (lf 5973286937)) (node (lf 3408153) (lf 747687705345048612) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 1098971775351849002) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 7084324422609508073488) (lf 15503646887) (lf 15503646887)) (node (lf 4362592313) (lf 7822347323339725979692) (lf 4362592313) (lf 4362592313)) (node (lf 15369543845) (lf 738667311950757900) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997286160605194) (lf 954852740864573456) (lf 1071960072790048828) (lf 9887652997286160605194)) (node (lf 59927477723173) (lf 7822194189957278826520) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 9150593972437638709312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2089199) (lf 855771900063236116) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 774711505823563816) (lf 12013756563) (lf 12013756563)) (node (lf 4093943829) (lf 1144014369366392860) (lf 4093943829) (lf 4093943829)) (node (lf 1728659) (lf 1004400584444756004) (lf 1728659) (lf 1728659)) (node (lf 17114816699) (lf 855774099891798052) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550627475) (lf 1008913531800387648) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 8265096195010743402526) (lf 138001394393267) (lf 138001394393267)) (node (lf 680011) (lf 738665108900970504) (lf 680011) (lf 680011)) (node (lf 3522847) (lf 90167201628196) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852209159) (lf 3162467) (lf 114354578456624) (lf 40133852209159)) (node (lf 57727649128485) (lf 9371783738148436525072) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 9371783759039157452854) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 76973062094860) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113809185431687) (lf 900827138058944536) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040583339) (lf 9150422813661565763608) (lf 16040583339) (lf 16040583339)) (node (lf 13557596300) (lf 9372062995410194464846) (lf 13557596300) (lf 13557596300)) (node (lf 16846315699) (lf 9002749779680795328532) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 900814494413422636) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1144024264971190300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 1044951123436044330) (lf 729159) (lf 729159)) (node (lf 1148553160883421374) (lf 1098971778305130538) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191075032088930599054) (lf 1117009268907638868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362575901) (lf 7084369471799921393704) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 74770549178376) (lf 6510321693) (lf 6510321693)) (node (lf 3326251) (lf 1044925280483213348) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 801731996895559718) (lf 1335431)) (node (lf 1335331) (lf 711647907975233552) (lf 1335331) (lf 1335331)) (node (lf 11732696719620923932702) (lf 9150593959243499175976) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 876647) (lf 8560226073697495678984) (lf 876647) (lf 876647))) (node (node (lf 110511187435657) (lf 3449251) (lf 1071954575231483954) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 837753097467166744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 9150449853951027707962) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 765699907113009166) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398541) (lf 107215269134364) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369129474381381648) (lf 837756396002066460) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1712209) (lf 116007872430092) (lf 1712209) (lf 1712209)) (node (lf 17114783987) (lf 801722101290909716) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330428896601853558792) (lf 954863187500105782) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 7084324430306089467934) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 14160855096) (lf 1630359) (lf 1630359)) (node (lf 3195149) (lf 10738303032) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 93465736511530) (lf 4630683653)) (node (lf 1026913085091496068) (lf 8264852992934283558928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17114325179) (lf 9371783753541599313964) (lf 17114325179) (lf 17114325179)) (node (lf 7047258181) (lf 765699906978791436) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 878285499884830736) (lf 104460852903992) (lf 11476770955)) (node (lf 24741897609229) (lf 6346436649659320827928) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 7600959383852160712768) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324303) (lf 936826793187803150) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114909770817673) (lf 878304192522305566) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094058533) (lf 864785690750451740) (lf 4094058533) (lf 4094058533)) (node (lf 14027399313) (lf 14966587440) (lf 14027399313) (lf 14027399313)) (node (lf 136905708437720) (lf 7674701299961603538964) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 972861642219094152) (lf 1116994973108994106) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 67624193450027) (lf 9150422816960100646942) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885013) (lf 6051198663690790535176) (lf 16711885013) (lf 16711885013)) (node (lf 3522841) (lf 6936741473815424745508) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 9002866885365735079978) (lf 2617368583)) (node (lf 26940786663461) (lf 9150359758868735950864) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575921) (lf 8265096202707324796972) (lf 4362575921) (lf 4362575921)) (node (lf 7047274535) (lf 765688905688498188) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988683) (lf 1116999919636250640) (lf 11610988683) (lf 11610988683)) (node (lf 103915460059301) (lf 6863008534118911098904) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695947) (lf 9371873840927309676616) (lf 1695947) (lf 1695947)) (node (lf 17114718415) (lf 1071944682177413140) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190542357) (lf 878307491728326696) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172407341076) (lf 954865381221548060) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 102762089264516544363790356) (lf 1004407181514620964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2048244) (lf 1098968479770247204) (lf 2048244) (lf 2048244))) (node (node (lf 10478164980977407000588) (lf 1144021520621748288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 102816351084699) (lf 9371954882630858309662) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 7010501413119470108680) (lf 1007643) (lf 1007643)) (node (lf 3309861) (lf 6936777502612443775012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 134148203675696) (lf 40133852274697)) (node (lf 31339370061833) (lf 8265006115321614434320) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 9371810780636921724982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757233557544) (lf 8560090967907697573900) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10671480971) (lf 1008895936929988632) (lf 10671480971) (lf 10671480971)) (node (lf 16040386703) (lf 8265006119719660945432) (lf 16040386703) (lf 16040386703)) (node (lf 61028331806735) (lf 9372063005305799114848) (lf 61028331806735) (lf 61028331806735)) (node (lf 8121131093) (lf 7010510426915794632724) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080563219) (lf 954857689941966892) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418983) (lf 1008922871206674460) (lf 135801968418983) (lf 135801968418983)) (node (lf 679959) (lf 116010422517808) (lf 679959) (lf 679959)) (node (lf 8523620417) (lf 104464342564912) (lf 8523620417) (lf 8523620417))) (node (node (lf 8191210140077751713934) (lf 1117015865977405536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559227) (lf 9371765736944066543656) (lf 12953559227) (lf 12953559227)) (node (lf 1040479) (lf 801715504221143048) (lf 1040479) (lf 1040479)) (node (lf 3244337) (lf 7010609514903689986084) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 91266713321510) (lf 1597579)) (node (lf 417827) (lf 864770297587531792) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 7084369473998944649260) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 720657313635139596) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 855781792983531570) (lf 7379382255801213173892)) (node (lf 102815948431499) (lf 1008889885857382424) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 9150485882748046737466) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846282987) (lf 936836692953399310) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605750796) (lf 116561319460892) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 1116979577059786780) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 122604942622732) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 801722104780570644) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988168) (lf 1116992774085738550) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543129) (lf 9150359766565317345310) (lf 4362543129) (lf 4362543129)) (node (lf 6510288981) (lf 103361341546556) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 1098982773421408318) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 7231925411090868355114) (lf 11074084997)) (node (lf 10847144912192706764834) (lf 6862945479326081286160) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140200551833759) (lf 8265006130714777223212) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693605) (lf 87970326347788) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 774708755769425936) (lf 130849266565176) (lf 13624270987)) (node (lf 59926403964941) (lf 8264898033328603856920) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 9371846814931498893376) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648386740300070990) (lf 8781496933888400261134) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 936836693155233932) (lf 927848736225869854) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852154917) (lf 1008900880973791260) (lf 7852154917) (lf 7852154917)) (node (lf 15101206729) (lf 104464342736958) (lf 15101206729) (lf 15101206729)) (node (lf 2056315) (lf 936830093601931284) (lf 2056315) (lf 2056315))) (node (node (lf 2080612379) (lf 1144016568389754938) (lf 2080612379) (lf 2080612379)) (node (lf 94905178124558541550600218) (lf 8265006123018195828766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272217) (lf 7674512142180183867400) (lf 15101272217) (lf 15101272217)) (node (lf 3473693) (lf 9002776810074652622884) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 846774590507466800) (lf 11208302727)) (node (lf 31339370061863) (lf 7822239221555506102288) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953567420) (lf 9371954890327439704108) (lf 12953567420) (lf 12953567420)) (node (lf 15638257863) (lf 7010528436916257636364) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 878288798956634136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103365704237220) (lf 7822239225953552613400) (lf 103365704237220) (lf 103365704237220)) (node (lf 13893197963) (lf 9150593976835685220424) (lf 13893197963) (lf 13893197963)) (node (lf 15973810384) (lf 738671705970737172) (lf 15973810384) (lf 15973810384))) (node (node (lf 117108257235091) (lf 1144021519011135528) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 900825483422728220) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 1071972720797663268) (lf 134704738771093) (lf 134704738771093)) (node (lf 1999036) (lf 91270202982438) (lf 1999036) (lf 1999036))) (node (node (lf 10478164998020038557708) (lf 1144024269602144328) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1548349) (lf 7084324435803647606824) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 747672308155727880) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 8560090981101837107236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760533807327459983364) (lf 3244397) (lf 1044938474622779440) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 9150485859658302554128) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495621) (lf 8265069186607118663734) (lf 13490495621) (lf 13490495621)) (node (lf 136904835915945) (lf 855760899175546892) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892706439) (lf 1144003925751349272) (lf 13892706439) (lf 13892706439)) (node (lf 130853293572238) (lf 8265042148516679974936) (lf 130853293572238) (lf 130853293572238)) (node (lf 100948774286038799349235726) (lf 74772361183240) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712114389) (lf 765693304271880212) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1116987273641295907) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161190) (lf 1144037459110920220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777875) (lf 116011093688368) (lf 1777875) (lf 1777875)) (node (lf 211114286383168) (lf 10738303024) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 106113677910161) (lf 1144050657881211000) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564735) (lf 8264979106917989695528) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 846751500763332616) (lf 2089183) (lf 2089183)) (node (lf 3424565) (lf 9002857874867945439268) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p40692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161439e47818f021f9a3f4c7f70fb7223c43a479783a2073c012478f913e1e5a3c0c7810fe60c423c6c649229d1e26084830e8f0f1a942f547838f0621f43554633911e21fa1b9c22121b50d4e3c787b6852f1794276406780ce166a149c6ad0622034443e42918c921b92119c221008a0b7411840d1913e1fd205fc64d015b0884119405180a202fc15580ad01a2386a056c05104420a4411b80491b7e01146d58027017e0aac3cd8e1508d20a5c32083531c1a0b5c6f68787015a0a548a48828852302fc3268e1b052236ac16e8372852302fc1558051052237b470c87870c660a5c05687da847300540b540bf80a237cc1108231008a3864684878880a30a5c02883b104420a4c70180bf1bf60f5c70d834d04710f5e1109132847336fc024814b0472187c19543b3844244c2149ce0305263862150c14b22810a4e1498ded05560ecc6fd82a11c1a0b746d580ad0d2e0a5c1eb43b3852e0aac14980511bda0ecc70682dd1b5602b470c878d1c051f6e357887b0f021f9c14a478d9bda1a5c1ebd15105290a4e16b8e0d05420a4c6fd43d58f1a2212150c2a102961fa2150c29700a20ec41109166853f22743ed42978442087410f8ded1bf60a5c7018db3045e0b5c7068345068e36fc70d814b22821ba414f82a107aa0f641eb91629b67380c10f8dfb043a37b411091351b7e01240a582390c3e19341958e1b07960d1c7064297843a37b414882210556454c118429181a21e241488e1a80a337cc1108051052e0aac11880451c3234261658daa8fd3456c6df429780a2034470d8789052237b470c863b21e621ec3c087e7052d1e6e110804d0c9e08da3c4c0d11c360884118804922b236fa3c3c0d11c36386411086971bda0a4489f8231008a13c2148c2d706e5034670c82210c9a08cc11b8027008a01340248dab1c2a36fc06886970521034670c863d08d21abc43f88830f0e1e24416879b08f2057406880ad052345746f640519be609540288dfb1c060a4405f8ded05560a5c70c87e70fd21a5c3c087830fe621ec3ee83110d5e0e243098635047e385c13f8de49a0f21ec357450b8f0e1f7a05fc22106660cd46df80bf1c350a4e701829184420cbc19983351c1a36fc70d82d7017f0124326823880cb11bc032850b0cc61262028cdf304420a446df80490296014411c861f0c9a0cac70c8e1b017e0a4c15982c9226e37b2149c25506221fcc3c087e7052637b41e58373a2ca3832149c697052502fe1488dbf0442012402882390c3e193470d814b065637cc8b28e0d078a384c2268e0280a3380c8b58ded052e1f9c3c087f300a20aac12a8df306e638341e280be86e70aac12a8df308a60c4214bc2ab22a901468b58ded05560a446df814b0442450470d8e03068e383416e8dab1c3202b434b82970fce1fa43c087830fe61f74701814b04420cac377862f064a012412a8df300a20dcc05fce13089a0c42028c35f1a0e34246f2823d00a2015c0128db3017e02ec2f5516b852236fc0a5822105ae38348b59167a282459a8b5c2d71c1a08bc1ea83d907ae0a7c15091630dd2459a8b4c7db113a1fca8b3ce1b22cb0d1c7015163844243640a580491a0e3424128916188e217aa128c631004a094431880250e3e457e0c6838485230a446f6913522bb0b5c706915b868a380a89ac2212269454e0228dab1be60b2c70c429185220d7c8a991571c3645661a68e02a2af088432686e90472003419442918522454e8a98e02a2ab0a4c34b8e18a2a70aac1a28e0d05ba36ac70c80ad0d2e0a5c8a8c7e70f021fcc12a8df308b20c42148ce03069a386c12a8df3044219343748239001a009c022804d065236ac70a80ad05620a443f387e90f021e0c3ee9151048637928a8c469047e184c414514f844208e28a6c46d009a193c244514b844219241195149913a1f9a8a3c5870709451626d84eca287217c3cd51418dd20caa89fc221009a193c11a513d90fe44ee44787d481871a9c06182a8a273052c37483cb065544d689a8e02a26f0f2c7065135868a0ccc1a68e0d1bf6386c1e591338c9a1ba4195800d047120a63ca882901a2057423c5131864a0c9c006861f047144be10e8057048144b645287c4a2571ba438250bb8e4a1c9c85d512980aa195c1205127818617aa304c5fb0c121da42f2850ca24b098c12b8ddaa24717ec890c5bd0c1934762fd852309ae143a68dcd1b1a3a166a3a9c7530ea218c288fd0f103ee133e0e580248993133c2c184c8a23b1a8434f85eaa237170c0db51198b8606e288bc8630cef228442446758cee184c33a51158be2155c0eb91139096225c3de51118bde075c303910f8f762284431510d87de0e8422d44df89be1452885c7470c6144262fe848f09ae148428751078e920a641fc83daa20b123c28951038bf614cc305510189ae13a287fc19f21fb1f1445287aca1f717140dc50f98e3e18c287bc1c507d20ef20ddc6a70bd506c60dd8587036143d61e880c1055143ce34b86aca1e306140e481f687c743c45ac83e3167d43c61f283f1186543be2fc81bf0b8d43b60e681f0a1d70e2420090e9863a0dba873c09b0995439618e83e106b1171e20390e08adb151c2b685c70ab1438e871839f071a31d2871caf907122b8a870c17b03c9437e05a80b90bd54376316861d21b7012411c50d982960ca286bc2190459) (ReplayFast.packedGroup 6 0x48760ab819aa41348245f3921b8bf61832904d2091645485e366848f09ae1432904c53317d21dcc5f5920917be05ec0df85f9242e2f7420690e124331f2444b880921d31c2c1c790e8a42f1084231c3f708c548262998be924162fac2ff87792411482e299877517d1481e591853317d22f6c903920b17ce16fc2d98ab717ca05d41cd92158be2055c909c6f722ed482e2c385850a662fa4905877323b62faa906c5450c1d481e906920717d6484621686010e86483e367876ca41b1804904920b8a662fa43bc8bdea40f180490392098c1a2f9a903c5330ee62fa2902c53317d21dd45ef5203863a43da900c601087243b28ffc34d033147f686f8024a3f714c428951df8e2a1cda4a8c3f723bd253e03b81988a6714cc4a7895123f31cd4340867923ef47bc31891f58e8a1d5a20fc601083d47ce2d3851f0c0d47c61ef8466a2171a0488551ef8e8e1d5a20fc41f21d947b635a83008f9f209c3e7510ba2161d5a8f5c7c906de47a644b8808a3cf21948f2c8970f61478e389870f0c61478629c860aa3bf1d243ac4be397c6135c8eec6cd0a19476e2ff842d03e217a43b551d982ea10348eb5173a2e61f128ebc5ab0be6071c8ead1bb03c9474e2a6874b0de147461ef875ea39f15242b351cd88f6158a7bbc17b22dd114e7c884531eed472e0638138a39315242b1486990d621a28e3c14b064947160e283e503b1470e0cd91c183b246fe89b87aea37b06fc0b9913103c946ee87e819aa35705cc8b740a78bfe11048d540a5814a002405351b98e861d628aec68122b9465e38885ff232d14ce2998beb0e2217fc4a78951232f1be437e8743232d46de21691aaa36b1b5c5f151b382ae45ae2a3916aa3630c743e690f710d6204a8d7c711235b17fc8d5c7430ed5465e3b4918d8d821b1c31851898b8a06d28bfc38d06dd45ce4528860a2cf1804212818b03e1456e2e2915a8a672c8c8b98533156e465c5ee81c50de61bfc5f2854702ba16942ac83e922cd45ce2f8918c8a672c8c8cb8bdd0b8a0fa42998bdf0dfe2f948b9877717062f9c30081fd0c1914ce299918ca207072c07381ee8a67465c5ee8b2307d217143a085330de617c40ae910310d6204c8bf8b8303f611841ff842521ee0c745ed517f964617c42a386f323122f9c2cf917f0ab146262fd9188a207151c42685590b3e16845f3910317c1468e1cf91a2a2ef16942a39176a35345d42ac51a790d246964358822a347151c2d2817302b2066c3d687af114a22843e2884903ca17342ac51a18e2a467e2e086890e75467645288a2a3371a243725199820e075a8cbc533232b1d243ad5193833e0d140cc51918862062c876518f849e0e1a299c533231b1bfc5f2518b886637ca8c0d1170ab145be2fc8403038e0792299c3df0de614cc8b7918117ce46245c182032241462659191890be2151c0df91670ab2169455b8207224146262de8157156e081c30651879092228441a5181964617c42a386f30b3e46048c2c15d0ab146062998b230be20f7c42588970f7a45fc5c1918107be07640e283f717b9460e18e83bca303054c0ab8ab722cb17148b2517f9096225c3de85f1037e45f60ae81d8a2df2c8c2f8854707be1bcc30085fb17062f9c0df859f22de45aa8bcc897109545be0ae8b228a6745bc5f58b2307be2f7c8b98b830c022f7c8b78beb16460f7c2998bdb081245e2299c3df164645bc5f58bdf22e62e0c1fe8431031643b41ef8b2322de2fac8b98b830de614ca8b9c40b22e514ce0ae85f10a8e1ddc5f385bd0c1607f41008ab7147a0e7c2d28559109222843d781a100ee14cc5f05179a2e62e0c8bc877717cd45ee45088a6a2f316f42f885470de618340fe815d07122adc2d2817522ef15640cd9175909222843d751738bee17c42a386f3037e05740ec87bb0f7a228444b87c7109607942b98558a2df2c8c2f883df0bfe1c448b7874f22e22f7c3b5843908662e0c5ed815d226545c63a787110bfe10843b5516f8e2217fc59185f10a8e1bcc5ee81c50eaa0ff43b5815d07fe10b4213845d17062f6c2fc912117ce167c2ac90e122db212445087c6a2d715648b3c84b112e1ef40ec516583f605fc0da51638cb61da28aec7110bfe19e4318874d0d821da28adc183036945662ff87430e221da436386c10e6e455637c86fd0c61454e43587cca2a3443c0ec513791421eea89ac7c5114a2072899c1bf21de44c60ec8e1b8f8a22943dc4e1782fe43b270ac5b70e6d38362d58606845b00e41164e0388f615926fdc3ad0b62067a334c6690cce166a6f9c74f1bdb1c743b5462d8c5218b40a7832a910f21ac3da47d58faa223c43f86ac8fcf089405b82db05511f7e3ef8763111e221c35c473d8fce1cf46fd47e78fce385243ac5c10e6d0c3e18780d181a21f4a3f3ce0300a237643f38e0d1bd91f9e1d88df300a237641568e0304d608641a58e1b10ea385c11687d1113a1f9c8aa4e1780a2385c6ec50db8b8a06da70bc63f1c3138361e58e0c9c2b380c0288dd906920d2c6df8e1b0543089c1504e0d86863832709c69b1bcb02bc14a4db38e2a1704347873889cb13942f5482f90be20ba6d5c29f0fa134260a5804302c5221632e86308927124c012447788d2154c23b487580a237640138039006a38546df8561029605aa414c04b0ac205aa39ec0511bb20cc470147358e6a)) (q (ReplayFast.packedGroup 6 0x16948d481a08f6f07342fd874906fe174c56485b1075e10d49108c430ed61db46f985850b32162c35a8c1f0c1607dc2f581750a2e142407084d117d630ec3db85f50a02209c42252218ba62b243a48155075e16c4910889917c621ac61c87b500f60682930c66d17c630e2910c70917c630e4905c66d0e5a2f9e379875697071c243ac86f317c61cb43368c388ba717ec0fe922080c71d240318b9d0ba62e5c5f391d517052f9e0318b9d172e10dc5c1c77717412ade38891970e66474c8ae45d3a4162e5a2b1c5ff241d018e8ca92610ba60dfc1ce806317062b440aa843517ce1d2421a91d518be30942048d931e4e2adc2c3818502ce058c37f804b0ac52e0e03185d3039a18041ef874902fe10d470b81f703f22e0a937c5d70b960762936c15302ba2c8c62b4b8386fe295418691d518be05fc1ce8b830e2a0e1417b906d230b1d8c83a4b83a3aa317c1bf8a55061a0e74612840908b6207c45087bb10921d5c37986ff18ae151c2f8815d0aba2e0c0ef84730b42031c62491818a6a13c25c1c6f30dfe315c2f8918480c70dfc2e9839d230210c40c58ab70e9210c48ea87150316493c1c280630b8a18041bf87770e7626245c186890cf235ec08084990b3546062e9837f230217bc2f9839d0c021d243bb843523aa2b5461485ab02aa05d40cd8bdf0f621cd444b868910ca313470691f30a32145c52c8c5501e21b4426b8510a4d74794410526994a614746274b238a922c8a8c0c17f0bde17cc0e686010e921ddc21a91d51c2e07dc0fc8a590202315428e87570de61bfc62d85470b3e05748c08606a4cf151c2d1815d0dee17c42ac51cd8a924732701c5491c05499633685ad00f2123428d84b2a4c346542e986010e92498462e92650eea483c62f52658872498e3ba8c5ea4c318043a492610ef21ddc9078c60a4c310e492fc77924b71ddc63045d38ba61d2421c8601241d174e61f8c430ba610c40c58ab7232210c492781f9149e1dcc62085c50e2a040461d851d222e1cda2e9cc43187e17bc1ef837f183e0e2c21a925b159216ac0aa817517d61ebc3b988a118821eec42481d90ba62adc929925d8b0e166439b525b8c02385c0fc8a4f039a05fc0fb8101187614743b98c41222e49663a48756a4af1c4c33c8732a22f17bc2f986ff187a151c2cf9253222e181a92ac6790db9494e37986ff230a30f291fc7731885482e3bc8b9e890312042b151d58bfe1c443b54beb82aa066a5f4c43117cf062c55b4bdf8de61bfc62d8bdd82aa45da5c1c601061a29640fc84351c2d2c8e37f8566956f073430090ed03ee28f607882148a67169490e4421a2aa1d7a1bfd20b17ba2f9c1bf8bdf1646080c5c181bf0bf2081c55b81730a662fa42d88a3d08ba108491f8beb074e055420891d4a4a343f40f2520b97be0fdc51e4bdf97be2f9c2fd842124162fac38e8743247310f43b5523182ae076251eca3d17d648163a1875a97c346fc0cd4a3d97ce0dfc2998be90bee4814103820904062c8c55b8a3d170616c40b981bf232a2f7420881e50f8a22943d68be317c201dc0aa819897cf2f9c9189238a49f18040c581cd03ed49360e283e9249705540ec52498b2e16541c052478de61d7a921c4d70bd549060af802497cb1bec318437f86fe0f7c591924317ba071492085fb0a662fa4306859d0b662f9491dc15d0be21bdc8b5437fa4761184210842324750df61be859906fd49160b99176a48748ec21084638836118a920d23b24622f9a91fc71d235948f60c185b9036946463009190a4772f7c2998be924762adc1d69239247a28f490d85bb17c2029403b8dc6a47b48dc91c523ba47217ec910523997be14cc5f4877917cd446604b9118a46f17ec90652358cee224a919c08f010e0092918c4210a662fa43b98beb245f17fc3a1871d084e1daa916c1c724570dbc914c3bd244f201c912c8a1101d20164528804a4470c7484752218b7e183290fc6d3236d481e45288510af946de38b871b0c6146d62dc856697c717ec29f85bb0c1520964138824908722344214bdb8a7a13b2210cbdb1646481c90f853317d246d42c085850b3a108451e91b7170617e40df817b17c62f9c2dd85bf0b662f8455b8be500ee0e6c2f8815722ee488c0cf51b78a662fa41018be70ee646dc5f5442183fe10845c151b5a4422e0c2108a3d17c62f9c1038ab70a662fa41cd85b117c62f9c2fd817b037e17e4305922517d61d0c0aa819b0f5a22943e290e103c60ffc07191b50ed948962998be9073616c40bd85f9082643843e2853f114a2f843d6921980ee067a5f1c1bf0bf214cc5f485a90bde1dcc5f587430bfe48642ca8be30c0e218445287c521c20ffc9074be38bfe145c28e8be2884314cc5f48209040a2f9c55b877307362fac3a185ff02aa47645ee8421241d48862998be90c02080c5f3877317d61d0c216920ea43f2c8c5ed8bdf2442487c5c185850a662fa45ef8775014e2faa910c53317d22f7c3bc8be7241317ec8f0520796462f6c2998be9240e2e0c2fc81bf02f648242ce921f17be48845f385bf0b662adc5f2839b02ae17c40cd917724471eb437988a50f8a43844a8840d17b9488690f8bdf0b0a16040df921982f617e42998be90ee62fac3a1876b07fe1084870921917b9487e2ce817b0a662fa41ca90ef0f8a22943d6877917ce16fc2d98ab717ca) (q (ReplayFast.packedGroup 6 0x2e0e21b876a8acf0dfc5c191dd00c60e642fd81e117c61ed42c2859d0b664a2c8c592a10e92475493081bf0bf2443440e881f114a22843e2884903ca159c0b98acea3174a843a4918b23ab0ffc3b58ad518c2316c0b99214a3174a8493081bf0bf24a8c8ea918b15aa316c37b91a2a54706fc2fc85c702f61c2c3e287c9114a225c3d688471012159c1b88acf04c237ea945c39900c607848ee928b0f6949861f792608f6b17ec3da860ca5430eac1d48ad2a5170e642d991dd00c64a2c5c1529f8be22f72945c40b07de1dd4930c5f915a631640aa85f12379448689b881e8f4b49940908837112e1e925c1c3990bf6018c0f0874906fe47742a08c41224216f43dac20b0a8a182a2a0cac902e606fc2fc81e10b6249d43d687af0f661ed445288a1111a21ac3e287bb107222640f283ff15920ebc2d892610bf615042c285b30ed630f462185f102ae2e0c1ef81d88a832b242fd860d0c16082c28b85410a5e30e461d807b24ef1234259521d907e1e828eed2730731470e5f1852d1872499461d45678be247721ccc06306fe0e642b3927723862b441d4817325161f1445287ad243a16742d785a51892315c37f91cca51706fc2fc90ef03ca3094205920b18bd487690e819b18ae4a260a992518b6e2c8a8e1c37f00c60e642b39277238547562fc8c21158a01ec1d4817324a2067a8e1c777238616742cf85ab25162b5490591d4a3871ddc1f7839d0bde06fc944920b15aa05cc0aa91c2a5131ddc1f785ef0e924a242db929f02aa0574567529f8bf244cc6148ac524f246f293bc0630ace0e6493b85c5037e17e41f7926d24b21bfc94e8c570ae617c40ec91330f763094450920b0f8e317c20581e4a53b1bcc37f8c57251f17c48b5527787324a3c2cf80630ace169c93b529b8b8a1cda93bc5c50eee4a2c8ea87152416313462d86ff0d121ce28eac77724ee4752945c77707de17bc8998153251549de2f79276a51f0e642e280630ace4a3c38a920b252d4a6639d865f0b354a5e2f781bf07de1ddc94ac73725271bcc37f8c5b252305748b5528f8b8a4a22946c7110e6d4a262f783ef25121ddc8ea913302a60574945cb230cda316a8eac74912c2258c61491d5156e0f143af52898bde1ddc93bc6ff07de49dc899815d18b64a164bc8977232d49de4b08963232e30a2929c6ff24a6151c61e456780c60e643a4837f0ace49dc6214567987e17bc0df85f903c24a242b38413183e4a141078ac902e616ac0aa8beb0f5a1ebc3d888a51142225c3e287bb10ca078c0eb8e0d01c2031c0858517027e293a944c3a307162b249428c1e8acf30fc0df85f90ace307c9428ac902e616ac0f290fd17d54a1638a85ef0b8a1cdc37986ff222e30f4302815d22d617461ef875a8acf30fc0df85f902f643843e288a50f5a159c56485ab17d5159e0df8c3f0bde17e487087c5114a1ee4386817b0f92225c404836f250a1f3443588ab10a621844b4896d0b8a159c30385d1250e1b2c362915521714a161a0833b03b117462fc8c3f0c0e145c2e281e1250e1ad436892850eca30ec10885d10a3215f461c848b0d12025c26645678bde167c3028c3d222e15242b352878a2e1b82942c5170da20be461d85190a3a30e4527809702810e661cc928518ba1dd43368c5ea50b4a149438c610cdb1d2433652878eee0e62942c77907314a0e0b9819aa36b15248da5281812e150c0a0527f818e04f2336c4370ac5159e3ac856707be054c0ec439980c6078461f866d041e0e64108520f8bf2104c870520b8bfe462a1cccc41247e0dfc0318c410b5217bc0df85f90e9217fc8c5920f183e1f141cc870b114a224443086070a2e482c61c80970b86485c396866b099a165493dc6cf0ed1485e3a48be6a41716a4905520f8e92462c93e8c1e8cdb30fc620920f00c60dfc93d8a4f0b5217bc0df87490cda30e491f85f90e92462c60f927d0f8a229443086070a2e147490b8c3aa4fb17e493e466d8b5217e4336807923e6147c4308865114a225c3e28837096615e40f283ff0ac648fa93ed0e124f30ffc2b1520fa41e30fa93ac173075e2faa907cc4100c649ec2d481bf0bf21d241bf9275159205cc1d78beb0f5a22943e281e507fe1dcc9078c42a4eb49d462085a900c606fc3a49279012e06c293cc0970b86150c2f7896912da054c3ad83df0eae1bcc8b58c3d08f6057c0b084f1098e035424952758a7a310493d837f24f20e643b99275183d49ee2ff923ea4f31d247c98c390a3230ec26b84e90eae192c37286e10d921a4293ad18b188547762a3815d24e91ede24791dc80c7018c2fd87b70b7a478293bc43723a91ede03187b70bf649cc93b820b0a72183a93bc0630f6e2e7c9398aa7172e0dfc1d59276909b21ac42652778b6217ec5f185451732182c03d85b31736151c2f8815703421ebc450884924eb1bdc2ac52738bf616fc8f047a9904e1ea23dbd2210f6d49c60d091e50f4948862de9208a35305540d0483f914a20fa3dbc7b706fe0e743db87490ba610d4910820124e20dfc18691a8a4e3295c2fd920f0eea29628d4cbe3235148862fd90ed0b0e18328d4c37f014a37bc03a8079159537ce01d80de8f6f17ec1bf87b7188244840fe8ac9074617ec3db8c41224207f4564837f0402293c03a87491be61d5a0d0c1a10ae6065a6f9c6f30dfe30f40aa85470be2) (ReplayFast.packedGroup 6 0x20e42a0806306fe1eec3448be30f8a0e744258c5f15a230cc1f181c5032e309438a87330dfe49b462b85a52539065e2028be302ea228c52a830d00ea116c945882118ae225c59187b102a6065a451c6891011214631891550e1e1cca425c39d0d1217bc67f81c507ca1ddc56a85ab10a230a4200884a90a31c54949873290971a240ba880914b20c3403a880f88b649ac0cf48098a861b923e2c7bb17c620e4344854100c60dfc8e188090f8a212c62f83e3184a1014936870d222e0c74407880d1142229440f88070ff6116c1b6825706ad20261ce837e8f8b1a2467f83e50bde470c3bb8c291012100489991c517421f048d287c508b60c3452c480982a605745918c5a8f8b05fc0fc88508f7720e42a0806306fe1f141ce8809215a228c2a0883906fe1eec3da860123c11eee20283e5038a0e746248ad100f64a2c62b86ff1646054c0d087af0f62228444b87bb1042075422d80c7061a29543ab853d052d42b62a088390f8a0dfc031839d1096202667f85ef0eee313456a92a700f62c8c0a992628f8b15041bf839d06fe018c2a088390f8a2024451d20918bd20261bf80630a8220e43e2884b114648241f281c5189242b440447cd8f9a469422d50ad8e2a1cdc37f926d18ae168494e4809973a10143a085f70886309438685c702f61f1c3e487cd1142225c435880f101222ac1df83710eca0a3c11d86b505f9228e2a0837f00c620e43e2884b080a0f942e9897b12fa212452a830d08b62074452880d222e309421d90ac9097482461947c5873a33fc45185ef0be6212c3bb8c4d1742169c92f92870c0e218445287c521de30a438a9296a4bf169c4c389890bde17cc36286d10d9631548aa85190c0e218445287c521de477c61450ad87fa42b2451c3e5038a17bc2028401189a30a42d387152529212e45183e50bde1ddc4c48987109617cc18691f3234e116a67fc777186d20e62a0806306fe20e42c0858519fe496e3a1927aa1c3448422d4cff99fe16ec8ea47c3904e1f0a67fd25b24be438467f85b325424a9c3ba8ad318964a9462c52a795aa313462d92a580f64a2e2f8815724c706848df91c4a4b716fc8ea523987be1d6241cc54100c60dfc41c925b24c648e45f18c3307c6071494583ab18b94a2e5f18c33173a100c2fc87430bfe1b3c3b4871d184a4a942e38a5525161f1291cc7430bfe17cc3bc8c35173e07141f28403254e0e4491c8c26a54f2e7c3a185630d9e10f461385c7254a1f1452b928b914a0c3494552a58a861b82945c81d08b5498e2a08839242a496a2b3c6d10acd496e5f191d5a3aa496c62e51d58ef2498a41cd1d50bfe478441c52798e8649e27bbc743222920e68ea87430bfe018c2a08839186648545ce86cf0ed21c1c38e8c251eee49d60bd92618f92494e44b880921d548563a1917aa3ab018c2a088390a82482467f50e1986a1dd461b4cffa4c6317241cd25f0e8620e43bc8c4a90731de441c81c5222a1c742f785f3184e10048bd8b9f21c21f14452886123e633fc9308a56a2f717fc36791d4a22b17fc93d4cff8b4e17bc2f987790c0e146462948a38eee3132425ca59109314f43d948398ef230d22a0c5411072488461f483986fe018c2a08839159230ac0e2884b188617fc3a187110ed21b3461d88a30b6e170461e8c390a322122451c71112da25a467f484b959216ac0e288a3183e212c2db85c1187a30e42a381571092145c28c8c3b09ae13a42768473018e4452424c1570a8e16ac2f785f31c1a218c45087bb109207642ac83df248d212e38a85ab0bde49341d181550f761ef445088970f5e212c0d0925300f61ccc3448c3891471d0456485ab0bde17cc20783970e1a05d45f587ad0f62229444b88a310ca1d94706916b8d6a4a1a8acc5f10b4245aa680d17b101d20e62a085c512d225b46808839241230fa680c5c522b133fe8cb8736907317bc2a085c500c630ac0e28c4319fe293c41c8b97242a30e43448543012e13342ca83e91a021ccc37986ff187a167c8b552158bde17140e285a72362307c38a87370de61bfc61e83e91a0245aa8d8c4110e8207148d8920e99ff17bc2e28c2b038a33fc61c868907d234040ec87b9114a203488b8c1f23871c5439d51178e82103c9014d0182a605745918c3c99ff147c1fe91170ebd214604b90fa907314f44b4896d0f6707e4304c17f0c0203c40a081ef010e023c0e484ce8a830dfc0318c41242a49d461f85fb15920ebc2d88be3187201ec9458c430e8615045cb8ded241a307c52780a50e1605d46808cff17d6371c3d687b3114a223442888390afa470c932848b0c1630ec2c286cd0c114a2e1bf80631882485493a8c3f185607142fb874115920dfc5f18c3900f60ebc2d885390bf6182c2d98c3d0a8e17c40ab81a10f5a1ebc45288a110aa1eec42485d903ae155c26880c708e613aa906c5fb0402483293acac9075e16c461581c50ee6310c9528b9724ea1eb445287c525154a963a185ef1bda307c0ba8beb0f5e22843dd924ca54704d427452159882018c90a9273187d1e9603c87a4a42b1dcc90a8c42a5171d0c2ff927d183e48e638e9238a4c317fc36687690b2a03d48fd52158e8647726f6c601087e37b28eec3fd0eb54756220876c8acf18042b3510581b200922b3c10122090e662a3855680c7018c0f0839923ba159c8c5c5bd0f69)))) (q (q (ReplayFast.packedGroup 6 0x44b489b9110a4ff2b240378c41074e2fae93f8c3d0a922b2459b8c3f02e2218c89b8861107e17bc1078beb0af205d460f87990c0207343a4924f0bd6038407984d109fe30ea5f5cac9166e30fc0b8886523ca01bc62085b117d549fe5648b37187e05c4431867700de499c6205235a2ea0662095c12b012222228fdc243060547ce8d98c3ca37b090c1c2515f8492457a8d9c5b30c153ade393855898571a8c1544967809a193c8a743658e861da2039c27f070501be0398c2b00e604bc0378b371592180c2f785ab02e2083c4318865226e47941b2896703310d960aa8ac882e317bc959407386ca16dc0398b3706ca05c40378ac90c0616ac959820f10c6219489b91e512d60664078896692d72b240aa8b3680df01bc4b58c2b8a7630fa4b3cac902ea259c60f496b966e0d940379289159216ac2f792b310ca479443191370c06083c0978967183e05d48d94967a49e1e669268c2a80df2cdc1b2817100d215045648799187216bc03741718b6e17bc039406f86ca16dc03780738c1630fa037cac90a820d940348799187201cc0378b3702aa04144b589670c06083c8de819302ea05c460f80f1249e3adc61581c510fa02ac3c2c785019946f659b8603041e2b24959886523ca218c89b81552367066c1c6924d183e30ac8d1c0f1249d442e26b850e9b671bfc39a479988f61e621b2cdb3026e0d9459b8ac9187a055c2f885a50a8214ec29b8527187e30e461d92b3091a219441091e50966066433581750516090c60f4db39b66442a894c24306f936ce1b28b37159230f40ab85f10b4a1504959886310ca19dc41091e50ab20664379857902ea307c6d98c39224b4a9c259511f8b821a3c26585950e7144460f181d701c249fa1b2c53d06ca442e61f90e58b7a182a1b2c069166e2b2461e81570be216942a385410be6180c959820f10c2218c432867723ca0e6423987991872128487280c701b2049c43e81c51856493c60f81750a66481c1b2870d188610e487881651e6d43960348603041e03c409e47998d1e13223c2c7850f31379624784c48a83150459b48b3872e4a5a458c03d00821592452c0610b35228624291c8913f061c012489d8cf2442a44bc5f5253922562dc92348f4b146c3d2488f8be24a42446c5f92379222e2f891b29113180488f487d8be6444243cc5f9234521be1c490e48f6f14ac3db486b8bfa47ea42fc5f323e508b6321822c904f086c6f2447584c2449214ac2692251079e2fc81e6847b086c11e42418436090211fc21b047d087610e829488d311a423a447988d211e22adc5470ab513fe2fa84fe8ab3151c2ac45558a8e15522aec5470ab907ae2fc81ea83c717e40f141e98bf207a23b2c5f70ec914162fa85048a0717d428144fd8bea13f2280c5f50a01205641388149007209c401483d90d620f23e0c86b0f811e1644787849057227c41547d3913e1f4a42ec89f10f91fc644687f08f4f22343d3457d912e15f240dc89711291ffe44b87fe8f1722843c547fd91421ff23d5c8a50f5505164528144901b229440644d59036135242dc81b1165216640d888a90af206c43c4831903620c23cfc85f0f3d1e4642f879090ab222445848179112205a30cc89d0c311e7644e879c8c3321bc30c45d990ba1762429c8590bb120f642d85d88f5721542ec478b90ae17622bec8530af9135641e84d4828b1eac0a240078f16001a3c2c785000d4ad60bd81e58bf20792959c5ab0c0f17cc30352b180360caa8e6c5b523994abe0bf81f08b8f17e42e351638bfe458a8e1c5c52385159e2958566a55b1d0c2b152ab841248da8e3c227238d18362ff860c9c270874709512b8c9a44aa8a0c2272281137e2fe84de846f088411b448988da1222378c54d0de143d611290f482a3153c0a84235844208d2118c2210461094e11182528c1f17ec307460b8bf6182a2b5c5490ad515962a485648ad315242b4450f8bfa143a308c5fb0c21126623784988553089415445118bfa1442286c5fd0a19144e2fe85128a2b17f428a47718bfe1dc23b4c5ff0ed11db62ff876c9bb301446ec432b844e0caa196c22706590ca61138328864b089c1924327844e0c9a86cc22721b14aa60c190fa83eb18040fa41ef8c0207ba876c60121d907c630081f083e718040f9476b8bfe1daa3b7c5ff0edd493e218924ea3a71c5c8e940c3844a030a878c60121e14a9e3358734a54b1cdc39a92570e1e442a0fbc60103ed4a861ff8838892312442cd529d83c6175427f529782ea38362d585f3033e479c706529589ae13b28ebc17323ad4a4e1aa8dba890315243818480a2c71c6c8b1527b8e061bec8c6526d8e8637b2935c65d0d21498e2fe848f0b35497e91287c6a4b71c440535235836a06e40af9232a207180488151e18976166a8d2c43103160e02416c6af0c6718cc41651158de61cd2889c183036d2e0e2ff874f170542b691a872c81cf039c07580249c2f05fc9004cffa3820682591c1fd2321212e2fd81fd1c2d20e62fc817303c920de2f8815723891f1628c92768f63054c0da41978e8e1d1431840638a82018c1bf8839032e16042c285c50b6e16f42e087c524b61ec2410c897106d155e2a38157238a444c2ab47c5989230cc62b8ad10f7701ec1d4928a8f631ec41d4877715a91ec667f8777254d065e41c819707c71d0c3889114832f) (q (ReplayFast.packedGroup 6 0x2cd43798950a6ab1bcc70c53538e8646bc22e875aa6a310941fb845e8e9b1dac3b7928d0e761d343a5865b0c8a18c29a7c045229d4d361218286a69701a41424245848a0a129a4d12d25f14d16121828a949f038c5278500a66b1a3c39d52fb81c6078a97cc1c725f149f650c81ff1625310e0ba8173149607fc5c94c4198822b3c2d58c56988316942cf8ad092d31c2c1c7872c80df01bc9398968908b1da43b586b507fe21142814c3f837e483a61cc1bf03c9307e24c859a908b21143e781e6972f4bec0f14b37a25a079a4b6c7430b72473c93d8c3b0ed125a661c8c3f00de25a44b68b370bde4cfc620877318861d0c9a28153266a49ec3b4876d0e3a1d6c60f83df07fa10e45cb81bf2636386c93e5335a66a30fa9a3c68d05194d1661f896d12d201bc61c933f18821dcc62187430b7215948e7864b24f61da43b691b70eb60ff41e3934389b21aa29a0c4db09dd4cfe37f9332a67b02cc06f47718e9e1dc299dc5950999123e247850ca673440c44a53378306446a98dc1bf03b130f629e86e4987716640da4c39a63630fc61c8c3d0bda167c59b9335266e218c30385170a3230ec26b8d0709da011c3258488a66f1bcc2f6859f0cee05742ac533580de25a44b687570e86310c3b98c4126671714952533181c6079a997c5c5265b1a2c39d532b83ee03de07b80fd00494406975875c9a0f149488046198c32341a994d1730c0d4c9e04a81b0a64b1d0c991c7110ed14c8604a81b8a63f0c84378400789aa001a98ec6870c614c6e59b806326331a3498bc5350dc94c5604d911aa627164439f85eaa62316640dc48679086219a987c17f03714c2e9858558a61b0e64985c6772613218c30352fb8af213fa944c5170c0d48fe1ef81de9a3b10340e392b495931c3c1934a4f8baa078a36ac47307311b4e36a86d322a901be68e806f12d714e4307454180be0a1a037c06f149e30fc91f8c3d0a82147c97d85b5187115062a08c41166e30fc56485ab00de293c0b88865104247944b59309187201dc0cc81a10af24a22984c06f247e30f4967c5b50a6a380c23d92ce8a8348fc61e85411b671a2c6d9523f987e01bc527923f0a2e147c28e8c3918764c1e88484d709da13a405992e988fe037a91fd2e918822cdc564817110ca479497f8c1f247e4c163a193038e3a10f43b552e9966e2b240ab85ef0a821a2c974886502e24c0628b86e4a5ff05d41cd8532a5fb10fc0f852fb80de293c2a085170a3e147461c8c3b0d1a11ec6f252f9882220e297bc17301c60664962d1e525894bd62cc81f0a5e71a2c39a52f1891a038c97892c4a46b48d42ac52f1904212ca977c82109614bb62dd921a9a3b01bc68e853904294bae2f284eea5d32b242d29179222a156275bceb703414b9e02d809ea5cb05cc0718896a5c710e496e52e1813e4b7e00a8162a5bb1d3c3b552d78ed61da41ff86b503d21404961c8430f9538660ac91769bb3065c2f54d1d80de4b0c68e860b0b0a46cc61e8ac9149e2f8c61c807721ca31042a0825525ae2cdc2f8815725b2307c6ec8e1925b7010401d84f09c3301bc2a0809f0876457a6eccdd91b7e386431f86b310fe44ec86b802702d94b662d8817507364ae48bb87af0de619dc3ab83990bca11cc27452d780de082a96ac5e509da13a4969c04709113476305858317c630e4527851b1876135c68e84ed25a313a4059804701bd48e691c81d8a59f13a427884db259b010c06f51bd887646f2965c4dd0d861432964c1cd03ed4b1e01e809ea30f006c0b14555896a461c2aa52c58f92210444b52c380de0852960d1b70ed14af60cb875aa57705d41c6819e89d7136c27552b982ea0e6c0cf527f891a13fa44fc4d90bd506360c6889e80df49fc03785170c1e49fc03785170a822b244b4896d04022e5c59b81bf21ca31042d886e50c161a1433e85b3032e30f43ad875702ae0f7c379928ea56f160c305527fa4fe310461f806f0a2e2b2495b8c390a3230ec26b92bb166e4af4276812525714afe0b981bf03c54af62f781430282031c07080f3172e05cc0df81e30f8e44dc0aa81d6a57701bc61f92b71872146461d84d724fe310428b820f01e64ae628886cd247d4ade2a0806f0a2e1a34372529790c244b40f1527f80de145c2a091258d161b927d0ce1b03c53b462d9921a82770614012406f8a7a01bc3078ac924fe04ec1d38c40827701bc93f813b187a449476885b70dfe47247d0804b02c60cd40a58f88a24b2b2493f83a702a604ec61e9251188104ee61f8ac90b564a5c09d927f0bda181c43186771d6d04ee61f8c4102764a5c2f68ac90b5601bc2a08dc90c0e0264431886518721e6633b882123ca064e2ac81990de615e4892413ba52e30fc2f68ac90b5649fc03780690326181c4308863225a44dc59b813b172e0e345648c1f23221e6209dc1bf10fa078c06380e102754a9e26b850ca53b16f4308529782b22b22187c30f21ad4a462ea84fea4ff01bc7c951f3830a0542888d18709612fae89d90d680df2b240378c41074e44442a28beaa2232b240378c41074e49fc59b911100de31048f98201172e2b240b985b1033e1ebc33b9266a4ff2b240378c41187e0e9c93f52898e5612ca93fcac9166e05c443291e52352444659b806f188249fc1008b9723e62b240b980690be2055c88883a70a6544460df87ad0f5e) (ReplayFast.packedGroup 6 0x295c61a81c50e82493444587b90f7a44dc19a880d0f56479443181450782066430380b10d3a01c4035851d000d13d606684f50ef61d7c37992a10f2b1dcc5cf477b87be0fdc3bd83a7173d1dee0ab85f1111a1dcc2088c3489eb055c2f885330ee61eb43d78b9f225a44dc0df931b10720f7c9af40cd8e2a467c066816f02e61dec27a81ff084a0e041d1837f0d16117c8af873507ee45041eb800d013e0a3227ac20d074613d23bdc71502ae17c43bd81ff084a0e0418d87950de61564427880306b20f7c22f4795884a1c548cf81570be21cd4345935108be0dfc1ef879d0f3201d43ca8c2c8f3b2944526807b0f2b071467f477b82ae17c43bd86f30ab2213c3e1924d26fe2e523bdc92f125a47e2066c71502ae17c4066877b084a062c1c083a306fe1a2c22f873507ee1bcc1eb923500d20a323bdc0cd0e2a467c0ab85f1041a03e437992a1246a2e6403d84f586fe04563458c3c81f31cd434583a306fd033638a919f02ae17c429987af23ca44dc4328607019a07fc212935108be0f7c0ec81c526b22932066c5330f5e44dc0ab85f101f20f7c1fb93548157055c2f880ab184a05d4066938f18b903360ba838d12f625f40ab85f122ee1bcc8fc40ab80de02ac08a80cd093b055c2f8853301f21dcc3d783df07ee44dc0ec81c518690e5e3b98a56822b05d43b98c2681f3055c2f8924722ed03363b993888157055c2f880ab03fe03340ba8c4312c2258c3cc80f918421bcc37e919f0ab21c4c42781970f8649349bd8c1c819b055c2f880cd0f3203e43798559246a19dc03a886306fe181c345930081f31cd434486790d0225c44b791f6819b055c2f88a4b019a1bcc1c69176819b230445f91f88157055c2f8820d020a310c05586f3254245dc1c68b9281571cd434586790d020dfc0558397019902ae0ab85f10a8e14cc3d687af23ca19dc43283990c0e02ac066c96112c647da055d12d0bee1c3461f9207093a228c5cc40338326055c62085f100de0334019922f18be318405581ff14b21bdc2ac867710c6181c42f85170a3a313462a84d72212341c27680f925d102ae5d080598dee4a82019c1570be200cc6128c5d02ea4e3a019c03300b205d490a8c2880b317c40ab80590156156491a884f0cee0d4c3e188632702181c2168115247e117a055c6f30f1e4e6202cc1ff1886295c9c292128067055c2f8820d020a310c0198b9f271e2e4a019d2a100661bdc61340338be21dec30392a10de61e3c0df85f302ae17c42a3938118c21eb43d780330e1644b490391370f2a078c02c84f503ae1e7405580e48f1f1d0c3ab477b837e21849c1912d26c1033603781931882055c2f8872317be03349178715233e31343cc8a5903fe4e8c0b992a10ef61bcc45787350f1e1a2c01993a097bf25f44bd937918bd033603781931882055c2f880cd03fe4b0c52c8c290f3205d462686890e6a4d5c5ef40cd80de064c620872302ae08340828c4327464a843bd86f3115e1cd43c7868b0d120dfc01981990a6601ec1cb8c20806706fc2f887ad0f5e44b489b867703c6075c1cc80ab006603329d1cba1125a24bc9bc53a1a7420dfa3ccc07710be147c3cc53a180f606629cfc5c10d121312950c1bf02ae17c42ac888b108e0f7c89692a108bd4e7629e813ca7371d0c9bd53958b4a055c0b9939b23321bcc4a89397186a2f8c97c8c4b272a1f229cdc1bf0b4a295c9cb86f311160fa41ef936714994e6637b8c60a72f16f48ef519982e606fc2d281570be248d42ac8847109e44b43e1919903c54e568f2894ea7271eac3dc5391885646b29c7c39b24254e1e0ab85f1270a4e1c52c917724731ebc3a186f3226e48e28b6c1e522da15629c6c20914ae4d4c52c538b808a037a9c4c38d184d4e1e52592ff14ad4e0e43291e510c644dc0ab85f107be0fdc0ec81c527054e16525839b14ad4e0e61a92ff18394e0663092ff18514d5e1c68c28a6ab4c6c0ec81c517294b0e21691ae8917040428a419380de064c104820314322c4c5498b3d0a8e16945f18b3924422d049618b33245e2d0c384848b26fa2cd2245c5a50a8e05cc2fc874125f210443e491530afa22ac245848d0eca2cec35a92d38a5a4a9a961cbe3167201dc0b985f90e164d5c95c866b0f5a481c2468b3b0a5a1b44371527da586140a0c9c06f167e4d549178b4303261dcc5a04193a6aa2cfc59e85ed1526310438a919f16724b4c93e851f00ee217c43188650cee20848f2815903254b4e9aa922f16862a4c59e8b3f26fe2cd43a08715233e17cc2f68547188207840e392f9041a1f1c896878b10c213449ae8517187a13a4276868125a54dfe1fb93678836117a9aacb3f167a2a4c620936716824d545898773242a2d0a9aacb331526310459e8b3f26ce2d041cd81750bda4d5459a815923b14d561fb93550ebd4d9e5998175121624249bc8b430e1a4df459a840f26cd4df63a4937b87ee1d6a9bcd197235e11743af53778a4a1b829b7d36f15a94dd6211845ea32706648c9819f06660ef23ccc8630f3221929b9c15926e30e340cd536f8ee62b4a9b6c77318b14dae3b98c36a6d32d043b98b42a6cf05641c6831d03360dbc9b2c8050f594d8e36885250a21127e24f872ca6c307949afc3ff08bd4d762f68606a6b71b342865359985a147c619535787361c2c95c87ad110e44b444c8d1d0e5a))) (q (ReplayFast.packedGroup 6 0x4eee5ad831d16994ee63cc93b2a76f3e441988f4ea6ab4d545d64807838e426c2068806a76b05d49d9c5ab256d4ebe9d793b320ca0ab47f053b385660ae47e053b1803605aa9d7d043205e0b147d953ad8bde055467f53aba1be1e1c06f53a9a7524eac7f2834d1dc14eae1a583491e454ea684c8f1706aa3f52852d3a9214a1c9c84953a98e561c9484c4e779ce61cac73b53a5a74a39141568e64a74f168c91d53a5856e0ac47e050ad8dee42b29d1c04302d5201e40392250771077e61980cb14d507560ea85cd03bd4e863818756a73314049cac5c90c0d4e3e37285090db94e36024856aa71301240268564a70f49ec37045cf8f96210c3e485f901c612342be85cf09fd4e162d8819aa6f747249bd91cea7070c9c37786ed0ed54e068e791c902964dee02581628a27144c28885970bce07da701c5b51c051e1e02180470ac9039e9ab80e6899f0aa4061878681cf039c0f9d35703ea07cc0c484ce81db03a40768024a6f302440448024a6e31dac90fd21f0ed915b628f856c8dc714ac36686e2a6db17942745367839a07ca9b0c4e90bca1d5a077c49701de143a9afc2c51f7145de32286e495ff18a4382409981322bfa7c2cf8522ee0cf419c8f4c9f0b3b247c2834f1e914d6692f83bca6af07240c281f0a6ab0c745db53518a86050a8f9c1c923e54bde14c82e2a5d30fcc76652d9a4ce05741f4831d0f294b5616182d11e212fae18c863f17d61fda95cc77319554ade0aa85ef17c32f8492652a18ee6321a8ddd09b237634723ccc1750f3104ee0c4813aa4fb055c2d281bf1e3148a618e840d2452426a934c70b0e122d3a922c429247f03c40fa5235a43616142c391daa44f1b3c36e50ad8b4642b42ac4bdd8be205d45ee5213837e20e28e8c5b100ee4ae284dc17b213546ee8a9880aa33349f40f551779d9a0cdc760509b881a43a278cc17b23764ad2260c48d0981310e2ac87958f2a0d6257fc68d0a86132215acaff18860ad481982cd1cad310e15682c30582397215ac2b5056e39a257fcaff1f8a390c15d8fb095ff2bfc72082c71f6d2f7e15682c50582414a5ccc2b50572420257fc2b1055e3922565c04914a719348a744a38bda491224fc41123ad06762a3849f108e213c33b920706a6224c0ce84a30e5929463b98ab0912305cc8dd88388adb01dc706449f8a8e15b42ad8891033a1eb41a992071136127a448c4a10956481c448872c898301dc97b44b7898212dc2cd4a4b8cbe19742cd4a2d8bda1562503c59f0b4a168457f49838c8a1d7a4bfc31d14c122be07981ee909b05d40cd48018e121c2c643479d8e121c2c645479982e62eb21edc41d05320f6a3cac84d10011dee78c855321350dbe0ba8193863a103c3869117244e0dba055c5ef037e4c6c16381d6806701bc0c98033159e02ac104820314a62e6c0df817317c6311c2d7807702aa06643d6912d03c603840718c4f0a5a1b4495b851281572b3c6208c5701562e6c0ff8a530ef648bc62d936d0bde1c548cf8c4710be218c89b924d26a230c23bdc1ff0bde308c0ba877b18b201648f2877310ca316c3038743085a49a4366876c8ef7308c0ba897712f24de462d80590f5a203488b869da6fa30c2055cc5718822b3c0558c23245e316c2f7815526fe30c420883e9111902ae0558c5907361a743b98c5a8d3b05548ec866d186102ae0b9897712f24de462d8c3f0f92479402cc15526e100ce0c9806f0066080c02c8aa7037e2f8c56585a124422b4c37b888f07be0fa4055407197c614e496a875a80b301bc01982030412064c2f881570b4a2f8c038922100b22e7c5168b9900ee1bdc2ac884f06a60e9c0d040cd8d6a1b7202cd2210b4a033402c939489eb05cc97c87c90e4e479429940cda45e296463086f7233101c65f18157040608242f880cd244201c45c98b9f145a2e6403b853925b101c60b980710de6254427a87270a661eb489692f9187e307227ac1570be2309c20991d1111903360ab8203041217c406684f517422e4c5cf874302ea0e6c5f3917689eb055c2f881bf02e64e1c8cc86f312a21bdc6138c61186a1d0c206875907be2232066c2030e4616f49d1938d23321bcc92b8735251a1a044c3898923ed01c60ab85f10b4a1564423912d233230fc5254033832601bc620803311c2238c03883df07ee2b1c0e2888f0de61bdc8fc8ad280e331045688071158a48bc56a85f10ebe1bcc06681ff140e05742ac867710c6217c3b98acb23422b4a066c75f0de631040388ac5154e06fc44783e926ce2b1a038c5f100e22b5406683df07ee2b1c0e2911702ba12760ec81678f82204a066c07115aa1d7c37985f102ba1564423880d222e02ae8ca8ac680e3238c470937915a648141ef83f7158e071491d406ba2e64d72019cc41032601bc01980ab00d60334379807107be0fdc44581c51865033603580cd18ba055c05886f7074e3cba038c07100d6033462e8c4100b22e72066c157188217c406686f30ab2213c3e1924d26fe30ca066c97b12fa47e2035cc41019a059c035416d80ea0e8c0d0416787ee1dcc2fb81570be2151c61a81c50e8249343dc87bd226e1eac8bc886309a205161cc860708e6145c27440b182da00340b3406b80d601c6212845e80d701ac0b980cd0f2901ae06684f503fe109424e845f07be0fdc3b985f702ae17c42a3897f1306) (q (ReplayFast.packedGroup 6 0x152c2cd5009a012422416282ad20b5422684582b92071416684490d505664162a64c61d0c461a420a8c17d02a1531e2bf858d036930ee2c28c3aa98b02b43268756a98738bc71082c51c495306113822307054c6e201931aa97f016c01d80a0810b247448f80248107243c48680248003020c000808489bf03ec26f4931926224cc01254bd830202340d95367886a4d9a876c43521d952ee3a193a126e1507e2028401169d18460c5843b03e914be29786110b06161c28785e703dd4c6e2008405175d201e18e8806a453071c914405982ea0162985c409283d2e662f6930a87eb0ab45cc43db87ea0f6a97ec5ef2635135623584d488a717fc22943bb8c960eea922c1ff24891ede0c592fc845b17fc3db4219843208b289cc227227152e60ac85ab0bda1564423912d10714c362cf85ed2619107e0bf841ea96f16cc2b253df8b7e4f7a91ac203246912062da8480a6a74d4c89154b5840e3b4220fc1fb083d13f628c848d09f9525e0e68601292d52ce0e681eea96307e40bf81b9220648ca229c54b08de1714388859a8893114c22384491ee552be2d991c8a95b06942cd548fa7523cbc1988eee9bcf17a43ad447591fa1dcc48042698a86523a12dc26904b611d47d6826d1bcd132e236846f0b86132aa55c68b051552a61fd84669c1b01d470654a78d1a1b72a52c011003e037ca51c53d29214d269a48846a94305ec4ce549f86625276a4d904b058a40c2a4dc2ad057241caa4cc7c303b9439e2e1846d08de1a34873516d8be245b2a3fc71d28fd525e3a485eaa663104499854958a4a5242a49c517292311b423884e8a91f11b423780970b86131aa46d48d0ef21ddc4ff548d93a6522e3b989d6a91311b423884eea6b7399c74082b31cb537d6238846f26b5096e1348df51f9a096c80a539f88da11bc9cf54878bda4f149ae54858b6e1592a41c5850ac952062e2854b08de1c54a3fc1830b3551f60bf9188a8f70fa40e281d8a21f05c4887924ca8f305640aa891e8ef70d1c19a877a80d701ac0f2516d82ba06fc8b6547587de51d2a3bc46d0a1951d60ae85f1226551ce2e2928ca8e310f48d7546f87ee1074230546d88564ab2a35c3ad270937962958de4a8d3090c21783848777158424443b98776175c1dc531d8cfe4c72445c5a511151a7e32d869f0c61519e20984111839512e0d4944aa8cb1b2c3628630a8c7275c4e7877313a551861218382a8bf3334664877319955176537840d14c9516e64c8c950ee6325a14ac6a90c61086e10d8294a8b30894154862b004936863bb89e69ae72c3c3bb8b0a846b192402282349a8717ec2c986010b0250f40da4d41888a350269bcd331a860b1469b4d1b9aae163c2c885930b02368468d4d159ae6345415c8d1e9ae70adc1688d72a8af34446a382bf1ab951566be82cb1b31514e3bb8c16a8a3071c41c544d8c925132a27c1a9041d5136141803f046950d614094349b430b446d0544b8bf61804098820ca8932d245ab840f16f5340e332825299fb340ca248d4b04e233f2a24c27704d633e2681cd7d1aa609b4681544789860282a22c77318d5510e5148773144951062ee85db0d8a1aa2a1fcb6516ce1dcc5b4543d842204c40db543b8cc2094aa1cc0e31a4150a62ff8601285250e4a0f941da83a2f0aa1cd4290bfe18045d28c77286f104463154358cc250ce02f8252a8631a5c10e542f8d2a1abaa13c5dd0eb53506a138d40a85b169c65c54298c0250a4a15c40b081210145d154298bfe1804a148c6f08062ebaa14c5ff0c0210042038bb8a84f17ec3008210a84b2cb43bb8b30a84710446065421880a2e42a0fc413081e2ec2a0ac055282950762068c98a83702bc10e540d8bfa180405981252819506602b9414a82f015c12054158cb20902a09c0570cae0902a08c1bf0bde075a9aec59f26b9503e3bb8b8c90af215c3f2540d80b6040a85ec5c50e750db67fa90bd04de41da1b5c36d0af60daaa05c02d21ad502601890d6a80f45a412054058c26185c357540390621e4aa00d4011e2e0d3c7ea540186720cdc771436f871a0dba9ffc48d0a3213fa9fec101249d4fee2cc93f98ed20bd43b550918dd20ca2774cee91e523fb419e90909e3b0d241998fc09dd33ba478e83491fb93ba619883331dd14fde9fb834906663f829fbcff1067a4252286c5b70dfe472224ac6c9092a14329fac4d70a4a4fce24284e8a7e312fc3238041091102ee0a480bb004945ce2b785790c0e45cc0f253ef8b72023c0b081b2a7db39a47e282d121014fae007801d01bd377e325875e84d309a4137826304f63732134c26904ea09746ef426984d2373a9f4c03d0145487e8d68743243d4f9e1da8fb0a18b4f9c862900105923fda862c2c1058a43129f3cfc7210a0b3c83c530b8b3e4c2a9f2c72b1cf91ea63d4886c80d7167c03553e387d2223a9f0c961063a2592291c5230c154f7e103921aa7831bdc9e053dd808a08c2615c0b718554f6e5ad80cb14d94f6635187e6a7af042408b93d5a652078a9e9c2c51f694f461599094a79f437c96653cda10e0ed483453cba0ba41b41da9030a7930e9c2d881552506032c9e3c7af226e07529e2d10f03b54ade2d483a702e64ada9e1d13726114f06933815d109e200c1ae50099f7e40241598fd2a77f394c80482cb1fa54ef606186a321ea17aa134c2691f45) (ReplayFast.packedGroup 6 0x57b616782d1058a39a2724d5ed1c92390c16993ec9c930b2472455ed9f9e393c1638ffaabd757ac137826b1f2957ae7be82731ee557a63348c1eabcf11141d090e2abcb1c341b855e3a8ca1b72af0c15511194bde1fc92f6972f20fc8968b968aeb15d427c878a8a5f03cc29745978b2e07baaefc51d2b764c6c0f4c86103d15776006800b07960b5c15486290655576e255846892a31bfc4a853e3838a4f8a94ec54525395766388932eabaf055c44855d58ef201baae9c1571119125e0e3840303cd03fe07f8496aba3263cae7c1830e2a5302ae6c38908b5135626a87eeab971a248e155c9a32e1e3aae3c5350d121b6aac2ccdd0eee32e29ccc777192507a60f481e70ae65612527c83f225a293a98dc7cb2732210c2b7850291431c042db88a0a1fb4c6c87e452f840214ba2b1c42b0ac528b62cf8a2c82a3073c0a854df8b52537aa5fc125297d52f62e194bc833b16bc0ce53ab8a924eaa2e7c51b0b9d15562d08554a32701dc8c953918e224e42706c3a31c194cc612194eaa2e710440e380e30a3a4cc48b99394ab8b1ad43b255bf8b4e147c07195beab8716dcae1515f88464d349a2915f007e027aae1c6ff23bd570661a92f918c14b5e203840b190d219e3b583ff01c6147443385730ade4b5c2ea9198ab7f12349ca55bd8d021ce2addc51d252156e61c684a2ab6f0e8c25155b582b22e6244bc51d01c6169c42f848d10c24e5441f8896ab6714746774e4985963922607ca4300ee303aad8c64906e556be123828aab5b0f141c255ab94a654e48a755a9863e0e02ad3d4650dc147fe8ff819e8547153c2a68328818b0a8c062511f80d2447a24bc4d7092d56862cf95a0916701ec45955a58c9613a2a97c6810e694a4641f912d01c607a40f3857925214a9e2fe84d70a4a54bc9535587874e0e3c56c44c98a861324341867b032d0c8634195a484a316a4ac340ed885e090c076828506fa0a2c17d83210c920942ad2c67b0c6145862a59160ab4706a414555a18de628b227ec6b509f9567e5388cb78a3a32da9fad3f50a923762539c51f0a3229caa30c18328c15676310862f0e09566e0459112ab3314d427455978a9a1c120a8c31f02a1565614186e4a8d705cca35559389ae54bc28a559189ae1494276558f8d1a1312a8bc5490bfa135c29284952a2d490e2fe9242ab1b121c2b2558b81c24d8e26b9362949f038c52785790a0512ce03c84b2ab13135c290848ea6e310dc9b85587874e4a0a9cac7cb225a210c430939509fd219e3b4876b0d6a0ffc9cc81e70b9a175430388670a01545e9fa9516ab0b17343034b9781c62e5a9ccc7cb225a210c4309398ab0704d437244a382b2128a36ac6770da947f62c6818123f9474e3a193a124f6474c8c653118b0a4c42ac0c3eb00dd463e217918eaaff055c2ac557d818e0752abdc00f0042058aabcd1e5250555de1d383a5157955d630f832aaae730243b98c0caae308ac55e556f809205aa1ddc04b077555b61688f7eaad71bdc43c556985160a14342914eaacf193c24454f1a9e232caab2c24329fd1b8e28b851916ea135c371556390b21f92a9bc0db2a6d55860248230aabf05ec20381e8aabb170c0b0804eaab70c7c0b5531b88164c6aaacc6cf2aaf14f43705555837e0554448531f8df64c7aaa9c2612829111e223844d1ee95546896916e9f3711247cd554f82b22dea077c0ef0f2d553606381dcaa972da49058b46aa9346fc941510b8a4e442a213c42708c9551e3cd84eeaa8b4d6c15f82cb206143fe0b990ff03c5497e92f83beaa87016c0125541a44a19dc1df85cb0ab154fe2e481daaa7b0254142553b8a7a13c2a9cc4850ad554de26b852709d954d60e39330aa67032c0ed4483891a12ba027c48311621e1c9c4804eaa63054c91e552f8b1217aaa96c3ad11214bbe9778864aa5718c4a94c4d9054a1aa259bcb371039141e283859aaa4f0c6ca92c7ff06b15336a6695238da21b72a90c29905c1547e2d186f7037e05741f7928ea86f104ca1b551d916206da3b8c71d08661dc298ac1832629546e29691b2aa330cd41de45298b7614a2a8bc7530bd554562d991ce892711bc24955138a5a3152090c7a10241544637d86f0aa1f1c743b445298a52182aa86c0e105f5542e205840719153c6638191ce867305cc78c92b5067247aaa84d509192a102c6595509880610446685507808a5362a00d4011fce423419e8f24aa0b19a412955038c4e18bc3909088aa03060c1c254ff870a0df438c832aa6a3025c9a854fd809208daa7dc2cb1cfd53e60a5832aa9ef0b0c74054f59a3a2fdaa79c0c30bd553c68dd8c8aa9df16142c38382a5834b0444c54ed8b0a161c1c0545da8ba10442098a5aa9d70df41c28187065553a60b992faa9cf4fdc7958eeb29cb0cc478f54e38b0217aaa70c24305f5537e2d185ad19b153763798b9890a745e442954db8ffe0d72a6cc64d046d4b064439282845b1b341164497892e1452371c6d101ea1442116c22d0dc6179426e8683258115062a0828ca9af038488454d58d1a4d12a69d22f150d451e2c291468a83150404f54d181c632a257fc61d15fd094615282a304a1533e2c2858728d150ae45881b2a637101c2018c6ea1fb50ac98d8bb89bf7100c0b9945121fa37eaa66cba118aa038c52c54cb9f9e0fd481b50d5855218748a7508988de))))) (q (q (q (ReplayFast.packedGroup 6 0x3d9a1e7c3cf0dde0caa87dd0fb05960afc7b250fb9eda0ac47bf4e379c7238fc1598e36972f025487d47a181c606fc065830b023e1e843d18b97226e54fab1fc0f7111158f61009190a8d3060ca3456198806071cb0c5453a8a6306a99ac5c10e2a4cd29c6c04d271958ee1fd875a8f6f1edc2f48decac730374277461181e21842b1bc215042205fc96456358be2055c20183e51119047603b851b023907ae0bd870d082607aa281c48d0a36140a55bc5c5156d212e21a884aac67055c1cc56318dfe1d5ab17c6ff0b6e4a32b16c71125b958ae0e685eaac5317c4abf562786a6068290dc2032435589621a92c8a72717dc2f88547038a20dc3a09392ac4744b461c5621839a05fc0fc81f0a96705fc0fc94b2ac3f0574516412d82fe07e4881812d246558762cf888e8e9b10ac2e2874cac370b2c7075619873e0564448561581e24d9a931c5c124c5584e0be9188ac1b170426654fd8c9a53f225dc59b097606e2aedc22704460df231bc6372bb51a6e32c869b2c19209e14f9149225e185c41356118482215c33755f5887246baaeac47b09d155e607b82ed26ad546622989d6a9a746dc7bb492f954e2c4c496841b173924b62d99208883724bc496841b00de534c5cf87772b922e82a69d5d5083711140aa85ef0b560644a69957907fe2e7c20d8b95038a49341f487b90f7a20348f28059172648bcae18ba1173602c40198741111e5464765441b888a064420d8951172602c4019838d1d9555e61d395790ee62e82abcd39b245e2e549da8b92a9a711140c894d32aa300cc23254d388be55445cf86ff29a555463b992ad1741534e2db928d23be2e845c9836f07ee2e52a3fc407080631b2a39c33121514d96113822507b94d4e2a6832a83d7173c0f5407f90621e4c03f51fd8bfe51fa452c181114912e615f8fb080c312e40308498a33305f48fe4fb78e2a4cba1facfb717be0fd48194fb79f8a3fec1598fb6a32f16940b981bf02ba5784448834722d90cee19d834706a30d447ea4fd786760cba361c6c3066a0d2c7eb46c39fce0cfc846448f8d86123a8bec48d0a36038c8cc515f8ae655443dc51078be245f270bc1f91c2d2a1e1f785ef22652a161e5832a95071c541c04a75a2b64aa401e816a919f233c53a937d141d29f620995e094bf10ac22f4a438b0a3dda51ac4232be902ee05d81f4941f233c53a8a3514be46842118a0f0e2a060c2e2929b265e288e1c2838122820a84126800d014206da507ca23119e29d48d08a0f016205545418a4314fa02941d18dba9507468438a868b22bd29a61fd845e94bf28d45428a5f1506233c53a93df141e16c421193752af2119252fc8cf14ea1dcca694a35919e29d48838a5f146a29a45428a8727be2a0a543c8cf14ea48443b98a8694d3441c52f8a3502fe233c53a81fb0b8a46240dc803d02d610a49ab4a5f94be29a4206817b038e441c51191bb03ca2a143e39197244a445c543510794be29a44678a75141e0e340ba9107146a288c9d9836f23762a0c54393531509441e52f8a0f14d2288c0ba838d119e29d49d9836f150648d454348d1839a441a467d3651506234446787770ef22a1cae48a84a6cb4d9451a961512d54d969109613150943a6874936500b1457644f8630a20f10d4883474ba2ba1d2c9915197a8e623444679196ab4b16342a785e103ee13a4276804701ed01c629c875b0ebe01c42f295a4aaf3080c51a8a232c221f240aa83a72af1585e3a483f90eb52f860aa839f17c1585622281e124e6082ab09c775242a2a1ab08c20307ee117451a8a69255a4be4543558182aa075295ac3890f9a4ad2a0dc58d0afe06da977c5a7091a146497786069f37035c06e8024947b062c224c1f1147a07da223cf9b0892111c7c74f3186221fdc28594189dcb10741544c0f87ca560214ac54b0a9a17842f1829494fb303c03d807514f9330e32384888fdb1a5ca0d479f894e11a225fc4bf243100e665d851b198500d63cf803500723cc23cfcee5006e3fe2072c0af1c2603943cf87ecac1f1f943f7960d8482001410e560b8bd207dab04c40b111921361c9884ca433191c34844938b5e4862046c5c30926009404684c6ac0f05fc0dc94b1025b04b4b02c1c903dd14de76591c71f0503ae0c081f901d607ba275c0970b8611ec70185372aba131c0af849301aa13aab01c2b921e525fe4bf8a6aac03137428a54bd801200540b594bca933526442755ff8292074aafec22504420b7aaf6c42b08c93e860df8fa128214f560df85a90bde4f529e1c5a90bde4f0c97e47a98f52047aaf5d5eb2bd9500e31b84ab0002500c23451db83f605fc38891da817717140dc81b500b600f405d55fb807e57e63248236abef10a4afac1fb08c957ce993809506e60a12a15c42908c94d262a7854902d542c62dc8161285542768e78fff8dd20c9a5f2d3a117ca1d5a724d26702ba213c352c7c303a90b061608e48809f16d402744f58b4a17c427a93492afd0cde35282a8865f0cbc7f2909d06864262197c32f1ffe0cc4858432f865e0cdc7fa55f1863a0e2c80b497192e21b44ae349718b2a25bc4b8952f25971494965552f8e261c3c31891552a5d1b363669324abdf3f0c7f782631f4d57b67a38f4b04f23d4a9f6c3a3074a2b4a166cee306823fd2160d5ed059a0b041618e88859b57b473782cd27d9) (q (ReplayFast.packedGroup 6 0x19d43b1937f1866491452a8ad12b8631741d38b3f02aa07141f4887119fe06842e487ad0f5e20fc89b92cf03aa38148f88f090a023cb28f8c03d25c138166f78e050a03045c08486d10a023142438c06900ea01dc1bf94d5189119d656884f52b8631741d384251f2207fc52a867500ee4b3c6244675967e2b440aa8f271c0200f40b18015259e4b1a27ac425088a5542230c675184a111427a95c300662b4462b803718be118c619841108c20f7c7ac8b3e89eb2b4401b8c5f03c231749ba83f7245a30cc27a83a7082221c462b4675806e47c433a924b15aa316c0b995c326ea31841fb9369186e0e9c9d9524b8cea00dc3b9924b21f64dd41ef83f726d230d42f784112bc1492e22295c300662b3c2318c31038e4be43e3913726ea0f7c59e85ef2495118621184608ceb11142a8803308c600dc9b790fb26ea11142a880330bda0f7c9b480b10cea06fc0ec8ecb11161ee4393912d2b814dbe22285510066118c9ba83df01624dbc33a95d3145a03e637980f8aba7211c427912d0f864bf45a192f9166903e607c8ecaa6df1544058859f15aa2b1c5498741038e1044883815d27c61ee47658335101a43da8f8c037239a25844b1946718464dbc8f854678b6e1bfc95251f1958a30a4a3384450aa217b40198b3323e2574ab27c41b154d4b661028466984f1bdc1c792d88f2b499c1f4815d0f2900deb2786cf006d19d62a886748da744f410c40378da61de499287430eda0ffca878c27006e19b490a8c35173e071c0bd928700d54a160df85ef0b56055497a838d150e1ebc448806f226e0ffc0ec83df08c100de36992852ca251b401b498182a616e47c181b1069222c48a78f48806f1b4c03787791302261401b94baaca331643bc964ea50b1c449428e1512f225dcae452858dfe4a12b0cc3932c311b4e90a86d2ac3305d493ec837237e14ca369c6d318ba19b498286328da725f44bd93250da646bc1ff8711173a19b470a929b18ae3104568961900de48bc6128b3f071a49f2b27d46d00dd4c861029320ac9b0254108501d8e222e0a341c6830dc9063e00c8023031e4222807d01d04de403ab25c20508c959260f188610ae6181a213c205084d1d2e388874b21791d36388874cac8b116c89a90eeac3330cc5ce961918ad575e0df85a52bad56ae0318b3eaacf1a2498b553f82a605649288c22886f104c38681750e820c7421b536f888a2544019946ea5eb16ac02c4563885a158c05385e925e94dae4c48773130948b69b48b3e9da3454c68e487390e6260223bc77308ee3b4290ec01f0046074c8b051cd9b8630928dcc3e92475469e88b81c507d244be40987c1220d43ee9b78ad0a15b1bcc8dc4f798c4a1a427b2c15d1ec93b465cd8ed11ed53dbe05f875e9ed72e843b98b9c9ed301d467f4f658be242b2497c4450066080c4974b37966e116a7adc5ef02aa07141f48cfe9eb317c4ae94f458b4a5862762c70d02f6101c1f087411d2f0c749164437838e10da71bd36b1869370e6138773185121de62f8ad1184a2cfc1b78c3290e32b4459f85b110e121ce4bd8773130d21c60aa892f106306fc4484793a43a13fa3c6c45b234e4d7233ac15902aa2cf2319cc25173a46ec6194477a37630da21bc339245500de8ea843d088210dc6138b9f186a3ddc0bd870724c245ba000cf65000200dc23b44a58cae099c3194037806e000415986371ef104960228a530ce900de00082b31eca00dc7a3407f80a600bc31e84a70f3e043c03f4037806e00041598f7d00020afc71b82ab1d2d00de2398001057e0acc7b282ab006e126c25584a5024a3d1c0248acb1c7237147bd813301be004c00d809f02d606b48e4467581be006c0b581630ce716e48e4412580020acc7638f650002049423bc2b31e8d0dd61a68f56824b000415996451f020d347b94037806e000415f82b31eca04947a382331c7104960008f6506ea009c01782550c7a0afc15982ab1e8e3714529827d024a3e047ad8f730e52195c339912e86eb000415f82b31eca0aac23b86571e8e38e47ad804504fa294c7b98f81069a0cd49a78ec71ee2187c0a590d906ea05ac0b185b9037111de31e847710e620ac234447784aa18f4338412585563d1c71c8e99007e049201bc00105660af47ba40019ece3d947a282ab000259147b7823100920d3476240019eca3d143c68f690c7a000424d8255055643ec71b804514a63dbc9a786491ed61ca433a8873105600dc762802b1b86026c8e680b0806f00dc23b478d9eca3d1431bc2ab12cd00067b28f45055643ec71b804504620aac7b28f4521f638dc0228a531ede21c46e1825500020dcc324864f1ed63da4255802b105e21dca9f8674805700bc31b400185563d947a290fb1c6e01144388dc31d8a00047b495ab2acd0006015825505563d947a290fb1c6e01143c688310f263d9c0ca800109563dac74bc649269d1e3601582ab1eca3d1487d8e37008a294c7b7863b08ee12ac3c68f6a90e33d947a282ab007e51347b5863521f638dc5298f6f2c92095413e8f591ece195c394866f10e20a7ca0b8e97024b049499e56498556591e01f8230ac231d5486f80de9ecb0b1415c8f648d57195c319c0572c21020631986aa800302040008053020a4cf474b5645855619349a79643a1f638dab20c6572c21215e1e6862c8ce7215c339553f8e52) (ReplayFast.packedGroup 6 0x106c0208a5918b605745cc85010a3a147c4718c54808318cc1cb80b50dfe106c2aa80f90b8a2a4c3bb806f091e25dc46791550d3a1bf437f85ef07d207142c781d903b6054c06384d909de13b42928535189e122462380410b4e06c48b981fb1735163e2f787b9226e2034431911710be308c8d08c46891f18cc1cb86f30eee01bc0ae8b990c66167c1cb86f3016a106c2aa80f90b8a2a4c28b93e326fa259452691550a3a147c26c8c2f091e30b22aad4a52911106e05a86ff0de618cc07c80370aaa163c01180111312106c4bc4555816a1bfc379863301f200dc0078021130e25dc20dc16b0eee106c03783df07ee0814a3e85548b1f02d407c85c50b1e2a4c8aa490982ba2e62439c17f248918160df92fd1c3607922c7c6c52aad155607c86330eee01bc102839702ba28b4423884f101a1f0c97e8b95222e2b145c944998b3e4f8a20dc0f90c661ddc96c806e872f0e5c05a80f90b8a2a4c485890928ce106c8aa8c3d0a7a1364344847789d213b406c8cc2883703e448580b512124cca1cbc0f9016a17144858909254a18cc01b8b430eee01bc9be8397016a03e42e28a93121624248aa8b35259618cc48580b51212519c59e85ed0b3e00dc5a1877700de286407c8b3b22e657dc5894397816a03e42e28a93072e242c48491550dfa065c379863328ce2cf42f68a190b2a16242c790bd233e4cbc3358b3906fe01e42aa847309b21d6c68384ef09320024b0843978836145c1cb441b8c66286428f8b38872f466c05ac63308361dcc5a080f9006e47540378397040a11941ff84770c66106c3b98c35016a145c9b58873187a1b8435a88ab1b86060c88c8c4b0a32314c26b8d0717b6191c06c80d5112a12221cbc63308361dcc05a8517006e0e5c28e851f18a64c1c625441b88ee00dc61b841b245911de01b91d526fa01ba20dc03718c218cc05a860523aa01bc07c83e9038a48ec62d897b040a00dc31980b50c0a31841f481c52476316c07c85b90762106c8e6838f063a11dc7c1817f238e06d24bdc0b5006e18cc9678500883700dc8ea8ac500dd02d601b91d500de18cc07c80b5072e081496c922d07be0fdc4bd8c61186e16a40e28981083646ec9e1923b1b86054c91e8c5a930300dc8ea806f01f218cc05a839725b20fdc4bd8c3718c20814232922d26d621cc0bf9103084a22548e68c2718b51e5637b879492f700dc8ea806f0c6602d41cb922d01f24b641fb8773186a081423283ff0a7a1b8435a88ab0846370a05ac03723aa01bc319936b10e603e4082937d12f61dcc61a922d0bde0fa40e280b518a62604afb8b9e816b17f426b8d070a4a13b424a80c7008e521c06f8c59016a4fd24c0c411020a45cc0f4859f18964b3c62c497b806e2d0c319803718c216a48ea806f26fa30dc2f783e9038a181c91d886110c6316c402913703b225ec07c85b902a6473c381803723aa01bc9be8c3718c247347ff909b063a2e840fd898092f700dc3198c6123aa01bc9be8c3707d216a40e2923b18b603e42dc85ef0c0e218c89b81d902a615942398105259e31344328821030648f40db81fb00d2106c25884b50af219aca6693d491571c343a091171a021d92319cc4926fa25ec62e88ab0c663124afb80f892f7312401b8c5f115630944be897b28ce2cfc62b937d234e30ca624c03712fa25ec07c806f23aa28d4ad54a5583760f7251ad32f0d1654bc36286dc915700dc07c8def167e03e451a8b9d0846060c01b8c5f037e4dd41ef83f708ca30cc1028741082229546288813115643dc1df831b051e2a0c1c0837d18ba1c1c38f87650d6a0c0407081e70f8e44dc8838c57259e312436e82430b0a0dfc1d280791bc23802628c411037e454c0f3953501c24d8c6284def80de47548e1868b2b55378693584bf0e064722620d0211f4e0cfc80b4c1d9f4e0cf480b4ad18dd24362567cf6304e63d0a562c42308c907a607195bf2b7607a2549c7130cf21cea4b1c96320de406c12b8fec92c7258c7e5825f1f55258e12c826b2025238e4b8919e91c346fc0cc45378ffa1eba27acdef1bc2095c6e940f9806e03e403791d509ea310429b8ad118ae2cfc031815725e61bccb1480b1109e0e7c1f793e31d96200c5ee8c33041e0d64612831b0e2a469233ac80521d514de07c806f006e1ddc56a84f518b647545a1806302ae4bcc34586f326022e6227ac03723aa143423684f50eee261ca3344f5806e4754286846d12f6519a07cd37d01f1106e01b8f6b173d03e6222841b006603e401b867510ee43ec91684f50a6d21de28686ff24a21cd470a846d0c8e55ec38991f68ceb03e41af803710ed106e07c835f006e119c1fb887708ce0fdc1ef80f9006e106c56a88e311c243ec5498ac728ce071488b912f159d106e23383f701f200dc20d8b430a6f30dc21bc38d2769106e23380f9071a0fdc2328429086e4a1420d44378b562c4c21b8b3489eb1dcc01b922d06de30d2230c31d0a6d0e5e1cb8a5881f311844b18961006e473427a9467184611140198ac50b5654fc23383f7166602c460e80f927c5118627a84610cea593c5894e058a3e537233ac445084a19d4aa84cff86560e0233ac425006e570c9bf90fb245a21c433a8e3690e307fc23246758bde570c967910f0a021dcc52b851f1895140652c851f189913d62308c25173a062c01b8c5f09ea))) (q (ReplayFast.packedGroup 6 0xe949048cd10b5217bc303886310ca44dc40d872d0de61d7c1ef93c303b6054c29e8bc316d206fc2cc8585042229ec0da8109022643fc57d477d8ec62e5c35a86dd0832112c2c292090efa14f438a871d19a61c9c5e185170cce16642c282111f021914292853517421a4414081b88efb3dcc29e821088971c7438a85990b0a112c227845120d641cc7b9877d07f200dc904820f042204d409b8e67036e0b447e1885b84fe558240cc2d11f851df63be8779103248246104819a4122f5a3becbd9080632d220cc6b50ec61b741bb871d0e321c541bd86670b32088c20c89ff19a6112c227845120d61df46128cb503ee4f2c2f487570c8a18c43d2c29d07f9106635a8763172e1b741bb871d0e2a0dec333859908321df412187a505d207dc2f487570c8a14d434847a588a2113c7b9830127960384611812f0202300c29f8a6f19521e94650477d86ee0dec3be441986ee0dec20c877da49e1d240e682e907b910663b1871d16d2275c0f086b5172e1b7428b87190e2a0dec1af86670b32088c64c81c50486106440c885b0efa16a42f78c2d060207dc2f487570eb6181c32283df10c618c43489137053a150c0ed8037019629ea616c5ef0b521c741218c0d0a2e03c40808a7b198e181c432882124ca14d465f4c298bde443a611c44f08a21de46118cb2984b334c65a844f08a2308e17493ca9843100ca84877919692e866698cbf14f6331c34e8afa973f08ac7e14b9baa9207525cbc6b50dc12e4e1d283a715852cfe9c495f8967747bc8e4846d0c612ce62958cee9627412c1da909495a71ba47ff914129d6008c87c4acd85ae0f2c86a4a5785da117a526c1170631290e1f4920302ba49ba50cce671c8e0ab472d4987845626061848fc292f721dc05849798d161b724bbc38d12eb05547654973804605aa4b8d1790ab125969fb8f2a92c30aa4180494f82fe2e5a497c5cf1a3922fe0809362906b096483848338bce13a2297c175063a45fa258c17f03f243b224ed3b71f0d03e60bf80f103dd02e60bf90ec806f00dc05c80f90eea01bc9ef883481f300dc24e80f917c6313224ec0b901f220cc3ba8b43006e02e407c883309621dd462a852d0c1615fca8d8c5b093a0eb44b088bf14b214bca8f8ba0917f11140c8810500ee082c9458c371077135ca4b483392ca127625880b901f220ec56a88330eea127241dc0b901f200dc2df93df0c1601bc3ba9512906700dc2968acc8d3b01dc2d6817325e21cac2c744b1891a02e42d680370d3a22fc0c8894f0a3601dc2588833225a20fc972883b00de24bc4b5483b929e146c34e848d017216b445f8077096220ec1a980f90eea0eb48d48b42925f24bc01b494f81f225c452c8b43117e1a7405c85ad006e15148d98c5b0be2055cb19884f06a6253ca35920d1741253e07c8971006e253c52c497181721dd445f8965832220d401b494fa55601ba45fc0b901f200dc45f8ad50eea20d629c849c8d3b00dc49680b901f200dc45f88350d3a2d0a45fd273006d20d605c80f9006e20d434e8ad4906b02e407c8037106a316c34ec7750d3920d623985f102ae20d403b84a7117e00cc4b048bf817203e401b8775075a29642a28071241a41bc1ef8ba108a2223241ac0b9006e20d428b807109e20f7c0638e48906b02e40ab85f10b5a20d493b872b0e4a06848ba957e906b20d441d867706a63ada05cc037117e253c4b0820303fa08040378ad31682295c5f18c4b0b5e01dc90485390afe16cc62c815712ca314c28d848d12de11cc27884e90172037c01d80431b7d25be2f885af222258ca4b2c5f11a0e135c23994970aae30d24b0c96b006d2546100929c917f22fc4a7d221006d242e1cf81592505238e38a932c917f00dc5cf88bf125a3162460c5af129d22fe07c8c61006e22fc5a0863324e62b4a45fc06f006e22fc9ef8ad2917f154401b81910d3b00cc4b546338be2055c205960908aa575a2c7c0e30a3612340b992c5092514069c48a52893b00dc8d980330c1d123e105896a88c3088c11082868837290c3da43978be248c207cc0371eee02d62c2920880cf019caf4406387262f72020c1bf111500de01b80f9016a1714020929b24ba1c5420d848f1852018c102932123120dfc1c5875f02a60fdc2308c3680c701041cb80b525e6018a247c0b501f2010494d87150e6a171492e841b0c661ddc0378205037250d4a26870f23124364990837f072e4b641fb846507fe123c24e850d08da14f4a3386e112c2259435a88aa893b308c618838b063a57c47ea825720b9123e07c841b0c661ddc0378205016a01042e2925d0372023c8c4855102d6008401192a489130fa40e2849d222d106e05a80f90082171420d88c1117e4a9220dc041016a03e42e2841b09124a94236850d12f1122620d8397008202d4979806306fe1cd434480f925361c5400b8227001e25dc4b789610142254403c838b27c237da20dc48f016a03e4020929b0e1e1cd401b84890835123e05a80410e6a1a2407c929b0c66147428f8971188912263198397008202d497980630e6a1a2407c929b0e2a4d74430880d091230843af911707ee30b2244c633072e4d74432882102ba4c34239859f008202d4979837f0e6a1a0433580f925361c3c389807924ee341c8f7897512e618c220dc989130e2272020c397016a18cc01b86f30dfe) (q (ReplayFast.packedGroup 6 0x14344a0443d93ce10f43bb83e3129910f621e83b10806071c3bb949308a60f8c4f14453802218bc011862100d64d740b7817b10c6114c4d2867729021c54997929b065608dc4af86f3073a28b46c3833d1aa510f621f89e711be071c201846d292614343bb88f5120201ac8d7817b087a23924f3c601087e1ddc92d89e312562404a49948126ba269443088630802203489b8a4292b305fc229443f88c6279c910860112b205bc2bd8175087e308c4ce8ba111e217044f589db106e1efc3d387b9233a0f940e2888b0de649b4a488757291227ec29e873f018e10149c9876511aa047627d811c9847279c910895902ea10fc0b78777184620dc89b886329264d72611c60113c61c4484485b724da26624acc959138e256491089e10b5617bc5f0495993ce48842d28c2306be2e842e0843f07ca0714445883702ae17c493e86f30f7a44dc2ab83a923ca218c39a81990d1625744ac84a726b910fe4918777087e24aa611c5a50aa248840088023003e0064611892301060e4ca49935d10ca4794a3c819a98470f940e2888b24fa1bcc1c983a925e6254a4f3c9e7076230bc61185fb243a1d0c4f196351255308e61189e12c6a248a611d1ab225a218461189c7188b524c0b84c23838e100c0b98c22986b11b42868c23119d30be4f3894d185b1d0c2ff83b12439279e0c884450eee18cc8c589448c670644222918b0eee248c31989e093cb150c9cf49e388da14344f949e188da14344f549c788da0044011801f00321434042443f8022008c00f8019010610fc8d749ad872649f24cac31d0802423a49fc46d0022008c0b194b6923706fc8e092828ef71d243bd48f18b6e1c5484444639236118c4e3893f11e211b461289e30b561ddc3bc85ef13ce2794286949313c24acc0ab886310ca44dc8f291c5109a26b49058994984b14e4a48493f88c6271c2368c2513c617ec61689e7185e24fc48d877513ca5204286899528ea2782617cc2d13ce30944f185fb0b7e05fc8448c2f132a1c544f284630eea271a617cc2d184a278c0fe85bf02fe17ec1af91232a0530b661289e30b7e30b40fe860c985b11bc2a58c2513c616fc8fe89951236118c4e3846d127e43bc3e39137185a2784a5b815307de07540639488985b118c4e3846f0a9630944f185bf23fa2654617891a984b118c4e3846d123630944f28c2d132a1ddc4f384530a1a05fc4f08c2fa8ea24fa616cc2513ca171423189c70a9611bc8fe8da0984b118c3bc89c6981b16e42b2477b8c0207348b0446388c627943bd939b13ce303461288f0981b118c4f2877b2736279c0c88c0d07ee1d2423680110c5e008c310875902c652dc3824c25a7be30363b989e2972f1d0c90e477b935a11b400880230ef627845cb8c0d13c52e5e5cb899508c648bc4f3877313c92e5e23189e5237624fc90889e70ee6278c2d9921a8ef7008c317832b0ef626b24c3d3a9291e0ccc19e8ff48ef7118c2a8959d13ca1bdc00880230c42246c0b5815d07d23c8c7978f3506620fec8a78eee88c751dc4f08987132a118c0c1925d11e21bcc2d28b970ef626b25cbc98726fe2652231c987132a118c9bf89ac88c7261c4ca84630b02477c379947713c21c5461289e30b3e1dee9f1891a88c751dc4f08987132a1c5461289e30b3e2e5c49f846312e648bc4f3846d0c5e008ca4088f102b24dfc4d6832b038e10445418891297211743bd4c258bf616f48444b97930e2654238862f0a96008c212818b1506525c1954463930e2654317802308c60cac5cb893f084a2ce60c58a8292e751dc0088972941f0a0cafd4987941e278c4c393df11e1261ea3b89e1141e278c48d85f10b7a0d7c2d280590f5a486c896893f1672261c8cb4a0f804618bc1af832928ee27840088a0f13ce45c44d6831d184a23c40b48159071a3c5a612ca0f13ce45c44d6947713c2476c229893f02de071c2068c23a92601aa507d477184623c44f086032926283c430912d1236469c61f893f083e26b2611c9e10b3e180c0ac8175071a066c8f288652926283a610c1ff0c212e8638a8ba0981b52dca5a8162974318040c59088972f4e444f3846d0022008c286946f13c226b448d816b0822469c0ae899508463b3a59cd171245e26b468e8994941f27849ae89e2930f279c20989948f8b169c3e2477d8d2a1afe31f86ad227a502a35ec6bd05860adc81a46bd9cd60ab472f46678f52181a225c3eb2a65106635a8763172e1b741bd85850832117c232937f14d200dc904844a8c2f1af430b86be88970f7c1bd8a690a2e1c7438a844b03fe07ec33389870efa32d467b8c29161d261e5458a6f185228523bec5170e3a090c8a58b93130e30645618c291805199e5c08a2915460e9c121914b130e2cc2225c37b14d21c7438a844b1702090c8a58b31074a08ac7e18ff106120b2c51481351c8d112e28b871d0e2a112c5ec8bb917ae16a40e285ef0c0e443c4318ab5226e08140ed80cb1475112e1bd8a690e3a1c5429e820d0cce33dc2258a8b04860e94115830922963f0a333c1bf0e3a1c5433385990b0a17bc3be92fd03b6054c06581b7151a14d41408de10b5248ec507477d8a2e1ee489b912d10c6181c2b985a70b52078c6718a8d01c62ce2225c2431831106635a8763172e1b7433585170e3a1c5438385850832112c5e18cd316d206fc3be8243181a) (ReplayFast.packedGroup 6 0x522453494a4810b14742d483b111ba17bc30388612522021445d48dd8762021445ec7731255158e09088dd117a07ec2b188e58ee6236a46ec3b103c21dcc04288da919b57dc09044539a3a239422988c291974dd44ce48bb8ee62532438c773128904864388120916f11b42b2487188da11c4acc48678eea27ea308c1f902fe1842422c1f902fe4462308c441247d17d60fc86108243309409045cf8a7a036c2784121824201ac2fa812100d6118c2e787c502421de43ba894513f64c1441cd1bb1339173e41c87790eea276c4a289fb0e8616b4246851b0806071c07181e7108a1c1c38e94a10b9d20e64fb894913ba147420181e88f8b528c46b45f58bea27dc3c5d215291917d63bc8775242a27ea2bac5352ba910f6a5b8acb295d063e301820e824301ac0908c2528c505a6236846f02d104861d8812082d316ec29f958e824317fc3a19215243901ce430883f0a0501ae03987110bfe01ac0909221087a118c8d7932507fe1ad40b489cf11f248bc961899d128a063c0ba81c70b8245f44ed416980e601ac21e8463264a1ad43a1871128da219c92d893a810b1d0c2ff921c810707142f7817101960fac9e2407380460ec4317832b08c64884090806b0bea0044310808311f227842a885a502b205a449181c506de0fa4947899d0de61c54166925d0e6a01cc11b408388c64884090806b0bea118c035851d024211b4286808311ea17b446e81c502ba0fa42ba408388c601ac28e9221087a257c041910f122d020e28e846d0a1a021401183b10c5e0cac28e85ab22e60044011801f0032443ca3c95b5120a1e2c0b78175010610a4541478b8de64acc43291e50b5611b470688c123fe241c88f8918810b0044011801f0032443c04245f5920227ec28e8c291255114e0e394e880d70484910846300d6257c229890111b627ec495910f0a3227944ef4453a8da114a27cc31d1e2d132e1c6831d21290b364c393a9066a0cfc1664453887a232c090843d11da48844e78463122e114c4f289c288a711b428c845280d70484910843d08da01ac4e788ed122e524c229c50d139617b42d5846d038a055c0b8887d1732218c06386f3226e07641ef910080d7114c27c84cb00d64884231895f0022008c00f80190bea1e2c214842312611e2e0088023003e006443889051262468449e8519221d17d646188bd1176108c0c591a10c02071422f88f1119a0f7c467851902ae15d68a8935c88a701ac27c84cb08a60dbc45d445388a623bc4824453a442118c3a085ab0e1a103c4af81750bea0714a4992b310c2218c8ce87650aea481c2a3845303fe10a469f44f98996488446a88ef1289132e035922108c6132c41c87c512be1c340b98411038e1d042fa89e10a8e169497c87c70f921f3c3c5857d115a13e43b247c58822071c91087c4907310440e39221133a1f162d58839225a257c43087c48997132c56247c5a926181a265c06b084607849108121041a4be43e488210f8e489489b87150822071c3a0845f07be0efc1de828f06360e041be85870e76132c180812f0dc1132e335824312be118c008801905ee1b648d080a3027a031c0ed8923120e246403d87c480d7048445b81210996239403588df11df07fca15406b881e048491088f9038e05ec23694930a1a01ac47a44cb8242488447c846308da108c61088df038e468422f88ef07be169c28c88dd12be181c43191370a1a07640ae88f48243132c09081fb12e651f24acc50d02d504860908ba10c4e4884a51895908c6308c0bd89c7186a23524e3cc2302f6189c4ac89d91246147403589c693b3257c3138c2301c605ec4ac8c470a3a225caef806b0d6a571c4ec4c479a3a1f1c912911713f5308e482894d234e114a5d0d46d0995254e22e92ac8d7b1af47e38fb90562392a1a8c32f068e0d443614347865e0d1c3614627881a103c4a644cb887a118c91081212946232c265893b02fe546448b846d0a1a469c4e544cb939e147420681e91896270a090d4a30b8a488421e8463003e006409088cb132252045d0893b02060844a1c4121a946488409084cb0846267446184630a3a0ffc0088023003e0064873899303d23122265c121294648841d884630022008c00f8019188e2674461851d2bb2439cafb89a5132624c420881e88243528c1d8862f0046132cafb8c230c4e00644a98253118648844ce84630022008c00f8019020624c4090841127222692090c0e30a3a3ad475595bb04ca097c09044cba946488423180110046007c00c83ff08462674461851d099616640bf919f126207a44c944cba946108c4619221133a0ffc23180110032132c0508c4b8a6a4e7a624c4291261132e28e85c50022008c00f8019037207ec49881e913261a242654c478c5e008c6114c2fa65230e2611c1830e2a33fa521c3491f05114e236845293cf3f5482e82ad2075257e4af89230be227824ecc46d0a1a27624afc5ef0bda271a4acc1c7038a24124a0c5e90ead10fe15482fa887b48844ac8941087a248c1f2843f11f2071c20184450762118c00f80192946084408188d501c6079c74e8d21225a520440e899d088657644ae8391061a116a4acc43d087e279c4ac895f13f61804a40899d124607141f2911710261f044f094890be20574aa649e7a44223e24a7c1f9129d257e0fe9122928310f4910894488a7)))) (q (q (ReplayFast.packedGroup 6 0xbca01418f83c2063a035c5af00d522ae20788aa83d3146c0f4493b87123b12498c5a52c65248e47e95c88f3f18f43cf49198c7e580a3f6c2b30fd9245eaee8acc920f1694b1448df8ea2237a482cdf5003123f6a4a801886730e3419c48ef8b6254b2474c5fd2b2523962d5928291bf1c6498f48dd8e3e463a46bc3a12aed235620594368d9301240b1447d864214d436f84e908fa519223fd5890d92135c8848d0709da11fc23e933d119b065cb1d48cb8bde30ba45ec3bb09d122ee1f89532916f05ec30242c185820b9401b4897807602dc09980de90e7114418848718c7e435a433c3cd029e450242bc8572239213616282cb1c69212e130825f09e920e61618036906b097c3e2cff10f430b2c723478ba12a0d9c85b427384e61e2caf7825f04ce3f32139c7a1201e09ac13990148f433e9c7d182791f591e2e12b825d10691dc611580368d3b3b7c7108eeb059600da319c0ad0462187400582a88c1f38a471983351c4d183631f940a810318f404084788b7f0cf478845bb9cda39341628e8e8b5b142c11e4579867a290a2b1c33d06aa0d2482e8fff20ed15560c594fe8a7f0c448b4823e898f3d0c7ae83311ebd130676391c71ee10f6e4cb89990eee1de464395c91909082e2ca960c840f17140fd930e810705ac0128181112901ae28d84c08033081c612806b00321d24041820b07ee131c1ed897c898f0064041806b184a081c105939b08c61dcc4c4446387ee1d241edcde707b5082e4e7866d2915081e155855480d7309403541698c1e182c2df820a80d7020c035816883fb150c34841698ef2219a035c66d003305a40f0808300d600644d481fd136a17ec3ba8b97138107f6035801913521de40414019810601ac00c89b50ee651b44e04019a55600640b4808300d6118c9ef89ab118e146c34e88e882d301ac0b48207098e26d40fe89a9040625aa0fec1fd00d6131c10389b5010605a429f891311d248d44d483ad0c0211c42a5893f0e8637b44d885eb131a17c40ab81bd25fe48e45ee453f8eea2702263c77b02d112ce2cc92e2883f42dc228907283fb05a430080830e4605fc0fe84b3083e16fc5919502883f12cc0b481fd083e081c0418867139d12ce90a816883fb05a4103806b136a16fc0fe860d00d6270404193df0eea26a2103c16901061c8c3c580830ee601ac3bd9211138105a60418c2500d624dc4a28871129a4e6c3bc893a803316ec236801108de006497681690a7e131c10482070139114eb0b8036886706fc0f3426987e21e82041c453096609a4041806b136a25142b189fb22e2273c2bc8433133a2784a3a89228af309a403589b50106158cb1689fa8ac709a42b189cf0966251403589b50106004401189e10aa2248c0df863302d605742d69481133a30fc3e391370af2441a319c9451246257c47c9197128a104c9bf899c8b5b0fdc697857987e6585c4be456384d212cc4a28083124615e42b1899c8af309a425989450106102c03589b50af218cc47c45798e2a10bca4094691b2a0e744ae4563a8ea2782259c26908a601ac3bd89b488a74884041442d812e446a213d63726cd094e12982fc84d3020ca5182690022007ca44961701bd0cb6345911484d3528c0358463189626ac48988c70a3a12342f7885f10ca20842d3832d0de609a2196c46d065a054ca42815d13610cb62368b990a1a26c2134c73525e619ac259895483d7055c426412181b64bda041d4a3184a020c4a4806b0ef626e2041c8d7010623f44fb84630a3a038c0b98927037e4a5c0b8408380d626e4231801f0032020c0818c25129204849be8210824327dc49385ef11ae14740718e9f0242225c29a89dc8243235c28e80e3124e021435a81bf0ae615e40bd93951342079c3b8876313fd02162f781bf0a3a038c98d8a4f2c91020e03589b90106212c4fb408380d626e4041866d13fd020e03589b9083e1ddc4e9406b810a04840358463010607ac47e892704d227fc97c912d10c2311461289f684d3078461641eba7be27dc0f589a1245e27fc493841104d217bc19689ef0b3e45cc3e2432d8bde11b42dc856507d2054c97e8605226e15cc98441eb876234743e39225124e07ac88b89fe81070484042806b129257dc042806b0242118c47e832d1342020c8b385e92c761552041c425124e080c0ff89f711ae14740418a6913090cb603580850242249c908836f13fd09a628e851911ae09a44ee41eb8bfe0cb2042c085184a07ac47c812108da0044238801f0032528c46a948901be56641fd809f13b601dc47c89230022008c0b183e902aa36f20f5d4a3024207aca3688e483d707ac2f785a9010a0484231851d0c0e21848968773084e2404908922f08a6237a213c5ef0a3a443a196d211172d07ae090877328da24aa042c121010a158c0f588bd040a57b20f5c563010a0484231832d084e17bc2d4826903d61dcc4a689df134a347428c9328884f02144398120865b109c196842d2c950cb61028269076218bc011832d0b5a0c741c78f828b5b07142d480110046007c00c8931132614641f4923b278626640a985b9116d158e0908085184a158c43988391289158e090808503d7108cb254085919a30940428923038a2354090846308da11c44a280e3185a27ecacc948913b652942d683fb03d6232a042c12108c6158c466808507fe) (q (ReplayFast.packedGroup 6 0x510c1ef8b7f1bba1d040e38411077a204c8a9953503ce562c5b849618636254c2a883fb088a0f7c019885315461d043b98a9f0412080c5008a8f038e10441de881322a654d40f3958b1535214e1fb83fb02b20e9c6268f0907ae188679582c51dc511fe4a9845d0aa20fdc1fd80b1034606ac0fd847f02960a84a7f91df10a600dc70684110c41214ea7c8629029605ac00582a90092010c5a18b8112ba137e1d28243166111fe2a880b1040a4f7c0d1815308ba576c4a98a8309be2dfc5148b8112561bdc5cc85170a3a147c5ba847f16dd137e2a880b10346117454181fb09be18866ee855b8ee62c7a26fc3fb006e1d042fb8551016208149ef81a902a6151c1fb81c7082237e431084df0bda214c51644df87f61d0401b8551016208140d484110c420fdc9ef81c7034611741c08707150649241be81fb144a2df42d1855b03ce54d40708b710da2137cb0089608ab71d040a983df0f8e1f3c33b9541115a156c147876508e6341c35a8243049a0c04ab0810301661af26fcc5c90822071c102874108ba15441ef81a3035238346fc8847225a20348ce81e703ca38ce1df80e10af60a3c8f687649c1b052ca7c816b0c52002c021804905521af26fcc153038e11741ef8621145a15642b985a303ca2df43e38a83244a460c5a54621838e11742a883df0de61bdc70683bd20c237e484788130696454c7ec81e704420dccab090dd021a187c3108d6d144d383619a833f20da3fa4024816b216e006c165938b1cfd051610293df07f600dc3a085f712a611742a383f707be05742f881c5234e36b4a3d87b90f7a44dc896880d0f561ffc8bc8863028a10440f283bd077e15cc18d828f27c60cd49e582b3216d05160fd93df07f600dc22e83f707be05145d58bd51c1a060c38a8a8305424a6a0a2c4d10b3e0512706cbab17aa060c38a8a830b8a470c1c2929b063606dc379835b050208ac5c64ddda7be07ec58e4dad8dee168c56793e314d62e6e3b98a6e959f032c724434f874e05542d88b9a868b0d1416282cb1b450d166ee82c31b59099e74582c51c95097612e8acf1ebd097612e8f9504b23d4a12ec25d04ce3d2a1a1c3431f1e3d341a48ecc86870d0c7a5834f1d950d0e1a183451d8138067a88f9306623e226fac38f24451e16102808f0361078e0f1827104ee3f320f1d07104da3fba0ebc5ef037e1eb43d791e5225a44dc43281e303ae042c30346198c76186205dc1fb02fe02ec95742b7840a0254af982850c920a2a105c3271ffe1bb494d41c3a33e1a2410541c1836e06c40bf821080db26147e79037056e39ba014c1d503b2068401481c3038201d403687849bdf019c1c143e187de0f845ad4de1a8fe2eb42008bb6932b0e244ca4dc3878e36ba6dec1bf274d36be87a94f287572c941d58b4c9b43413c39290489aeb35d46d0906906623f4a6d0c34b066a3f026c3ce65066a39c26bad0771f860cfc82e4d71831610ec9954d6f8b1644748f14d6da63a1cd26b5cd6b022204646d74d6b9b8a043c74c46398c7209d486b46f18df21bc24bac39f12e935a62f293f29a8b05540ae8d45155d359e40683c09acb321421b8cf09ab71ee42b996229a8b277c56f4d3f9cf63a341da8e629a6b3cec78283b51e4534be00492de9a5705541d18f689a4307149d34d13ab9e266a680c24b070933fe0ae815515e933ee005918699530c746394c5596fa0e9459648b38a3222ca629c51d173131460ac8b62989f14f42744c4d874e056437b8f2e984330848ef4c4b8dba312632386452391277e20689df2405311e1a48fd8988b0e9c9c24c35838a46e2617c00d014130b62f7885e9847090c1c34c218c8a1cea5d0cbf3063a2ffa5cbc6690c612c8e02495f891df05544774acd8e7642f42de820e94870b7c1fa803694330e74186906a93df01642b8852e93cb0ee4406881c93bf3b4440949dd8a9e4d4a4edc5c523bd276618e908c93a710d499549cf83da04bc108458d8b1616341c049c784c6504a4ccc2d7006d1786143827306fd133606389aa82cb26646a284cd141e26646a2854d0a92162c2bf81651aea193439d870482cb133469a81651a560d346b444cd9ad2271c4cc8d45139e34ac2668d13008a0b74529834d1ae913362f089991a8a15fc2a4858913a6453429a84cc93a7359467d81130bc235bc4cc8d45139e34ac0ca8277127a35b22f0c9991a8a273c69589d313b209fc4cc8d450bc2551a4ecc9c713b20ccc6b349d98a9a153c2c5858d065656b419449d39332351432489c7008a0b748a749c7933235142a4854f2ade35ac4e38d68939f15242a7956e938f0d1469546718c72097432b8670938704cc1704999933235a24d5c2e1006d26661a18349066235ac6958d671342344c2a6899929f12686021934893330fe401b82d11ae105962a4854f007a05922a5c03b0a96153c059954282cb06a40b249978afe538a4c9c2af1d110b4e15582b306e6388a15dc2bb05a6395c15e8e6885a70b4c15f9032857739bc81b82bb21012626aa2935b0562412a4c3d54520e526164c282c305960ac47dd498592fa393c1568e6092fb0acc1628e408d870b0c1658d5a86a30d2ca39432f86a21b0c197416982d208421a8cfd706a1257e10c88712191221638c888492bb28644ae8fc305623ed24aec2c3056e40c24aac74f26e124fe2f89196927b) (ReplayFast.packedGroup 6 0xcc41998ee680d702b422e83f707f63a340358b5b1682293c4958b1f082241b484790b91cbe0cfc823847f1fd124ae0fd81ff1542289c8948b4116b62cbc184892b0c6635d2527c45d1d1a01ac1fb8b5b015a293c2088b1f225207ec59783a315412a6e843833520c1293e22e83fb149e428419883332006106479d4a4f88ba0fec19a834b069a3c6c7ec8419a2525582035c3fb006e02b41fb841900d60e9c54b93df10b71dcc5ac406b88ba0df4056806b20ba4f4481d82eb153501ae20c845d06fa02b41fb83fb00d61dcc5a18b5910b64f7c104820317c62a5c50e8b1716a6163c3688b5490b741d482682b3217d01ae22e924906fa02b41fb83fb01860ba417585150ee62d0c5aa8b5921864f7c104820317c60d0454b8a1d162e01ac5a9441988ba0df405683fb0832293c1758a9b1686430c85d8341067e3cb442d8ff296871d8c85c8341067e1c947938fe910b642d254dd08f0ec6425a527c45d06fa02b4527872721421d8c17590aa949f02b422e83f707f60cc419a837d08fe400c3b182eb201511fe89486328833106423f8a4f0e4e4f32527c2ad0566293c19a83b521a5293e85287271fca137e13f914a88ff11fc393904488ff0cc419a83331f7e34d41b9872b0c92416220cd3cb1cbe413c81d8da106820cfc77f885b1f6902b64a9845d07ee0fec5a18b5d0832137c056847f1546293c5a78e8d17020e9c54d93ca9d1b49745414a9b9686117454d8e5f85664f441da90b6953711741be904f20760d0419f8eff1f6a090cab04a4f863a397c1c693d1207524ae1d18309279511fe056841912a60fdc5ae83fb168611741028a2912562d3c1be81830702161423f82cd036e090cb23492b840a28a40fd8b211cbe46ec1848b8125e62cc223fc0ad0832254c1fb8b5d07f62d0c22e847f16f647244b38d75061244a459840ad88320fdc05687199d1653e2056c719015a0fdc26f841912a624ac1fd8b431252117454d8b7b149e2e0492e87351cda2a8c0ac8ac90b0a3a341c2866123ed3a365a18b4f071a37e2564d1df15921cda736c9db0415293e4a983fb1686106426f80ad0e32293c54dc92b125249445c0856b239e16e455183a712ba139c542c7570dc21b9432d81968e3310644a983f70c3e53e438c953916f51c6654283f70c3e53e430e84df0832254c49583fb168624a438c8b81253635b45518b3102b20e8c6fc4719815a137c20c895307f61c645a14a8587ee187c19394f9015a137c20c895307f62d0c2c287151e322e04527cb7b0e331bdc80440ad863610644a9892b07ee2d741fd892908ba259c1d980ad29f20cac0068187229e08c430e86491ada090c5c083850b0a15a45bd896103f6081498a8a9b164228a45b785ed10be147c43086dd16e21ad45278b74815b0fec1fb83b312ce10644a9845d0c3e1c641b980ad04860e142c38a850ad22dea542c41912a60fdc7368b5c89bf0fdc1fd84df0832393400d8a851d171bbc3ab4e6d830649744b08b809c6f0c9c192862900360aa226fc41912a60fdc22e83fb1c6e137c726c3370ead137e5ae8b43001602dc26f8231229e192439a8b81214a0c7472644df859a35d47368cfb169e08140d581a923be0df451483451702137c0898e469cef17743ab4e3787f610644a98b43045235d416284cb86a2425419f90c08833254c1fb8b5d07f62d0c22e8755083208ac5988e37058a0ab47378e350996393271ac0c313ba3ffc43386e91c6939be114904b06920cc470682a1275d38de5a1822b16622d7422e8e371cbe39368948b4e9c6f11744ee8fff0542219c3748e27018638d62f585912661389e6d783491df60ae47884dafa93640c220cc9531c4e2e043aa83fb16860fdc20c82a107ae450400d800d1b5e39347e18fcf01860e9c7d88aa3057e081406f8e429b5f0fec1fb845d12a6389c5c08e350eaa10648a08187001a006c43383d7054227745ae8b431b5e0e142c285910bd6030c4c284e501be1594102896116f536be20c83d708ba2e0471a84df1cdd106622e8b811c6a0df420c8e3709be36bc737cb431fe235446a982cb0566391c7da87e705d61b8457f86dd026a090c9e78e03299138de71a8b5d1b5e3f1c7e18d491a960ed41d383331f622a8c76f80c303f617ac06095fe9b5f090c05f441986fa2d0c20c8daf05963f0482e80bf04fe1cac8314dafa12a3f8439580bf04fe428a20cc37d168638dc9d78fd51a9e35347ec93bd1b5e0e947f18629166210649984e37817e294c13f80451ced38d65ae8b43169e3ffc1c7831d0996397c73682cb14a601147394e2792a60fdc5ae83fb1686117437f86fd16f638d45a78fff063a132c72f82cb058a39b41b9934f1c4e39d40ac8e369cbf0c748308e5f20b9132e18e909f099638da736c31d1faa3f6472fc38d1c6f103455181fb164138d64a986ff16f61d5437983f716ba0fec5a1845d08fe38d459880bf045638dc0618e4d061228a4102820903fe2a8c5bf95b7164139367e18d491dbe352c78e8e4190ce17aa71bc95307f62d0c1fb845d0eaa1bfc5bd8b5d08fe38d4598822b017e1be438a94eb0dfa24ac494824f22aa38dc7e18d491dbe352c78e8857268538de49589290612261451481352b4d38d637c8715266138367818efb058a3b726fccf091e560acc77f4c4d808e330a5b8c6d126ed2a6e9ef8953040a))) (q (ReplayFast.packedGroup 6 0x7dc5578d1117152abe0fd822b155e285c48183091a952abe0ae80cb119e1bfc51c49038eaa07ec1fb921d00d6243c4c0890313ba219c0c187150b8a17ac94c84d922a907de115875508ba0fdc1fd8aaf0c022e2c687806b121e260450088670dd2062c38a830903ee53ac17b8fd09a1f05740658a091426570c4674b8b9c9e343c7218e51277a25f2557ca03151e032c1848e42954f08140ff8d29074a0e8c1158ab315522a3c34e95c302ba2aba495ca4f0d7a346c4ee8b8a832b31543a0845d07ee0fec22283df018e3b140ca8a4f1256450400d800d01be081410481ff02622a9c6eb8d29038e0ef440987c122a64be45488abf0bde076a6ebc22b1f8e09dc6eb4aa786fe00cc37f93ec832b0fec01b8aa707f60fdc62a8ec5032a0cc41a48f6b1c1a02dc9ec80df001a45043b18f209ed70a3c1568e26954f10441fd83f718aa3b141ef820503fe34a41d18aa704560652694cb11038a0c025c5c86729e5065620883fb07ee31547628763032a2e2c19993af27b23f8a5c5cee11dda0ed49ec8e0c96730e941d18309171607ec5098b3914112e2e5018a39145e2a960c18a8286031bcc552888b074e2e2c37f8b8e832b1d5422e83f707f6089c4ee88670dd2450400d800d0046037c10281ff026204d409383010bd634a467e8cf9032a2a92180c0c306021b9432294649bb70e941d1827904ee2acc6ed8f5d8cf24552762c45d1ada3b1401b8f138ec63c4a762c0371d6f52749ec8e9898ab1d0422e83f707f60f7c166831b18aa00dc75b8f5d018e359c4bd87631e260d5476293d91e593c4e7e18ff31fe20acc7894d67838a0d2c1a68edf1dd607541598d670f713d767ae834b069a1a727aecf5d0f8b1f147e14f6985963fc27aec3551e120b0ca614ec586aa3c241568efe9d6f0fec01b8ec520ee3adc7fa4ec587f60fdc22e80371d8a400c3b1900b20124f649df4ec586923c541628f409d6f0b148604c5588ba0fdc1fd8a95006e3adc3b98c5512f610443b18ec504563d0e7e18ff31fe20b2c1598e471e274f647da4ec5965a080c5884c55874e0e9462a93df15213ade5978981045610447739003069a25ea6c1cb790ee62dda599c61d0c3e4ac41544a9587ee01ac54a8e8b06552a56487806b044e008c19189e7913a1cd24bdd0b91e4e0d547f4490f87ee01ac486c3270dde3ffc3ab406b815a254c1fb83fb00d625ec4f38d830822103c58a890d121e2ccc0fd81ff0406286c5a58a9506122c942c68eb6952b103c54a890f121a1d8c3b98b4d0dfe1be437e9465289202c40ac8f129b07279c3aa845d07ee0fec6b680371e8634d66c18d3515963b127a1c3fb08ba279c6b6875507ee3d0c7ae82c51ec7355469a4f5d88ba0fec4f38d6d1e863cbc19890009ea30b0c16590009e872b2c6238f431e9b427c1998f389e870b2c73a83331c5935b683690b7006e0b2c5a08c471cfd279e056897b00d611741fb83fb13ce35b42078f229e6b071c92f8d1c9e5f3f64162909e9e47117418e908f214200dc1a5834d1fb23c6c86e909f05960acc73a87e7207935b61fd83f708ba02b4035897b13ce2ccc7918d6d2172397c8478341067e411c7938fe921ba1f9ca7d90b69adb1174487890d1e5e42841a5834d0e4e3f6478d8b4d21ba0dccab0861f1ad93cbe487890d08ba0cd4198833320063cec86e83732ac2187c3248d6d21a21cac5a64f239666104458a81ff0406286c5a58309164a4bcc75bc7731699279e4f38d751536104458a820316961dcc5a6873525e6452a54dca9b20d9279e207831d20c125ee03583f7168a25ec1c7838d07162d6c54b8b2727be2d6497980ad07ee279a4bdc3fb07ee2cd422e897b20da423c75b8b41216e311ca7d4eb788ba244448990b906820cfc7938fe921ba55841b9861f0c9235b485a872516b525ee1fd83f7166a01ac5a280ad08262c5c0fd81ff040628745ac8eb712f60c2459392f31e6925ee83b905d06821dcc784897b16b53ade1fb80ad00d62d142098b1704062d641fd8b350eaa279c59380bf1e5e08ac6a849e79222244c3b98b5b0b1b1be437e868b2bc501ae056845d07ee0fec03587550b1a279c59a8eb71e4644a47974f358ee62d6a797cb35164e02fc1158e991aa63fc49de8fb505663f0a791ceef16813ade1fd806b08ba3adc777d129017d3b461998e749d8b3c3419990609d6f0fec1fb89e7166a244c22e858d00d61d541be95db015a34d475b8f1d1d8a0cc43b18d7920ce4ef49d74ec587ee0fec7e78d4b0ec63b7c7e893bd0cca3ec415f8e4321be4f3c75a8205223a2f940584eb79d5644a45934eab87460c2454b8205143934d65278eab1f8e355c80082cb1a6a099c06180b71d6a17aa4f3c45d00d61d5405683f707f644a405f8e8d13ce2d0475580bf168216347e38d5720020b2c69a8267018602dc2f58a4f1d6b4f3c0ff95fe9d573aac19890609d570b14198909e93cf02fc2088eab13ce2602755c0bf0dfe2a0c0c1818b01622c6c5888a8f0ee2056474ec3a31dc526065978b1f045607ec0ff8aa1144e0e8c4c049e78822279c589c3a5074e2c440fd8a9093cf0df474c82eb13ce2c4c9e583b527a53a668c28e8f8ec63fcc16290be9d1b0fec01b4da19a6a400415690549a6b0acc9af4c478c9a4d3a5a1c00b21be294c4c24b41a0da42dc1628fe8949f24ac6238f1a9257) (q (ReplayFast.packedGroup 6 0x188605584cf803e0fec41c83fb032b00dc06382cb1a3620d403687631f5e0bac80340ab840a07ec00f801d12a611741fb83fb006e08ac6a58fc71f8635243b183a51fa202ac69493db0b8a0654035890f122624447368857030619a48aa41958b8a032c518945d03061c548d083850da2019a055cfc31a9608141fb83fb1aee02ac9d18d7b1dbe45041a68fd281570fec1fb820503f616e462a87550e8a35d4a7c91ce803f00744a983f707f630dc00f820514de0c24595401f87ee254c00e83fb186e08ac5ae8d611a9a0c2452c84cf14dd00765cf8195015a07144a983fb07be00743d0837f1b462b0c0aa8621041207fc00f8c1917222e4c1c685ef185216ac0b980ab18362fdc3de88770e2a47948bc8c150332222c49886f3094e21d46084621958605541bf8a490c422e4c1c68c1b17ee21dc8d08c15182202944458077069636da6d1c1c527be07ec1028c19172229246d185ef03b61ee489b912d10c6347442f8bf71822468460d93a71bae30523d0c01d173e065405681c512a611741fb83df1b4e4f7c0fd82051d1a0c241158a8b14761e84467815d274e167c7738a8d27c651742e286f323bd1e861158309040a07ec4a983fb24a216e454691cf074a1d546a98ff118aa1e826edca4b0d21369e00e8b9f032a0fec01b8d4d815a254c1fb8309045616ec50a8d4d02ba2c249288345099d35364a980ad045616ec1848a1507f63b8c13b8db702621a722ddc1551d39133e7f88f4305961ad472381350dc100765cf819512a611741fb83fb003a006c2a7814b029216ec6a680370456397c6a984cf1f6935360a3814b0a9e005413583a504be09dc52c8205035206ac67e8dcd1b4e3534a824a59816221dc1a245bb803a051c0a58195015a254c22e83df14b2057c2dd88771726306a52cc1c5182a02c49d3910703f6306c3dc8b91150644b4a7a45bb87f60dfc00e8b9f032a02b44a9815f1586007c6bb8da30b75007e10481ff183229645c8401d973e0654056895307f624ac00e8205041207fc0b180b110ee010c01b801f158630645c892b7183529660b993b2803f02c443b8953003e0d141158f68868b0e8c1d28b0e803b24ac5cf8195015a254c1fd801d018e368c6d38a5904560b2c1a282771fe1369e18480369b472924065837e8b77391c1628e80803b06544a98b9f02a60f7c05681d5226e218c00e892b003e0fec1bf8a4907ee0d144c28119018616ec27785390096375c0b5401f803e391c1368da6803f09ac13b8da2803b0654056895307f6268402180df02d6058c00e801f0b724f7c0d481a31bae33f486f8755239212140cb86698cd2292c1394dd79bb629225cfc195015a254c1fb83fb07be2e7c01b8b2b1492032c6948d771bae054c02181d502d6058c89b93df10c6376e60c8c2d259e30426ebcd7b065645047454d8d9e120d2c78a4d7b9af63634784833d20b936361a483311e0d35ee7e18f1d1dbd35de00d800d01bd2cae1fd83f7006e08ac6a58fc31a922cac76f834d1e3a3f4c43391410eaa17ac00d800d1f9e030c06f8fb1057e34a2595c3fb07ee00dc4a980ad1ac2068c595822b1f860e2c1d28d491a9602b44a9845d07ee0fec3aa82a1279e34a40658a651a9b2a0c5464b9f840a08240ff8037038a2e7c6b08ac3183205540b98c290b564bf49d985170f721ef45c9912d23ca306c95f819910ee038403480b1027a031c6a64d6184563f0c5c983a3161e21dc58480b11abf057476f4b9f956a2e441d18b9e9a9b2b0c0aa834f1e123b7c60d834b10ee222c60a4d299c86399c198834b0692399473882a11c49346e22e8f511c9531569d585b30b720832133c2671cd52abe84282b920690c069d783010ec6132e797906086030c041628d8f214e36349de43019af235dc9de9066832b1d041fb83fb07be06540a98e8d09960a840358301170a0cc49d7828f155d2e1622e8a911ad92abe0e283c110261f040ea82c305a24192548ca911d6e0b14a7b430187f60fdc22e8e8d09961d540ca82a1167210442078c5500d607141ef8763155e3d0c9d78985076a26846a38fbd16864f3c75a820503fe04c488e91612af6376c1804b399ec62d02557c0c308ba315420887631e862ce46b08d5f200e17ac16580c11d6a2aba59cc6a305d60aa41be8cfb03f6081459c8b8498ab352c7e38d491f821d8c1da8fd1277a3ec2265c19507ee132c595c7191ae91f9e00593b08997132c0ca8e8d14560fdc3ab87450e8e53e459583351fc24ebc16587e71c892cae80487e7277d132e0ca8e8d0eae0fdc3a284cb29f20b146ba4b13866a3532515c45d07ee28ac7f48aa78ec63d0a515c45d07ee28ac8368a919d6e41cc1688e6694570b143ab84cb87ee1d14a7c84ca925706a40fbc03d02c506561fd8037032a31543aa845d07ee0fec0fb892b1ad907de0ca8c550eaa0fdc1fd8d0f1a3628ac0fb92d50d3928ae687895d0186240c74c8965277a26061658d7a9207277472041f79a360fec1fb8c550eaa06546878411081e0f7c55381f71456243c589890313022a44ae18159165528ae0aa80cb140a07ec5154d1b87f60fdc62a8755032a343c208840f07be1804a2a8aa703ee28ac0658b109a1f530c5c5cb8b1a320d246884b8b955e0d24a4e8d171cce4ef47474aaf8ec62e2a0fbc3fb07ee11743aa892b074a0e8c115869d0ec6) (ReplayFast.packedGroup 6 0xc8e0ca890f00d6007422e83f715421c5454a86e926610656035831b003e02b43a0890f003a11741ef8709032a0c8c54781c708220ef4409922522a6229c0f3876501c2163e35a91fa8647065405682030ee62a7a0cac0ad0ee6243c00e845d07ee0654180c1ff269a090c34682850aaa0054006809e832b0f7c00f80ad00d60c6c055890f003a2c741048be304860a148f88961125a2c6a055c741038e10449ac92f8803f0fdc00f8195040a08240558b5906022d6a0cac3fb07ee007c59a806b143a065454b80ab16b60e9c1808b5904062c5c5f18b530b1e2d54a8d8b570162214a055c01f07ee2a5c1fd8b35015a21dc5ab80b102b202aa180c01f0ee602b20cac3f7003e243c056801d27be2d643b98fb716b5007e00e895307ee0f7c0ca8e8d0646007c1808771040a20e489b8863106a29bc6168ca110fb026c9a348358ee620d241cd2fd03aa032c5184835906a24d449b9467176d20d697e87b9226e44b44318db3187e29b46368c2d193e090c3d0c09b05091dc6180801f0bde0c8c0ca801d12a60fdc1ef8877099e1dc41bf8bb70b564bf40b995e108261ef463691e50332090c9a5477187be0fdc4a98323003e0c040ca88770ee6133e5788cb517724bf48df82508603007c0ca895307ee054c0aa9251060208142674301832a054c928801f0c060c8c746801d12a60fdc1fd820d0b72473c3aa85fb060219a622e8d29130a38d49fb82c51c8e18861998e448bf7054c8e78d7727561e1c8a080df1af64fdc05b82b3058a351a00fce8d032a254c22e83f707f6007c0a981550bf632cc57682050b7229ac0ef91cf0aca1d543108d772756450470184e70bfa3274774851b1949188668782668bf705540a983231d1a06544a9845d07ee0fec2fd93df041254545788a0b0eaa032c62a8b8b04cd007e1918e8d032a00744a9845d07ee0fec1ef801f0c4217ec9ef82090b662aac5788a0b019607543dc912d187e2b5c89493810eaa0a8462a94c28c4315244d98cb3136a2bb45da82050b72077c0ea87b9225a30fc635818322524d341218c49070a53fc2c8871f110a053c294c4d91bb10dfe43b8aee803f0c8c746819507ee0f7c0c88877003e32c45db8209037e05cc9ed8a6d03aa1ee43de912d23ca4bec4608ca70a52327a00fc95307ee0e9c1bf8209003e32ca1bfc3a706463a344a983f707be007c5dc93c914dd007e746845d07ee0fec00f8a2b0eaa0a845c28aa716710c8e746819512a60fdc1fd83df03f607fc1018877064632cc6588aed03be0e9c0aa81d5003e1ef451587ff0de62e141ae4323832a07ec43b81ff003a254c1fb83fb07be0c8c1bf8155099d0dfe0ea87bd226e4794431837f099f2bc43b98aee86ff0dfc5368c2d259e327a1bfc3a70ee60684537806900ee0a343468ca0864706540fd887703fe3a344a983f70603032c5cd93da832b0fec01b801d12a60fdc1ef837f032a05746578aeb27be07ec1028cab1766233c2f781bf0196076c3dc9137225a218c61f8773185a31a465693351935065600e895307ee0f7c0ca80b103524f7c0fd8205051a0c041918caf257232b2191cdad19622edc9ed8a6d0b3e06fc43e851f0d1a327a180c01d032a02c40d4868b051906561bf895307ee065431084cf06464f7c0558cb3195e167c1804621832a0dfc4a983f70c4232bc575877327be32aa310c5a306010c8e0ca837f07ee133c65693df0602167c6584195803a254c22e83f707f60f7c773869d032a031c7768763195e0c8c7248cb4899f254c1fb8af101562bba1bfc01d12a60fdc1fd819102aa02c400f8caf0b4a0c0477183a7196a0c8e0ca897886030fdc1fd83df1ed6383406183011a5a35ec6c6875512050c062f882c3058a075479587bd069625c200fc3011ed6383400f8d8d058a3cac1a58f40860311741fb83fb060106560ca8ede815711741fb83fb01560c0676f8ee70ec63bb40cac69d1dd64f641598edc8157007422e83f707f63dac706801f059a49745648e372aca16141919330803f007422e83f707f61d545c28e3506620c0200ec01f003a0fdc1ef8b2707f60dfc4a98c0301562aec0ca887718021dcc5ff8209040628fc9e48b86832b0fdc00e801f164e0f7c1fd837f12a6300c0558abb02aa11740588bfd0c422fb40ca8c01074e133a310c01f003a0fdc1ef8b2707f60dfc4a98c03015602c455d815508ba0e34267cf2715223b8a0cac5a50be2065451f820903fe2ffc5c3817325fa1ef489b91a123ca45e44318bfb033224c42538170832b032c0ea87bd226e45e443189070de6477c9cb85c117fe30b45fd40aba7be07ec1028bff170e28fc2f781bf0196076c3dc9137225a218c61f8773185a2fb460091a117f5007e00e83f707f602ac00f803704563f0c1d183a5152e2bbc43b80b11abe2baa00fc0ab003a0fdc1fd83df032a08240ff84cf0cd200dc00f83a3074a09dc7558aef10ee02c4575815d1b6e04c4710401f87be0fec1fb845d003a007c0ca820903fe02ac3348037099e1882334c26b04da08ac59a8ac718662e540df93ac832b02ac00f801d07f61dc40ca83fb006e11741fb830914160e8c310cfe91e26391a055c01f003a0fdc1fd83df27be07ec10280ab0c4200dc1848a1d1462231c4628a6b037e17bc0ed87b90f7a44b48bc8c3f0ee6296c53685c528ce477c46786f32c3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30b49ae8adb0a3a159c56e44f792ce4f7c21e8adf159e4884571446b921e0f7c1fb8323038a1d0408283fb000e259c106814508d6320c265c5b9097314048e4446b8bde1dcc0ed87b9226e44b48ce886308d62ea42868bac88d717bc61c85730af60ede303916b0ec90c8e1918ad727be07ec6358ba30bde06fc0ed87b9226e44b4add886303ce319c61680e122123192191c15503aa1ee489b912d10c6484c5d1820318d617bc61687732566319463685172335091e48783f707be091c52d8205041207fc56b8c6b06462e8a123c247076e11ac0fd81ff141111ae48783fb000e259c22e83df08d64f7c102814514c2233c3b9850d14c511ae0e287411412082457085ef0ee6076c57187b90f7a1434406917901622b7c6a290f71e4e0f3e19a8a2c876f243c12383fb07ee001c1d9896704420f7c0c8815503aa1ee489692f9079e24cc517820917561dcc1db8bac879f0fec1fb80070766259c11081ff0406230c530877314c60ede286815b016202fc119860e864717bcaf0424788ba0fec1fb80070766091c16582b90603427c85b833521a50ae6003845d07f635b45658f4c848f11741fb83fb20da2a6c3aa8d34848b0ac415f9084830f091426f837d07ae061a122c7150e6a1cec1eb85871505087e2088f5883cb26244c341878e2a49741c2417787f60fdc003845d22520f5c104820302ee0f3c3ab4177a252090c00a801b030e245c1c282fd05f6161408185090c15056e2c692f280db01b40ad82d10971056e72182b91cad03265578fc6803f52740bb400787f6001c01b401d9ca60ac47df400787ee03244ee8227000e00741fd801f130a056c0bb819502ca0d3480487550dd245044338fff004635dc0988285051a092c322863109b217ac6ae82b31a8d0656150871882ef3ed41598ff082cb38341598eea82b70ab4a4e82c5069639bc82d401f8192001c1fb801f293a389c1a582a12011007e064831b000e065400f845d07ee0f7c7e38fc31f9e3ec415f83b71a52056c3aa8745201253e46b3415b9a963f3c1fb80c913ba06541fd8757054245044338edf1aee13940aa8131024e04d47e48dcf1d4201fc7e540c9800e007c00e845d07ee0fec74680c902b605dc3aa949f16724f9c0bb8b39076a05946a38fb516860ccc7068043279e3ad410281310bd645840b180b12af60a1426c81470abe1bec3818b9682ef35d48048335067e397c7da415b92ba1af419883b5130a3ec2064ce8d000e4eba040c177043e3442003c3f707f6030c00e8007019238dc0ad8755010202dc0608cfb1af600dc0f286c302ee17aa0f2c669298502061fd83f7000e032471b815b0eaa08940ca801f003a254c22e82a90c561a8c0408d7b006e079416293f729ca25920f2c037167207947708ee31dda0c743b18ae50b1a0e9c64641e5806e05740aa81e51faa3f8c3b18b0915ca21dc1c78b0e83cb0c741998e9915c902061fb83fb05521a4c00380c91c6e056c3aa80c3016215842a481e5010217ac75a84ee810302c42a88e37006e087c6ae8cf91ab200bc040421f843e0b146c783311b31087e6be83311af1079671b80c3125605242f5944b006e05dc6948d11058a347a0bbd45502ee35741658d4a82ef0cc41688d8e82b70b3467d8e4c8193007422e83f707f644a40648757029f1d14958833681930fdc1fd87551c69001e1fd8037040a07ec9ef801f032a071400e895307be001c0648bd7147617bc06581db226e218c616887d1795032600f8195038a0f7c06491070f7244b468e880d040a0fdc9ef89531b5a001c112801d08ba0fec0a789a5146a32320a7c0c3051e0f7c894824303060c6c4ee9565070a0f040a793128193001c1028195003e00744a980c90f7244dc89688631a3a056c0bb88cf190e30b412187a119b905de00383f707f6030c112801d12a615242dc81770352057c0b08285051a09141238243189251644d28e3701820a9c0cb85eb0c621644a8841778b7206542f78007044a00744a9845d07ee0fec92885651e32473c23687550df638d48948c8d0b52181ca32928682b74f7c1fb83fb0186089400e895308ba33cc4fd8c8b0a9244a41218183166655941c2814f0b221c7c6ec40c9800e08149ef8195003e00744a983f707f60f7c0648a8b19e6032c2dc81d502a6473c3aa85fb0cd10326102828f038a254c22e83f707f60f7c2f792fd03b6054c06588cf0b7249448e78a8d0eaa201c71a912914c9001e10281fb27be0a3c00f8195038a007422e83f707f60f7c2fb874103ca104479a83bf1026489440a88690f82454c45381e7187203842b985770af605dc0bc87650d6a47ec71b84cb043e001c53080cb03aa0ccc19e8fe8800f17bc97e860703b617640ad84f7019211ac34c800683cb07140f2831b063a44a45d58a2f0bde032c0ed913710c630b43b98ba7175a026c347828c83cb1d0414781c50782204c3e081e51c6e132c2078bab145e17bca9941e581860894894824303062774599838529fe164438f8023029e37620cac01d08ba02b4487819503f607946ee818304860e1438a855a83cb0f7c00f80ad00d60c6c4878741003a11740e38411077a204c9129153114e079c0f280e10af6163c3b24195921e007412183df003e02b4035831b064602ac0ca845d07ee1dc41808b1e8ee3243c035845d07ee1c5454a86e929d5) (q (ReplayFast.packedGroup 6 0xfec003896707ee01ac1eb81770ad609f4102818702ba233c06582910995061e1fd83f7000e01ac13e8205040607ec9ef896707ae05dc2b582d5015a254c1ef81871b5a33cc5e993c30a2e13c20c3c3fb07ee11740038187015a254c54680cb048a388a13ec953015a0fec003896707ee01ac1eb81770ad6106416a831b08ba061c1ef827d1bf21d5c128873f196a33d40e291070f7220341e082450262080a13ec953015a0fec003896707ee01ac1eb81770ad6106416a831b08ba061c1ef827d1dfe094465a8cf5038a441c3dc880d07820d1639f875684fb254c05683fb000e259c1fb806b07ae05dc2b5841905aa11740c38345268a19249a7824484a30e9c58485a3161230d4578406b815a001c4a9845d07f60df4035837304fa0944a76846b188e140420c824488d702b41fd800712ce254c2b4841901ea0ac47838f15066a3c2220cc15d02aa2c221a2c23303ca09141a28b9302aa2b02128c18304a206da13ec03f04fa08c21b9c3fb08ba106400342518b0a0e02123c00707f60dcc565824680d70fec1fb845d000e11fc0358c47269e0514123c251040a04d40588d690ead01ae1fd83f708ba001c23f837d09be091c13e806b02a62b2c2aa81e506460cd48218301859640ba035c3fb000e091c12a896700d6079423581550666410481f893d1bd105160a28eff209e0d0481d4145828a3c141999044848f02fcab081e5064605161a683351df90266003845d07ee0fec0a2809907ae3bba035c06b0196396c71183331cb102661238099020a0fec1fb845d000e132c03580cb060211fc2a945558832183a2a9ce5903ca13de19a832289970b540bb820303ca0c8c1a6846b9e063bec1658e22864740e473182cb20b5091e04c800707ee0fec14782470646031c06582b1057e01ac1eb81e5069a422a191c24701320a461478105000e0fdc1fd829107ae080c0f2834d1ce20acc748429188ba001c1488301a25208ca148c28f03ca0ccc73c82b31cc9091e1478099020a001c1fd824700d6032c07a8acb04a207946c382b31cf20cd4748425192ce049207ac00707f60ed41598f2b1e3e38bc19a8c4701e9091e08283fb07ee001c0bb8203048b091415882bf1e21091671282b31c5d080e9a78d772ae903d678a82b31e810266003845d07ee0fec04c80f5040609141eb82d520ae0d348234245840644a4119863303ca0ccc81e4203840644a4ab086331e01080e16a81771e0103d6003845d07ee0fec07a84f702ee0c0207ac00707ee0fec10183d702a6259c22e80f5069a42cc19185530ad6233a101c28f000e1174894824504663b440f2417786e6187ca7c40f5a10e0acc869409981320fec1fb845d000e061c1ef80f502ee08141048323040632c45778bb716b605541d192fd18021ee48948243225a0b54a8692be84070e9c3b98aec82ef0fec1fb845d000e061c4b383df143a05dc53681bf274e233c21e84cb041903d622e818703fe080c536877314d502661fd83f708ba001c0c3895307be1044123809903fe080c07a82512252090c16a85551aee079207ac18b12ce03d41d383a5140228146d691290486233c1eb83850b0a472207aca891426289c61483a30a2e291c1218555001a0a448a7409987be0fec1fb8953000e11740c38411048e259c0bb820908d62f545598b1f18520c8c1d18b8f2252090c16a82fb01ea02645e68519179111ae104841107f6001c1fb8a51074e0c8e128845d2252090c16a82fb024e079216acb332bba453a0bbc3df07f60fdc4a9800708ba061c123820d1472280c0bb83a704a308cc31981e4848f259c9ef81fb040a28e450b8dad0996233a0a2c247028a001c11083fb04a207fc10188c314c21dcc16a8a6284a30944208800704420fec517893304122eac3b98bad05ab056c05f914b0e690946487800704420fdc1ef898d14b6081410481ff15ae31ac5d1815525fa1ef48f288e504a20e8c636815b17d90516123890f07f6001c4b3822107ee0f7c06582d5064605144c68ad727be07ec6358ba30bde06fc0ed87bd22f211ac28685c518d2057451685678de64a920a2c90f07be071420881451552080c57085ef03b644dc4318c2d0ee62b6cab38ae2828b243c1fd800712ce07ec0a28c0d17510c8e16a890f0196041412383fb07ee001c1d9845d159656c439a846b08220c8c9ef81fb17561dcc5d6446b95ae31b49ef944485ab243c0658105000e0fdc1fd819105aa11ac56595b1009233ec39a80df21aa31b41d3935a88d70fdc16a898d121e05540c880cb048e0fec00383b304420ed41848bed02b61424636828f074e37e21dacf091e0e389419a8c471e290b5648780cb07be05540ea87bf0fe20644082824707f60fdc00383b304521174191846b1e0e0ed416a446b87f60fdc22e80070766041448780cb03220c8c0aa824708d6142600383f707f61424686860f1a16388c3b18755277a38c2284c105269e01149c5933d0c92004c05b93171d26027c0868db888d70ed41598f1e86472b2c0248cfb01be435469f935b066a361c72c82b31cf1091e48783fb07ee001c1d9845d07be091c06583230e820714235815503aa1ee440683bf09ee0c065658a9b05660c0227bcf0d05663ce2235c90f07be0fdc12380cb064607141fd800712ce13dc23581fb15c217bc3b981db15c644dc286886315be) (ReplayFast.packedGroup 6 0x163c15384ca8b1f1434235802127450ade15b85e1058a0d4215bc331066a4efa153c2f5056d08c600e858f07ee0fec10282a70dba08c49ec86330d7917867228fc105963f82118c2a70dba1a0c00e83fb0b1e0814118846503620bd4099806d0bc10a9e00e8205158a00741fd858f22961a0c298801907ee0aec4868807059a20d41128e8d040a0fec2c7914b0eaa11940d894c70102370c15394c92c2648ca41ac205026606c2403c01d07f60fdc2c7914b1d1a243431346c38c3e3de2341c01d0b1e0fdc15d82050dca17ec36184cb07f6452c1fb915b041600dc313c835275d163e102932689971a4490c864526c10aee00e820526a2036c2a18683269e1dc4265401d803a189c1fd82e305be1d7c32682210576163c09382c911990aeea54801d806e0aec40383f70c4e01ac00e8fff00da4ebc41c8835803e0ccc0b2401d906a0aec40383f70c4e01ac42680b123de0074a52853d0eae17ec6b48500803b471c9d2895d003a35d2426c2bb100e0fdc03582cd23ea0c9a00ec331066a007241ac80705760fdc313806b106a24349d74835900e189c036883510723834199801e90730aec3aa94a5016215849d0853d09d217ec26c8500906b402419a801e900f0aec4038627000e590c01b48078576001c0228233269e192436e86e50266119417a956889730114529875e85770aec61e43f58262119a164c47109710aee16480371306189c9a782ba859f14dc17e42c98c4e0af601b82af87ea0b3c15e82af05923eea15ecfcf057a3ec2167c3f517be0b3ca6547f1857600da3d0c0b7066e1d6a313c6270ee11e1631286790e091dc69be853d01861b846158bda8eb31be429b471985d60a1a361c6e105e24f6409f46bd830e00da347c2ef08bd19a605b8ee48c571dcc5dc462787f6117c177955686ff2bc43b9837e8bf71b8432d86e48b1f04d4ac1865b0dc115ae3a286fb0eb112e623784b9003115a63b98b068aab2f4c3b98bd08aa71ba41c345378da20064a32450f8de64f8a23ac47511f1142633e819680d72b141af806b26e9125609e82f10dc10b1e2f28495032d0aee15d8509058e0ac44c942c78a12414c1638e608a130b2416582b31cb905967068f6b02ca3b7a280c0b12af611fa267c5490bd5132e0ef8036897314c428742b9801e00840b5401f803e0ae223fc19717c911ae2e28a9322aa54bc94d43b588460ed221ec1ad269252b21e0c015001205aa1dac5c523be060c8ad82a115050ece0ae85f12932499a1b9d05d1faa0b1484a41f381ee07ca15ccdaf1f850ab62dc80988523060c894824329fe0e140a58c3a81933684064427d8fce57fa118c2312ac21e120efc001048e077c7bf42518ec63b5a123c0011ed9077e1568f54830f061c4268f55058638fa0c3cf472ada38e207ac00708c902b6003942a80db26140364033885202ea003c3fb006e061c019820503f64f7c056806b06be243c1fd800712ce08844a983f707be094412381df01ea30fc0df87c7226e441c0ed85ef1955077e06581df119e28c40ae88b684a3061c1fd83f7000e01ac1af83b308ba0c748308f23188e0ae41658e74830f00cc10281fb27be02b4035835f121e0fec1fb800712ce08844a98037030e091c313840d17a62f5c613859f17b24f8c2e28566848f32bc5378cb317720574065817b1f42341ca68418787f60fdc4a9806b000e0d7c01981fb121e00dc10293df015a08841ef840f082603d65d98bb5126e05742f88dad0b3e20e45db87bd0b8a45e42b385588067061c05680b107f61114019806b06be243c1fb80070766088422e824701ea469c207831d11ea37d48308b071e46163405f40f587f61174003806b07ee0d7c1d9890f088a02b401980b1030e091c575815d01ea3c9c7868f1b066a3cec62382b9059638b207ac06b06be243c05683f707f6117400383b3088a00cc0588187048e2bac0ae8413155607fc50580cb076a03d42844247871a05547938f170ec60d9c7968ef505d637e20c3c0ad01620fec035835f121e0fdc00383b30452254c22e83df0832061c5788caf071a2f749e08f271e2e1bcc65a83670e6a137c77a418792a601ac1af890f015a0fdc1fd84190162001c1d98221063a3c5c1c58251071a2b0c587890102b502b6035835f121e0fec00389670452254c1fb83df0a1a10f404c859d0b7216d4056818715e232cc650838d02aa05d42f784cf0ada07fc5374187863a061c586838d02aa016429b8356830f071421b85ef15aa2c3c58191bb156a07fc50a80cb278a30b2056c3fb000e02642da85b90b3a259c21e850d00d60d7c48783f7076611741ef80ad222e103c1b7831d102637d4830886916022c2c7918c2d188e54ec50940ad815a2bb40aa80590f5a1ebc8969137187e07545da81ff03bd02b61af82290bde1dcc5778c9f071a05540ba92f50ada1eb43d78a6d225a1ff40ff8c3f26aa0d5a04cc967097101ae1fd803707f6001c4b3895307ee0f7c04c80ad00d631bc0e28187159656c402482470e6a32349d38c87239216e467d8ae521aa0e9c0f24187838a061c13e8c87274e441c64687bd22f20a44379888b145a2b949ef8c8a8523269411087352296192433f91f684fb061c4b382290a1a10f42b58501191a322c37985b90bde2b94a3d83a729b61ef20c3c96702ba05546438ae50b7214042b5406b815a))) (q (ReplayFast.packedGroup 6 0x57dc2f785dd11fa0654467806b0aaa1f1c896913710c2112c616803707f658ec2f287470e8a240cafe847c9207336c3b98cdc8aab15543b88d1d254117762e28a9311fa06545b89567119e240c003875b0ebe379c2f185dd0bca1bf46ec8221044a0fa452149038bde119423383ff07f600dc22587b9226e218c6168bc52b763352294c80d2405081e8b28207007a1714549860111fa4d240b5802103924a9423586fd0a5123ce47e8007257923360898f728ee3321468e8bd0889707142254569817215a43b886cf260a180c90a9325041e24ca3b8c8f3038a17bc1d8896107d210dc61483db0e96233c695851f0a3a240c3bb8b7119d11d2e47e8c3d0e96179426c875b0eae0ff47ae80db0ee11d2e61e868908ed15a605c806b28da1d2c2b447a98852117a3a5c195119e233421b87a88ad32b7c2b481952ace233c3a58afd102621a46164903980e4cd465c48f395ea240c3bc88f3160d0ad60ca88f5031610940038a8314d21d7c3ad914107ae053c01b8d770569243e583877915e923ce479892287b70f6c638490396121ddc57a48cd8c0615a46b28437254115a62b48b088f5307142f78adf07d230a46958517224a2fc23a5d117161102e605c874a8f4b1ddc5bd474b83322d5a2eac1f9232107a638a919f08d6261c8e14199a6fa03a65b1877716f624743bc892316f102ee379929a817302e40cc80bb18d24c140cc80b9017632bc3bb80e883a311ac3a3846b0eb6136436287a50d5103a6634806b192502ee4d889af017632bc367874b195a03a43bc8c9281d3243c05dc0e917664e644d889af085202ec3b98cac81d3104c3b98cad0eee324c0ca8b712ace233c65181e91935031606a84db03a203a406240b983324df44a980b90cda24d448140b9a03a180c3a488fd2c2e1d5c37e86f90baa23340e680b9096210d4b1b88cf26ca038408094652b8e1ddc01b8ce919ba0c2c065851d0f5230b2466c77717a517563a487570df21bf4b0b88fd0bde180c4e48bbd00de51940e680b9096210d4ae392a72c6e233c65c8cc101c230b428f886110c620fc89b927f0baa23324b3c77917a1254e9be819912f2254c4b3842f0306078430187150702262618f8a75131208424c9c6490c9a1ce24c4c42f0e2a060c1c2824f2b9e171447e899292a7254c30181e1030610bc38a8381063e29d44c482109327467c43589871879262638a89cb139230f48cf846b130f136423b4979a6fa25e44c3866d1269261e80e92d70e9206fc3bb9617190e27cc4f88757006e0fbc95a8307130b163460a497998e225e4481c66d120525e680e87492c2e01bc1f989cb139206fc2f78ccd187e1f1c89b88cd03b6233c06389718a7a24aa4b3d20b1269254e66587732416254a23bc53d08ed145628a80188b770124aad41ff81f600920ccc1ff03322d5c9be8b630eee075e9058b7a8333075c0cc8c930eee16ea0ebc19903ae07fc9058961920624d63bb89529207332c3b98ccc83af066448181ff0c062fa40eb425182aa0e7c79341d78c06083c90580b103ae25d466641d78e9223f48ca875707be1bf437c842f2bb651942f78777177a055412895e08333240c0ff922f03324dfc657842503161dcc6568a8311ea065453480b1000e1d7c4678c3102aa0fcc8a080cb1aee38aa0ccd37d176605cc9178caf0b561dcc65691a1032a326c467807702aa075c0cc4903920607fa495cbdb0dca1d5c26c8f5c92072bac9058b090eee240c57a491381e24e74486c0d5220915b64688c5a8833234462c41ff925607fc2b684190b77324c3bc8935195910663a496170c060854107853d0eae106497195f50e2e1c143228c3c883300dc058895316122dec8928419182915b6301892b03fe08543bb877315ea2d8c6498ccb0a7a585c3a49125006e02c46038419a98a0ce611585ba83ff24ac003891312061dcc495833903fe233c003937d18d226bc5ab89b1195a05d42f7838d0eb615b43af874719361bf48f1919e8673111419c890d121e585c9cd8037190e2dec5e983f308324bd449bd1bf25f924ae49b892b1265254e666877919e924ae4a9892a92bb032c0ea4953926e1ddc57a8b6318e224f60588976926f240c058937d18d225dc5ab492b925624d64d78923195d24ce05889330ef22bd45b1897718e124ce0588c85160e25dc5bc492b8cda02c45848c8712ee2dea489d37d240a32ba487d46d195d2436584939b15d5240e9be8aea86730ce49be919515ea2d8c6388bbd07be17bc53e433998d22d5c5d98aeb0bde06fc2d5870d08260ce4af048f5884a1192466c0cb07e6076a259c4b3240114460fc8510919756a453a41c38a6a070a1bcc37906f6019a377c077073e49c409142a38c020ca419282a30dde58aa461c2572031230602295f8914f33fc6288a9890fb0b249bc814090d745549524513886a144a429c853073e0e2455c485397de0e3455e484d983a3bd241ccf271fd20cf484745138da2144a41acf0920ee0d0482e480791ae0e7c1ce8ac08b1f163ca294771844a088417083fc8d7b1ddc3bc89fc8b2f1b44288c0f30a62144443585e70b2d1a0eab98c0a8b1f1de43ba8c188577169c46542a78dce1c82118c2df006d065600e92d907f600dc1fd8771046230f4ad8801d040a0fdc0368195275e14f42fd86e111fa0aec232801f066a40241dd84e909b2) (q (ReplayFast.packedGroup 6 0x462415c96070c1121160bf85c50e2a456c53a88450a9e052c6f74979887628f23ddccb3161a33843dd8c18923f06fc2d283ef123d232e0c18715119507ae2d281ea92a7073421a8448923b247493983e3242a0fbc33689530b3e26140df8979111d26162cf8bb727c625e6379878e92cf0fe43af495387c648543a18bd528ea4c0c644493582fe07e488181ef039248cc09c48bb837e43bc70d88ba8aa70c1c2a9493390ba1ab2497cc89080232c248fc90b237e441a48ed30507c6247c90a866d07c61e646f0892f1eb22472497c3e307be0f946368393215a2f7248fcae328ea4854559491d975a26b45db490f8d9e1b823dbc2150f6d1dbe2f8853322ea24c23b6c76f0eda1664b054903887207341ee48f389c617aa477c2df11820b8a436c01502fa307a407c2df2a0e0b8a15ec2df0579200603689aa8ff7154405886748a5f1e8c0ae852e8f470e2457046ef8aa202c4222820f0cea2aa40ae83891d9519d60ab839f1d95182e183845a8adb0fbc2b444b7896e019a2b4c1bf220e356c44745558dae00648c645538722116a0cfc1c50802067a297c31d10de310c3fd85730ae219d2249c9db0de606fc2f881d922be4a3a0cfd10722425732091c0f3221502e629d860a816b02e4091801d0169048e2aa80b9003a048c0cf8b0717a233d420587b50b3a10661cf9554833f15542b481230aaa0eb40cf8bd3037e106465787492c2e00dc1f880b102aa23bc1a7946b08a21d5c3d78f110de61ff4168835c88332f4c0df840311dd067e3ba85548247155405c8123160e33d45f1920d19b6233c2d78077033e32b420c83f101960c2c2498c8527fa339c28d81550ddd124e0ba83930812203a0cfd20d119e2c1c5f18cdb00ee16bc4f6819f0a5e32120cfc741080a0f940e2870d02ea0e4c0cf87ad100a20348ce95e5077e1d9411d828f0d6a0bfc17e81ed12d5048e2aa85690aaa02e490688cf17c61dd466e8077092615b41f880cb0616048c3d191372b01048e08d812301c2145c28d851319d1124e05c85550eea27c490688cf092614be0c5843b0aa5124e6578be319ba200424991d108021eb4402852e8aab02e400e8555016b106c05a80a68aab00746658af5017233343848555177a21b4649961700de0fcc1a780cb119e1d2400e8af5074e16c43ab8c3d0de619ac45392c10e5921b600e8bbd0e824be420887cf115a1d9435a85390dc115562aa843b0316007405c89c90aa72f8c29c920901d217ec37286e10b0a179426586850eae090c2a98536887f1b1421f455581724834467801d17c632e429c88bf0aaa146c66040b9803a02e443680b9003a517a05cd215003a02e4a2f886d90da1dd44b08cf290db33c4405c77719e902e600e86cf2ab2233c405866d10da02e43bc8bcf195637ec03a80771826529c66c486d921e2c1205cc0b919e1202e00e80b919911d3618592b48dbf05fcb1245bb885e0254a3482430b0a44a414285bb222517761f880368ad31dd45844555803a332c57a8c710736137605888a71e51124e3ba8c8687b70f6c64143b584025852163d63d23462f3a15ac4dd0d5108e601e8239014108160c081b883f70fdc3d4403391a200da00ed37d017200749ef8b77040a4f7c0fd83b5190632ac4f489eb056a33cc88b881322a630fc0198bce856b4f7c4f589e90e9907ee9ef8cab03f62f3ca368cf300d646c46414205817200749ef8205056a50ac5e742b5a7be33c4655806b2376320a102c0b9003a4f7c6788cab13d627a40fd8205000e2f3c467875b03860ad46728cd929be0b1c0bd870b125d007600e896b003a02e45bb8b0509260fdcb0b803701620554974449381722c145bb8cab28da33cc1b782c780d6320a00ec00700e2001c05c801d0f522f3a15ac0b9000e27a44f5875b0e8a081e3a38321262d070e2928d071bbe0b1a00ec1e1003a0832074c6e509d2313427640b9817211f407486030aaa48445bd81c3153a081c6c141c38aaa48445bd86030386360c1d882b4838716ac2aa921116f60ec43018b4928921c346c18175032a233c1c6852f1016221c95d849300d2070c5b54555832a247430185550ad248bc5bd877316f21714562871515263084479456996362d242b4946d16f515a668e87c7244a10340e3891d123e1d046c1846b0e8e0c743ad83df077915564678b1b038e180c54e820d0b5605cc2aa8b49245e2dec3a0877325f210445bc87c70f92468491291e523262daa2aacd1d081a1f1c912846707be0fec59e838d063a3dcc7cb82b3077111f62ee85690aaa11f436f80b88ee30a749a1474ba6ae03dc0fa46df8c020ec493689612b9e52040e8407380e630b22eec0b908fa17742aa414382fe14f42e780db03f2050a2eec3db0bba48543bb83b112c21d2c467893313e210041f288fd10c221b440688252406573439f830d130a1d5a2eec3db0bba48544b045dd93920ec4491874b199a233c45591170d6a204cae38869185a56122aac0b90ad211f42ee4143a232050c2aa45dd8bba4c142ee83e31eee1c1c1ed86df0ef2259c93a87708dbf2ef48dd8cca83d3573c47e81e88bbb0ec448185dc8287050c09f93f105e21b7a481c9612b9e23f40e845dd8bba233c1ed896112062184499cc2d2ace5612481d12d101a347488b8bd28bbb0ec43a5896088fb15a423e80b88aab4534170447da8da) (ReplayFast.packedGroup 6 0x17142f88551088a25144a185d3175605741f7846b24b21bcc23090bd0b32162c2c885950a1e16845e38543042206d4a5e94fd2a0a09722a1c0970a865832287c70d07de05742f88559111e211c2eb919d019a1d92230cbab0ba609543448bc70b42156442788250aa62e741fc829d11dd06cea0792f30d1611843bb89450b19067e11d82fc817700a408e891d2442067c38a83ef017606fc8cf89db0de6587430440bb833e1c540d983ef17722f5c0e2815d0b3e02ec94744938a7a1d5c2f280e8833f48840d989b10b3e082c33a86a5033e171429e850f0d12467c04b933a833f06cc1f789b1041619d4249819f1395143e2a8850f0dde1cbc61e46ef8eae1cd42f284768a1f143c94d46a5a8ea31ba249c1bf0b3e124a33ac44508862ee44ca8bae836748840d94567878e0f2c1c041b38ace1c544ed919f0de606cc0df86090b3e0fbc41b89da8c1333840ae83ef22b106ce0d98bd68acf0fbc4d881b3037e167c2e29475111e26944d18566892720dc97941b38e92252c4a6846b02ba0fbc0d9875709b2145c37984ed0d4a28b222ac0952225018e87791350aa500a608e891d088a018c8c5820f00521154249840b0eee15443048abf016205741ce8eca8c132bb41f289ad25e5124e22a8029037e11148c5849315e2167c1f2876e88ab247c014c445231600a422a84452316083c3fd4029888a462c55a80290925018e08e891d0e92018c304856d97ce102c2b64609888a462c2a880b1088a083c33a84558eee2ac2031c74908aa1c548cf8063037e247c58183ef0eae168441b406380c615442228ab51722055c1d492210162083c76544558f76182430186ee80c71544222868b25e602c40ae86f300c61c545668ecb089e11547678ecd07f20f1c76a8001006d018e03187bb923e51d45724063956a018c5d74609a4422f5a2e9c40908162eaa0d9c59f0be2181c5cc930d10c61bcc23991370f75047648e811d06ae06cc08285d3091607440cf8777033e17142f883ef0c1222bc0ae88db061a23fc22d881f0cee26cc54988fd254a21ac37986c50ab2571c2d08c9c91b72ffc8d38bf283a3122c0bf85c50e2a10ec4ed919f1445067e2f88445033e167c0ae81d127c651ec37987bd226e1cd48bc88630d120e64303885f08e614746838cd683a327044de81d0833f322c6598c19061a067a457c389073a2fca304c409080a31aa0d9c60906ae06cc2e9817f0b8a180445787150876276c8cf8381070a45044ee88d980ce040487848af8eee29848d38a6a89171a2c99792f308c2165438786fd146a14dc238848b00310d5e0e68749086a26149b28019115d06ce2e981b30b3e24d41f7860911b6236453781c502ba441c44787b90f7a1bcc40287ff13b629942008389033e0c741b5835704ae28d452446098aa207e407882c90c1124d63a481cd086a12c49b288db115f1d5c37e86f908d614dca9447a38b9e00da08ed221123a1e8c4578777023914be2f4874503de22742c385990e650476457811d15da10141f2852f126a26b6379815d0e8207142f8888f28f615c450387b92b8e4674ae24935888a24063ab85e912f123fe1f290e128f514be1f285f115c223fc379852e91ff23e447b91f8915f047457881c507ca2c342cf876f8ede20de379888e8edf240447f91f8823b04743bb876e8f771d5c3af85e507be22ba3b7c11d00531dbc0ab85f10aa2111405883ef126a0ff415587bb0de6241c4458b99109e071428b83530f8626fc4dd839f0052449460147bb87de1c542d285f10eae4bcc43a85e50f7620dc2ab913708e6218c94484e88f77055c2f88c0319420ea403d81a10f5e479489b867710ca0754498885f018e11cca9d8a6e8edf16942f883ef0ede31bc2ab8c2927c611cc28b86418de64d8208ec7bb07de1544058811d088a24d41fe86410de6222c0de89788c830aac222893503161c540ab85f10eae21d42f285e9135a1ef48bc8907126211cc32085cf09de085416e80dd1daa07bc7608ec725ce1acc6da887f04da44eca0549ad8eae1d1447e91c51366279a49ac1570eb61d7c76685e50de608544838bdb0d4b213c06386a4823b169422283ef0ede047463583fd248e4f8a08ec3ef0b4a055c2f8876f18d62f84a3d8741080a4e4c2ab857b0f721efc2688473233a1e9c68384ef2b32173c3b28c7f018e31e408e8a608edf055c031817503d60e4c379876f0f5e1d5c23991370bca22beabe84ee8f7732cc0e283e52c32222c64586f30e2a1eea3d1c91d126a22bc3bb81cd088a25e457084090f4605742a880b1086a3c9a49ac749088a22bc58688ff120224d49279191042a24ae0978127125524d61f7815d15ca0e242cf87490be21d5cb0b86f315aa15645cc884f0a2e200c1ae822b224a2b0a457c7490be211141cf87570de638640b789528f7721d497987ba81e703cca59484582fe18042e281f9296221140e488ae91d31024ae6419f87ca067a07dc74901fe1e5c01280fb11d1124e4d78b0c83672a2c0ae83ef135a32cc0d98bd7092626c20d9c9fb13f217142a8817f03f203c40f79103039248cc0d993a3126926b61f7815d09622f5c4d881bf0e2a060c21789ad13b6441c60c83810de61ef41ce952693972994a3a8a3a93632f5ca3a8c8a935f2f5cb1a8cb2935b1c54a3449878bba257401b498582021b7a304c17f0b8a)))) (q (q (ReplayFast.packedGroup 6 0x6fc0aa839f112216bcab38cd880c711f42228bcf190614a4679893b195612ac2a2806318ae259c1fc8299101d15164f489e1146912ae641820f016212aa294c9e91245018e1f88bcf1906304c20380628a230e7c4724505878a471a255c9771609122e203964484a300642fe88f083a316dc38095bc823b0584ac64097a4420474014809704a21ddc4f0848b0956344ca3384ab088a122c0e883da8957111410a8877160a02c44ba448b8a0a0fbc4f0848b0a2249440a986ff25e6519c4ad830d095514464d9946689170fbc655836f222e2c14912881f11d20c342458c128a0b278446788d328cd0d5e46c914084a3025c08e802906ae0942264c7572b8e0ed637e875884a303f41288445042a46443bb8c8284a303f422282150eee2c141c9840904a10d160e6843526ca274a128c4351f21025e0148251012e1bfc286846d2c5e21dc264834513b60ed21a2c5ef24a2054c37f8505238a10043dc880d068a480a282c50d08da26f499f44c9812e58bc43b850d08da27e499f44ab87121004ae688ff103a172c2944097a4b6025a253c62d2239094601480fd04a1124e3a9915c891f057c0b080f6858f1c4c8f18753113d0946afa8096823b254408e802904a21bfc43b826383f2250407c4251888a098c1ed82510eee27ac4f48845160909463bb82c7088a098c1ed8cab080a0644058843b04a1098e3bb848f08120b1c4f589e9160a32ac4a781f907ca1d046098389240622ac0c9831d1022489435a8573104247a440f851106d6116c67280f10f66098c13092810a2e49dc66c448f8eee0b1c1b78caa858f1ddc24781e1058d123e2478777039a0624582448f832202c4204843504a10b1e1638c82876b1bfc2db89a325490bee0bf81f926710b26ae79481112909763c5901e823b00a44a8860124b6025c45086ff13c61d5c2f4811d031307e407c411d8e8e494437f85b70a924decabd8147032e478c525873281fb1d24b1840c581e2031421a82c9259243c40c480fd004a22c448940fd8446089417d409788fa33ca014c09724e615440ae811d01fa025c01485f10a7248245f1859d01d217943ab86f327c615645368aef193e213c1cf80772c4d04761f78029012e483407e825d0aa604742b486f30aa22f8c249411d8aa202c40ae80fd012e483412e8545005217c408e8ab3176e2f8c94585a50aae4e4c5e484ab094e134423b8f3c84bb00a448e8cb5161e58d45ec40fd812e49cc04b844504ba123c21a81cd04ba025cb0b803717c61d241f7815d01fa00a42f888bf24121d5c2c3859d132e1bcc96484d10ab20384423884f107e209440187c3130e075453f8a1315020e7c246835d0a0a0b0c3b1845a84bb111404b83b50f6a16742c385850a8a2f8c3a483ef0052154461e87570bf61bcc32284cb111e1c140df86e9023a2acc94f8799085e308a07ec09724e6025c014891d161e055c48f8bd9076a2a3421a8b0f0a7222fc9048be319de161c67192c900ee146c07e873d258e3cdc2288f0e823b0e7c559411b89a213a204bc0970eee025c2fb8029023617c42a38cb102ba07143a08405023a2f548e287b9225a46743d581e7187203842bd876509f64d8c675411d8052046c04b8cb1234e322421d80290236025c65887410be205748e287b9233a101408e85710b4207ae3b28cdf0d6a14d4370411d8052111408d8097196210142a385f7038a1d042f8815d238a1ee43d584d1101a43dc3de917927c60e643798335067e11cc3af84ef07fa0b747f440978052046c48e85f10aa233dc4ff89fd196a167c0ae93e3238a1bcc3de913722f2218c1cc860708e607ac546811d17b2247c04b8b0e83d7147412e409789261d5c04b84c8823b24740148cf7023632d42f8815d238a44dc431859f0c0e0474546851d117e33ba08ec91d0052111467b811b196a167c9f186f3038a27f44ff83e1023a2c3c48096191919046e1f781eb0eee07ac014811b17aa102c90b85688abb0e74305411b805205744fa89f70be218040e684350e92234462e85d302fe12c44c286df151233ac070830b019607543de87bf22f21e9c08f811b0a2e146c034875719be1bccad2855d08e646049e7911a8ba700a42a88445161625e40588c89081209420f5c029123a33dc2cf83ef0e9207ac5ec81bf17ce223a0f5c91d005233dc1f7815d0b3e17c4468843518c207ac30385d309622614ad98a8c8ba72474014815d0aa22c3c058839f04a2114478441eb886a00a448e886310ca44dc8f281d501962a34b1091a3161e07ac646456d8812102c5d64553880a102c5db450f837e07145db425d9a0e33ba0d9c8bb2c2e3182096c0e10dbd04760fc87b301e2145c09691cb290d00a6910802881770b9c1c04029817600a408e891d04ba1ddc0d9840b037e11141f794750ad2441c37987b913b644b4406919d088631ac61c84330e8238ca12ec0bb023a00a43a4856d03671ddc0d9825d13b61bcc8e186810b8a2a4c38a919f088a154ca0781832b9e17dc2f88547176a25145e3850f02ba07143a0846b032e168418d855907020e0c42382f505ce1eac26886a88aa71c542e2868b28c21ce437494f922b6150eb26911284bb06cc3bb8bb5234e2eaa0d9c1b304ba1c548cf89db0de6118418d87770a1f17c45e3815d07de0e742d08c4288c3060c38a842f070109760d9877704aa) (q (ReplayFast.packedGroup 6 0x219441088bf2bc633bc335848284c705fc0b0815f04c50dae1b583e088730a7456943e180c6067c936877707c2107e7018ce287c3012c2dc856508e6018c07c8777151a067c0bf85ef0b4e217c28f8865104206dc03484b525de19aca918cee86d7018c0cf926d0d7a1114025948d02fe03ac0b0815f0876098eb1f824d29fd023629a808d2ba9067e03180eb088a03e410885ef00960f840cf8263136e26e45db8c6d0eee44cc65a815312d9098e025844501f208442dc836b1eee16643d8836b01d611140cf8f7700c603e4108804b1bc217fc3a1921d0e2e0c9c131876727421c6c28785b90bde47143dc87bd225a1ffc21c8947175a107c59d44398b2a171c24b899f14c6038407191b72c023202131d4bb04c63e1a1b5c0eb00c6067c6f0804b07c2111407c82110b7217bc2218777191a2f6418e91331f0e054c84e419f80c603ac0cf93050eee018c22280f90422012c5ec8a8d2a62100c2f78063238a1ee489695bb092e562c6774263863a267a0cfc9b7137211c40f440f98096018c07c819f260a1ddc4ff89fd023d07a63bb8cb4833f03e403180290eee4c1467a40f98bde03ac0258063088a07a42dc83e101f237843bb82630872556422189ff191a27f418e89df150e0e24877873f02a61f1c3e493a1239e48948f486fb07720daca32828f033d10e603180f903d2012c4a48947023d098e07580631bc2012c1f085b9088a26dc4dc8c6d176e32d4a5d920502f643bc89983890d9e3ddc1fe87c902a6312c3838c3b236e47a41b886e1053a08ec4e782fe81f3018c07581e900960f842dc85ef03f203e43088569037a054c0ec87bd0ffe1ddc1318cb5191a107e379886e83d300a423e419b8a7a4512090c063151227d44fb802919e2012c08fc53d09d630f42e595570bf6132c34286fb28c903ae0258063088a066c2dc80eb023e482c3a49617006e048408280cb042210e420f842f03d110e608f8121020a066c03180eb2416585c01b80cb07de17bc3bb8bd9037e076c89b8863185a4b3c671441f97aa102c67b41e99a824eac71e41218336018c075920b0e924e8446f81210eee1af454685372aad04860cd806301d6482c08f804b15122f5467b840b024103ee3689517039e03ea0d9c42f07f2111a090c8df13ea27dc21781830b72048404c8c5d019243141e582a511ba18c438184850ce5047e02580eb00c6047c3bb819b13ea05464c28019249e07342dc848f02a256346b8411f81d6012c2ea81cd0c02066c2a4806303d2482c08f40eb80c603ac0d9841f0ada1ddcb0b8c8915122f541f78037037e1d3220fc1b301d6012c0cd85b900c618043bb8c8915120e243a484092c2e00dc9d580cb086a39fa0d9c0eb0336018c3a4877713ee27d429e841e81d7018c07584390cda33dc5ec8c8d151a17bc0d9443981d6012c0cd854900c618040e6843919ee047e54687490bd6134408f408d89b6380c23d853502be023208fc5ef00c6234436f898518c2038467780cb06161474333811f0ade1e4a21cc19b03d707343a7843926ca1deca5d40eb8096066c2dc806303d203ac33689ff13fa2f646468a8702a61d249d091cf0df614f4ad340eb8b7218040bf81cd03f2385c88185692a0603ac9f789fd248107a6031866d19ed066e014806319e219b4405404b80c6115c6b9819b0eee018c02581e90336154c5ea8cb1235610643a087cf0ae216bc45681ea83d3066c3bb819b009600a403180b513ee27d45ea839f02aa102c41885af0e92585c66f92cf0eae30f429a95d50df61364190419b8096115c0318cf717b20fbc0aa81e88097115c0318d7308ae00a403180b5088a012c3bb86bd033632d46148517086e3234a4689790bd2107e2fd86e10d8a2f920cdc44500c600a405a9617006e012c2d58155073e0fbc4a984350b0e05bc0c2819b26f61ebc37991370ffa0d740ea82d1083d012e031845719ee27d44fb844502aa0e7c01480b50c1232c41b784051912062c21d89790bce17a430582150e963b3c025804309dd182e21d80f103fb4e843ab86fb28ca578c37091fb060619840fe4609888a07344a9843511a225e42c38037191202642048b408b9714f43ab8d691509115e982845688e31c741b286c70d821d0c5f2445788e2115c90a92790b95174e1fc80368b97018c33683e100c619b428785cb0ba62b8c95a8ab28ba7018c2f785ab0f322f822e5cc6d256a2eda22bc459242a115c23880631eee1c1c9dc8ae3156605ec93090ee88af485422b845108e217bc031866d15de57845db451588821b3c078876c88e34c14031921517aa322487787c923d247942038b0b0cda27bc65840ed812a03b2237c46f08e214522d0c70724a515a60bf81f90369018e91080628aaf101c95a42998dfe276a04bc75314aa18c2031c09700c616dc37f92510a1a47bc92b846d05321c544ed81d10a010a6692881530532155cb178777150e268c2a24557853258bc2a2877712951516286846d28cd0a66928850d0dfe1114979962f115e1e6c14c950b01fa110c8e38511a1723fa419f908e89573e7c7a7833f1f0d0a66286846d1286519a031c0970052018a0f4c9370a21018e23e80630e2a11144f08bcf13d24c14679840b05322c140c189db08d61d1c25581e905420e041c182e70a531b149a141e983d2456a255c98908c107a60f482108533) (ReplayFast.packedGroup 6 0x83c23f80288067115c01940e38b72150c91e40a9885e44a418f94cf01da16ec0b08454806700a43ba8033260a038c054841b01fe2a2c07f811f090a33ca08fc0ff13f6018c4fc811e806702a407180332ab200a407f83a114c21c2c203819f0cda25fa07dc22f006d00ce03180ff083600cc0548a8b13f627e44d8811f19e5038e07f803317ae02a4aac8a36815303ec01980ff088a0414108841b036607a4982802903060d7c07f83ef088a54244fc89fb0742121467985b92162038c186830b1832317c121923d1f2e06e47af815f01160094054829b1ece1a5c10e87eb0fde142c1ea823f0c261ab2071c029074206fc07f8b3701c2038c9b18cec83d306cc07d80ff07de00cc5da8bd701fe00cc0e28029274e2f3c4a2894308e106ce07d80ff088a00a40d994f10e8607fc4ce899b090a07a41ed41ff805203fc1d083ef0e16101c1fc819f061a0c2c5d080370e8603fc01491bb090a26cc4da81ff195506ce01480ff00661114082821101f60e845da8bab17ae054618e8f770e2e0c9c7c140fb806603fc22281050422106c0a882a30cda060c07f848519e642c44fd89f9036603ec0468c5f19da09a467042a381fe00cc0754151806603fc075866d07de03fc64583f90616114a075c66d17ad00ce014877508ae106c019921507e20aac07f80eb151603fc0c481c9005217d464583950bce12c4659844507fa0a8c4ec40eb8196041407f89fb13f20fc41558029088a0e842458cf30b720b3c0a883fd1cfa18046bb93ab0f0e03aa0a8c0ff13f20542167c0ff0196122c67985b906160fc415584451916026416783fd19660c742b5832720bd0b3e07f80cb091633cc2dc830b020a27ec4fc83f10556180436f8749091e4eac7348e431c4a0cf403683cb1cc9098e0e689d28067115c20d8033006e1424936850901fe32cc0e283e513f627e421d817f0c0200a403193a719e6098c2dc8f19239e159437d82cf2bc614dc121824f0dc212f43484509a42a03fc4fd89f90a122124545450981fe32cc0148c8b184e33cc2dc839507ca27ec4fc85710aa61b4436e85090cfa2f9414e82b48aa7018c07f8cb307ca00a46458395184e33cc2dc85710a920c7420081c50f3a27ec4fc817f0c0233b40ff873f0bca17a43a2920324560c9c40892250ae6208440f8553023a15d467085090d961c8443685a12655142636e8c4b0a11168628d8f83211a07b43aa8eb121320434392927683ff1d5c9d086fb2bc614dc33e81fe8ae332cc645831d080230641868a1920da4174282909c8adf196412095630d71122e01483ef1c9104062988100883700a43ba80290836122c2b7877901fe018c47b88f915da15c42388485016915c607f802923762b822b7c0ff00521de4586448b88ae03fc3368b0c88ff0fbc1de441b80521de407f8ab1242a2c321fcc029072a122a134c51b04d103fe496806307f2121407f43f9860a49cc1fc8029125a018c05a9267109e0d4c37b85a308fe0e8422293e30ade106c5dc456f816a0574058856f24da3b2c1008a0b00b2296a2b7d20d14dd0fe6014892d00c602d42d185f102ba1bdc1f783a118860c6c9e082290162392479283f9006e0b444b2447fa4e600a41d083ef125a018c05880b50b4617c40ae86f727823924621803101960c6c1148f2b0c7e1acc43f913b10e20c346bd42cf8a921bec38195e3059e292c14e847e8adb0b2c52645698cb21aea2a9d10d0051066e06a819a8a27111440343d98c361e12080c1010a25053e1ec814e89ff0b2c4be44eb824e4cf2265c74f120512ee0168638896b1c3c37844978be224c2017c02f0f3d1216a8f8028890700745b1411d8b72047222bc7790051018e3918062888f4c9436086c70d9a00648aa4441881a3a5a21cc5c30975107e2c99198880b24149c3412585ba04921f0c2252af10ef61d08f8e86d71d4ca32952a860b1dd401442d782a651ea0cfc17b23d643ba090c5a11eed03e6220921e809704ec1a240298052018c07c804b01ff49cc05a40f9925a012a075c5e91ae1012e0318029009603ac07c812113ea27dc6788cb10a9216e41f2836b19ee10143a080ff1912067c1c488ab032624ec91286b502de2f5440f86012b9a0c2c36e8c4b18ba292c0cb81ff8ee22f9207fc0eb00c603e4658836b19ee1d04202802919e2012c0e283e50b720484082844501fe3c648e786fb2b1a07fc108923c83ff27dc4fa9465030632c421d82d7244a207c0ff830b061a317460b8243225210e416741ff9e1a07fc22d42d788760efc1de828f063647cc07b963f049a0c120ffc9f5088a0e741a48c17048641e47e382cf05ae0ff207fc0f900c60dac67b802919e2012c0758cb113ee27d4090815302c2057c0468cdf04c62f541f08ceb0da24d8c07f81fe87c354d4071851b091a1f1c3e59137108647142e484fe84c710ec131436b80c603e40148cf101d627dc4fa84450e8607a690293a107fa1e3c93d83650ee246da0cfc0eb00c603e46588c89125e480a07cc02908fa03ac03180f9033e48540f440f9833e012c2dc80630eee03e41b58f19239e159437d8473083e0f821b5c0f90eee012c1b5819f02fe18042dc85ef00c6054c0b091c5226e218c42f841f2a061af40468ce2883f48540cf40f98eee067c07c8063242a2a321f0c41f0eee018c35e8445291a17bc2d3885f0a3e))) (q (ReplayFast.packedGroup 6 0x148a026c045009a13ba20ac525082a105e3af875b0bca541caa344158032192411080d38cfa4af2067c0cf0006034a200c17b0881017602e809d034e119a1fcca4714921dcc522435f86be0ba400c81131caa39f4130845905da487c34140519b52045c02843ef85da0d7e1408da9021236c2171c2e30fe10c4eb0d8da8850304340898e1c8143028405285c51149097e12f8dfe84e309dc80c417d8a560064190407d9bd638446f183110fee1fcc28591490d35014e029807d1f8a09c40be901104b241aa138c27100fa0d7c160417d84e2017c160803b00fa35fc6c0805304aa290c05b8225013a02842e18be32b120064012817d2a0a0ba41738f7521e24dd4108427180fa3f140298df104e241aa03ec053058201f414083131f520e0612f8fe6862709ac46142818dba0a04370407d80a601f46ea82771fcd01f6029826d04d637fa029c05300fa37c418986e105560b0444b8a4286bf04c47ba43138dc20b0403e8219a102420c34a8fc50c7e139c35786d320f501f603e86e081bb21cc811407d858201f47fe8457070101f61608053148601f415580dd112e375206ec2ab0582290c16288971c1d01f616084e7148601f47fd8ff90d2a18f4357887b07aa0a7c3fc88731fee0bb4753941905ce3ea203ec0530582139c1f7803709c6290c36e85250a6a0a0406e834f06be18fc23f807d10f6086414f94191d71037600c80db01ba02dc1128313281a016ca5f8103004a19f434281c91bb10fbe7078e0b0da611fa1c0c4e7219608643e987f507020c421edcdd5058a383a1b4c6550e56116433787e906210d7e75e90c9283236ac10c434fa04a08643e987f50622116480c43138a96341203ec6950fa9014e37080530582100452182c100a63f1484090830d2a1afc15580b7259a3c2c1a4906a80a70b042738313006e115c1a780531ff63fe475386950c7a043403e8fa92aa61e0c3ee407d8a7a0d7a029c0370582139c01682c507f24324029810d0c860da481595530fba1f8c415879108f201f42a8819102b202c47994369858200dc1628419021a0d7e01b8a4305ce431422f8451143d0d3e01b84570a2e290c1a78ffb05d21a5422a8fa8869f00dc22b8a43005a0b146cf8d9d2192190c174902b2aa60d3c3ee882b08d2128425495530fc2205c0708037058202dc1768455218a1a4c26986b708a20aa493f83b11082105c20a817b06d215f2189c2c109ce0aac18990cf1ffa432c30687d10fb20a7c1ea940507de40b41af83db1d7d0fbe02a824086270aac52183ef1ff63fe434a863d0d5e21ec1ea829f0ff2554c1898fa905d23a9a1f7c2ab148600b44af87d10fb21f4c14f83d50fea554c18983ef08fe0ba4815447f8c7e50ba238c77d2105115e86782c51ff9115632c82ed282a1f7c8624449844a1d4c19b434f806e290c1a790cf2aa61f9442c861705da1d8c862434f858a3ff434a834e81a30aac22a844908ae3afc7fe8313005a03444af4457aaa61f7414f87d30fe618341898ea688ab433c7fd9553005a36ac4af4449855611247fc8ffd0c7a1a54aa989330fb911261558a43005a257c3e887d3053e1fd4aa9887305da431a1f8c3f11f51106e02183491e15106609a8f9c880304d47ba43f99d5e0b1475e43f1a0220b1481543ef9d723afc75e8643285d0ef68088fa920563aa41de860c87cb0aac52182e920223ea4815860d0fa61fd443982ed20450f6e10c83bd8fa61fd4189438188b242ba1afc2e914850a0602f828106bd00ae416802a86bf00ec0999446869f554cab1856886270434189431f8b4a242a182d50b19a2104c63942cf859e507c5ae840916890b3e5a88b69081e2d1a03cca0d15e601e455e42a39952325214dc29b16a210445b4429b8816100c5ae42699d8e3b041628ed4847f000476a41ff807615020fec2c31ed107a611583a506b903be29384d701de490a0dec3311cc9067e37989db14b905be0a593a2823f035444a817d0302243207fcd77274503b689892be818b0f241e6838080eb01d4520807b14e101d603b80751809018e37f80b08067479402c4029823e177422b80ed260a03140f080ff088a00a4a8481fc805300cc0c88063018a247c05a80ff00521dd44fc811f006e03b43a488df27420d3c06585372aae2a2a076c0ff0066064422280c503c2083c08f802901da11141fe83bc81db19b406281e101fe542c0fe40eb8e3e3402062c457023e00cc0c880ff005211143ba80c50e8603ac1fe917b01d903ae5c1859912a603aa062c11f006e00a43ba83ef0066064407f844517ae03141fe8cb303d2322c6f38978818b00cc0aa819101fe00a4031844512a6161c0b78c450f5e44dc33b81d524ce032c05a80c51515047e0cf930508ae06f407f80290eea047c0fe840317ad07f601480330b6203fc3ba841917ad06f622b844501fe067c019819112f217a40de843b24da00a403183ef0eea27e44fd81ff274e03c40fe80b483ff00cc0c8806307de111407f819f12f206f4014926d274e02d44fd89f90bce10ec0c582150e96121cb1c419f805200cc2d880ff060a1de40cf8c8b255a48541ff84191755067e0cf81e9880200cc0ba80290b6243a20d9c185039211220cfc029006616c407f8779023e067c90a92ad176a0ffc20c419f8cda047e07f80290ef21dd4b0b8cb281db03fc0198191088a) (q (ReplayFast.packedGroup 6 0x11c201ac02700aa0fd40138055006a128436e40358076009c0298029002209541418a4308ce117c05b8a5701be0aac02d86d909ce08642148311041a1fdc0d4913b006a257c7538f311ff9016e12c8a4280ab0044028828a805702dc16c938a804f009c015853d0b1d009e01582c105c61214029801104aa015437286dd0a2e1a8c178802725e61bcc32685250032478c39d932f0b6e08547ba805d00b6042474d405b805229dc50688cf02ae2e62013c6dd05c61b9417886b500a600a429a8525004e016c02e81091d763acc3958ccf197a01cc662405d9d0e3a2470e93e50c6a1aaa02dca7714f21dcc9028a7a804f4204835907f004e3aba02ac01100561a1433e84850882163a015c02b01b612e452180b70ae100ae0298029090a004412a80510dca1b7411a804504ae0aac16c822f005601549c780b300b650342a58019004a040c29a84e305f214dc0d981c900ca4d5c2f586eb0979015606883110fee1fcc285914900aa209c75e8ebb2862195c002824080ab41444e38eac80571b94029802900ba139c015805506221fdc3fa850b10ba086c1209405219900ae840903320fe41ec31a86970055095e02884b9046b0a1c008407d8ed24d0c8db405d9be2383c6f583110fee1fcc3fa850b22922174a188005280a0902028c0110cfa01f2016d0db0b3242f2013c63500ae0142008c01100ba1b940138235004e017436e802d00220984ab380a4804f017436e802d04ae1214029802912ae009c36086c70841098622f85c508d2115a02ec05d005908d609b8466845b05ec15d405d8cf201f2016c05d0dba1b3c01641af807e5362016c05d0dba095c016854281a34204808907f20d63abc31a84a480fb12142d7405d890a017432d86d90da200642b4405d80221b84261855300221b8426182570a86283c4c18195058200ec3ad805d284e178c0d78466805b1a3c23f4011805a004424284a8804f1d7c37986ff0b41004600886e50a7a00b40088257090a01f46f19029004e0344523872b203103463af864d20220434754938f0a4d009e80880530052290c013810d05e23aa203ec011244e034412b801100fa09841fc875f08be541c1f782e281a3095c016850904c101f68408df120fe18d402a906b00a31cacb20402d80221b72013d01120560fc42a08fa8802300446f18257082e0fc401b83e50779004612b8051004e0044521868f00a600a44ab8478804f105c370853d04ae0144016848500a600a403e82c11486121402980290aea117c1c0802701a20f6c707402d8dc237c429e8fc514860b042428053005200b403ec6810cf2255c95e405180a2095c20d405184ca09c412b8053005201f436c823500a2290452f83f880fb01f413282710c92095c2428053005208d4171822d08be0bb4140842b07f108b64ab85431482154c116835e846b01f402a826504e2192411a82ab04ae1214029802911fa4af43299407062101f6132827104ae014c0148dff00fa196c324848508aa4af203ece110cb201f417183131e6214fc6d8836305da382203ec23505560b6403e426584ca09c4aab86d91182125417142659be209c412b82650db223042c74265a0d6015484090830dc21a541329079082a0b8c73482ed1d5e041c1fc87610add105629a84148b5f260c238c8fd2579099634a87630add00b60169081016e15d413282ab008e257c3be907b0fae420c41786d9005e41f2138c25704e2106e0ca826084e3095c13884711c1e098422f82c11486121402980290aea106c1c0447184ae09c4130847108bd15060168bea88e3095c1308a43058212140298029032a0e0401383db0aea106e17780d18582011c06843db9baa0f6c31f90d70fb20f543594381930602dc47e80df257a0aac32982ed06221fdc2858241282e01546d8427194860b046f8906b04c2117c23390811f8a106c138813504b109c605b80df05561afc34a82ef21050996840875b01be23f42a082ab08e10986902854281431cbc39891e10141097e15580de84b30bbc370425784ae096412f8de32022406413c8a0f205106be05281af1bb5097e12c82712021096612b85af04b2098412f42599be20994835425784ae40447d4826b2031095e12b83811f89095e12c825720d516be01f94d90ebd168629580291812301c2cf919527c62fe22c7c2970eb5160e53c8a7b0ee629da2bad37d0f4115c63ad9195066d15a695e875b1bbe4db22a9c365130649aa252c72b0949154646b851307462be22a1c58f0d0515063a289830d3d148e177921e89531b2c36886c50032108223cc65b0d1611e423f405380a612a429c86e480a71d7c2428053076a148a295d425165111fe23f875e8a47014c3678053091e12863af84850a461282293c0190d964af2291c64d0a13115c22f44d3954601dc5b744bd835e069c2cd44a99306121402984a18a6e1d143ad448fa87e122e24587790eee2e02245cb7d090f1dd45bf44858442089452140118cb62304afc82e3002211e223fca43101e3dba23cc2250d461082234c2210da20064362845f05de0b8ca8387350e6e1a048f1445785de290a028c0510232044c74244558c5e14da0ffc1ff0519110629280192579105632c8695046a139c15582d920f640cc31e86af10f60f548a4960f1c26099475794bf1be1014e3708053082a1b7220cd2d30b06) (ReplayFast.packedGroup 6 0x47404642c983060b221f2d5cf1089070e47e81c287b7153c43643bd807a10f21d7c5911add0b4e16984fe875b1c4c94c43ab93ba129a1d4c3ed0ab90e6e11d884a85c300a41704243a3f6090c21f439789ae148488492d125290e560c194c08727331c3b98cc487234854a2d40f78eae1d1444e8c3c808f23f43ab85e5052e13a49f58d77008e03dc297438180f613d21b4cc7300522d2a1b2cb2100522f0a17cc2cb05f10d7e5df802916390d662cf942c869f11740ef42e38556111433683fc85c30eac1c88395165d03b60df80ec8537386c61f42938f7a45e4483428182a64944aa7420982a6494445342018b6205541d3883083d3060c25b8382833b1c540c1838282134074513409fa4e6027a05cc1c716a1027e04f9237017208242de8109033a2a840148af8833b042404f80b90b7a48dc10082090a7646cc1ef819d005202d46de8aac833b042404f80b90b0a48dc1048a990eea3ddc55141578bca0a5c23b95828213027c05c85bd0b3a161c2c292370402082429d91b307be0424149819d005217c40ab8bc11236223487183a307fe0e141218c0a833b02e42de8585246e08041048b67163e3d145ad8749033a2e0c5c0419d88162f9c43c4109813e02e42de92370402082429d91b307be02c40ce8029016a04241fe80db052e1d5c3798041111607145d84109817216f42ce9237040208241ef9617006e04240ab85f1005209c472486f727820b0c16885bf1885067604f80b90b7a161491b8201041214ec8d98be3033a0ff406d84f1052e45343ab864b053607a40818547050107a63ba81e88537036c1b2806505c107a65ae8b7b1e8a2c820cec09f0a7646cc05c85bd0b3a161c2c29237040208245f19617006e07a40818b1916be056437b83a70bf205cc0ce87090e16552a0f4cb8307be0a6c0f4877516f507a637b81730bf20eb43ba8b6f2a9e0674ab5890b24d20ffc3d787fd03d20d64598831b18450a6e3ba8b20821304240204281a46e08041048b1902e617e45f18b5f16a202e42ce829b16d2514438487410f921f3c2be88ad091a1d941408b60852702d45bc42818d6a1062117d0fd045d027e910809e82d31bcc37f93e3119d04ce0df817305c504263938234813f027c003896a813f2f8c90485390b66027c26b80e8813f25ac29c8169241216cc2c28be307be027c081810902660a0457c8d2115cd0a060ab8185109e1f0c1cb81d5038a031c6478c9109e211cc533848d00ee146c4b74185892e241c23986408267040cb0b92e30e9201bc05887570de604cc5068acf15f104ce0ab8907109e0d4c3e181d501960a4c53c8a7b05021c240d093c11eca12b41688f3e8213161c2c28b5f1532287c5b38b610a3613741d7839b165246f45a3409f92d614e40b492090b0e16145f18029013e2db45138aa116e6146c08483a907262cbc8de8b4c821300a455092090b662de429c80b102b23ca204fc02912d614e40b492090b0a027c3ba80a71545027e04f802912d614e40b492090b660eb40848a1d0266233c936878f01623ffc50d815909f104264b5853902d248242c280a7075a2f8c0848775005248242d9853916ea146c058954f1e5104260148184813f00a44b5853902d248242d985870b0a15fc6128be32c2e525c97184db013e04243ba8aa2821300a408480b100521dd45b7954f16ea134c28d8dbe813f37cc14b92db013e00541a243138e820efa182d0731032399a17cc2d11f8d0b8e2d2839702ae238216cca670052287215dca330052285a149ca7100522882140c28114190a0eac390e285030e9c53c4271874e2f02132c1bf176109866e28f7d04ea3d1a12ccb8928462fe212bcdc7119a38ea117c22f283a31da117c8d5045d09065738411155907ce9ab81f2846b05cc0df85f102ae4704299422fa6162e9210dc157278e14ca10cc0290816102458a41b3863a424a0c2c77516dd04ce01481098eea28a2081c0b50905037e41587f481bb06542a140d18052122a039ccbf0ee632f2029c0531241019636b8019044a148a02dc14d064901561828bbe80a700a44e64051830a5812013c5830052123a008c011004e0bac521866504461d7c3268470804f1b744c180110dba198411184708023004412a80530052009c815901100aa1c8c03280512052016c1718e5514ae0b2c75480730f11016e8148635050e0a2c22f84672032404412a805a80cb01543918027205640440298029002209540328e550596014481480730ada1e248138ea91ec2273c06e40738c6a037a02ac02720564044029802900220954068805505c639541658073205218d480c8a570e563aa43c480df8fee1fd43ed885d280a19ba039d02b2022395416582c100a600a412a82831bc6044c039405b826200ac80680df05660be41b4902c80ab0344013902b00a600a4008825500aa016c37286dd02660a1c015845f05f2037e808900d05663aa43c087ec80b7009c808801104aa0a0c7d483f108be016c273834e81a3009c80880530052004402a806505c60b0472a828320521b9436e901905e21cac75481090a7a29e2032c0272056404402980290022095402890290c6a08d4032900d05661a5c149407386321fd442e803480cb02dc16c857080bb04dc37240358d621854359402780ba1b7401a82e30d1e009a02ec0110cfa00d41608649090a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef43ab91790bca0e64239959883e700cc2e281f308fa07ee1f48689038a17bc2cf93e302ba441c37987bd226e21d48bc88630b2a0e649ae84730a2e13120f9c1c3020a059c0e283e908fa05c601483590bde057488387bd226e45e4431839926ba11cc6838170838748540e141dd8b8a0746223928c8387180c0b381850066070c0a180268387059c01980290386572c4518a7b14ba22ac35a95c68387059c0e280330bde17cc0148359011e233c53d85470e820fa40ae81c314ba445c408881322f21f0441e839903ba134423980c709dd070e0b489da830b0ec41fe8c0f0021011e33e95e2804712042a4868924a21bfc023802323de21420b8ca732b3d023e2e281f902fe4c3c0da808f004652c40e481888047008c236895882db05fc0fc91030c020b24a4083e482cf57dc0194157973629b20a8ca630ee6299205ac009002a020a02cc3e90021011e38984908067180c05a8047042a01640b38157050605440aa8ecb016255ec25980330a2e10143c7415182ce011c0ab828300b2180c05a8029042a2b64259815115cd059e02c8603016a011c10a815702ce12cc0b6416780b21c4430180b5008e0854259818482af016430180b5008e1eda02cc603016a00a4023815702ce16ac0aa8171004e102c02c84370f5e516c89b961701ee01ba0b8c16702ae180c05a8029008e08542f79191004e516c0e28c2907d234ac28f8543263201ca0b3c1570052011c2044157808e02d40b3815702da05c407e874902aa00a4b0b875708fa01bc379829301ed05c63018029042a297407e893c82db16ac2f780330a2e05b442781fa82db00a41a987c300b24934631415782ce02d401480470bde283457d8ad904121224573961702ae01bc42787c301ed059e30180b5008e08540c591910e2a06140f9816d0b6e09440e886ff02ce49420b6c02904121c540588d250386324c10381711732219437991e525e605b45fc42078a3e147464792631921070e2f7924d18521ef428b81c283e716ac38a802905b205a49798875148201d41d18f5a830b00a410485ef141a2b9ca3d87bd226e45e44318c2d15e621d437986ff145a2bd20b3d25723de1402023d21126fa059c02385ab0bde180c0aa81f3030a0fec008875f07d21bcc103817500b20e348f283531c32219444d801d25661bfc38185172c761b942fd866b12d226e44db8196840f0fec3af86f30c0600441f48c6f131a262c3b98c6d0dfe1be400e8b990a3e081c632418583e6011c0aa81670b5617bc01b80f70f7a44dc8f2917910c601640b692b3185a145c0c2887706721dcc5fb931918f90ce65fa931918f507ce02385ab016a17bc0f98059086e1ebc8f28a6f0cee21943b992b314da145c0fdc877030907ce0238167016a17bc5328a5b0ee649346148a630f7a145c43b81c3a2f206120b3c42514d2180c01b83f30022001c47a412381ea117a08dc0b11b75011e0fd804681ef0fcc4ae4047a422011c1bf8047016a17bc30183e9002203dc08d860307d2004405a85ef0e821dcc1fd803710ee284c1fa8ae30896059c90140f78c060fa40088047016a17bc07b811b942a0fec01b844b226e218c61692cf160503de212860307d2004402380b50bde1dcc07b847511f6284c1fd8007006e112c89b8863185a2c040f985b50f0e4e240c340f7831610942a486010b6e1c5454191a1070a0d5c70a4047816a180c00e815d008e239c50580f707f61d7c0e186f318a62ba207bc415015a0042023c01d02ba167c2a385ef0be607141f4804728f64e9c3dc87bd226e2c3c8bc88630e820e649ae87ab08e6145c08d40478c060fa4008801d02ba167c05a85ef07f6001ca3d93e3226e1bcc431935d0a2e011a05ac5150bde00a40ca80b5082e16ac0aa841b039a1d2407b840b00b21ebc8f2913710ca4acc28b83392c2e01bc1f981d5018e048c278839308f6146403943398bde16ac19c40f7832a02d420b841b0b5617bc07e80f7067301643d791e50cee21949598517030b061423e40f7832a02d420b841b01fa02c4014898f132214f407b8419224a01bc05f833917dd106e301802908aa106c205843728b500ce2d5802902e230a4019441b8052106c21b89a71352106220dc0291322263c20c4417816a0654014840915b210ac3a48029041223b4475853d232a055c3ab8419224a0f7c42786f300de2af4401957107160d720abc749005203f410487572b422bd2019c8650066318a05ac1950c06062c4a9843d032a17bc301802902ae516c22a924d18521ef48bc80b52a6e0e4a05ac5170052146403985cf030a11ec05a4157832a10f420b88a3087e106c0ab859688ab00a403783fd08830fcc008443f887e11f429e8184887f17bc014884f0cee1f0c431924d256614646474417a4a255ec20b41578a6254dc0ab91dc8837180c01480191922271420d443d832a00a447588ed081210ac92791910e9224aa215c0290c06065420488ed11d62b9c20dc3e900220ff420cc53d01b60a5c4b844178dfe04aa091c1230b12490a20ac3e907e62b1a205cc770ee631d2204caf90ee62bea103c2070eb50fd6587840f15c5095612a8550811b23f404641c383861d6a169c2cb05a50fc61d095868507579c1414071813e01c21f7c7450969020e0418162858f162c163412b91fa172a044c0890255047604f92bc811b) (q (ReplayFast.packedGroup 6 0x51b4015856b0e061d6c29b87470dba1b840be851707d231b40a1822d193d011ea3683fb26ea0474069801108c657f40c28217284e119c22f8429041a3ffc1f481f3136a31ac5da8c3f0f8e19dc933801d0a9215ac38185b90eb64af4af18207008e292c11b81a3280106161fd801108c651b49ba86f30ee600ac2f785a90ad61c0c29b86dd0dc219ac28b860710ca206c1f4896918dd034e1fd845f0852118c9ba946d07fe04740b482392bfa071c0c28b4d124e2e049dd870d241e1d043e387cf244a22b41e18765051e1ad416f880f0dba1934069418583861dcc0c2405980b232c211ccb210ab62c7208ec3fb0ebd0066549852d0032047210bc0591965082e2dc879b271253643394207a7121e1c1724205944e008c54441fb811608120f9cc6b071e32c2023c9b3136a011c0cb41eb8e821c3420041db8e121cb20e1cb4f23762c820c2d1bb169505a65ae885b16b5059e1b78a6081ef098407b8dc104f63d4a0abd1b725b904b62d2855881ff305c0118b2e81ef0984137826d1b95023e1509141019a06da046cf4906663d2a015c0f7003a00ac1fd875b0ebe1d14379870513061b9428b89088057180c047808d006e032c09681bf020a00742cf83df000e223ca43815d0de6145c015875701fe0a5a096d37d28da03dc0118603028604b401b83fb00b104b601180f728da4df40a181c516e2023400e80cb07d604b4a43851d1799050e3158bb6825b032c1f98e4881ef4df430180f700d6082c1f7812d08be03cc047412d81ee00740ae808d020a001c1fd802b006e1f9c15c8973259a11ac86e818681ef00740ae860300460234082820d016252a4015c105006e032c70f823f005609a2079d5fd0ebe1bf429b86dd0d1623bc176829d08de11aa066c015185d023e0378010811b4df4a36808d019a0074046808f032a231c462815d01e624fc505846b0e8e03dc52d810782f6174430240f7918e23142358747158a001c3ad40f380d65172066c19502ad023e01181951461023600e808d28da06540e283e9274e2a348d3806b02a1023604685c5003a167c301819507d205a40fd801125364bcc0039311047230ea046c0b1003a167c0118603032a08340ca94a902ba05a49f18ecb25e61cd41a5914b1d8101cea7e81af036101be1f9803680670d2c7604023820e04b40f5812d039a041c01181670052275c4ea80332a2e331a019c0730052059c09681070e92073430084cf09a2008c0378cd30b5200cc4ea85ef0a3a181c430883f011e023465f4073820e008c0668167006600a407b80f3003207ac0394107825a19b40968107020a01bc01181670052334c666815d0dee2e6428f851d2c2e32fc1cb8cc6825b03340b3802900de180c1c84107825a19b4014803302ce008c037812d020e16a46668a7b24ce1bdc2ea867718ee224c4b4866b187904b606681670066180c01484550286299a083ccd31c2e29e207bc60300de03340b380330052516c3088a6681e707ac079408f825a4ffa039c9d5020d01be0118167005201cc03795f50e9203f4666815d2ace1d5c7028cbe80e700cc0118167005201bcafa84b114f501be0198023019a059c01489a703ba3262011c167006600a43b9808f00de008c4e8808c804700cc047806f2aba059c06685b902fe1804286925108da057c01187490689008e01489a7004501be014803302ce03343b08773011e06142dc854902fe18042f781c3192e01cca4689d1039a1d249d0961710be17ac037886110c6134441f913701ee054c8e785650df607cc24984e10726292c27e86da830b06140e1c0fd134e070a0c2c603004e52344e882fa811f061404781050ee61d840668167005211f40ed8c970e92585c3ab83970de60e4c0ae8c5283b7559c0c2c18502ce00a404787610bde11f40ed807310be585c431806f226e081a0edc749039a23f43ab86f90dfa10d49b2836b0a6e49520c2c08f0ec203340b380330c0600a44d389a928b6324c64785c50a3e11540ae8b99261a1bcc23981da811f180c0198167019a1d8404781850ec200cc0bf81670c06085c01381f92231085e3a48167006600a425888c9099106160b38603006603343b0808f030a12c4013418588fa180c0198167019a1d84047874902fe23f40c2800f00420d120c2c6030066059c0668761011e1d243ab86fd0de646541ef80292c2e01bc47e8359039a18042f78185058e4cbc0ae8a410ab208ac427880306ba0d6c1c5831b234a2972047c029134e023a103c15d01ed07ce2a4883a83b7495c3ab875f032e4bac16e86810ca106160198167019a180c258808e82e3259c01b408f8052516c04782d8820f0bec53d40f3993203cc53d40cd819a059c014810713a21dcc90a89d4820f496c0198029019a059cae88603063a061415581c50bde27543a0911711562044409881522f21f0408382d724a1041e01488b5042e088c11385ef0be6272415c854702ba28b42ec8ef31e3e1bd434c86590c31033690a803302e216e430181670052070c0f98027019a023403940cd87d207142f780290b4e147c616886110c6219441f9137104251ec0ed8153018e1594ac8847307264bbc2468107095e140c33580cc83e700cc0b381710386523417d41c38dfe14348f7846d08d505c690a81c3020a059c0e285ef03e625841f4859f27c6057488381710de6) (ReplayFast.packedGroup 6 0x18dca9d413f8c6e14f407884830442071c09d813f03f201640ca936d08e21d744a983f8827f14f40788221027e07bc2148832827f14f409f80d50835120e022803f0279106e028887c87db1e9424142ab85560fb216ac2ab05a900de20d8036808f011c01b44558556115220cc419006d12061558df2855b0aac156447f85564b3220bc2ab082d11ee15593aa88f3548401b447591de00da0a7c2ab029d11ce15593ce88e30aac62342038556080a0bbc2ab02ed11be15584de81330aac04c446d855635da235c2ab1c6d11a61558dc288cf0aac2754463938600da22fc2ab0d391176155889688b70aac7b740bf855602fa22bc2ab269d112e1558ee4866f0aac19b44498556294a21fc2ab21a910f6155933c88570aac5654429855644fa061c2ab01850f5e15583d687fb0aac8ab42dd85ba00da16dc2db006d0a7614e803681af035c01b42a985560aa21fcc2ab07f9036e06d803687db4b344d090de85f30fb4ae6426788061f348b7422384ce0be4111433d85ca011c7b742e587ee001c19e819505ca001c023803707ee0fe41a48f4b058a3e5a1a4c047006e0fdc003846508560fe41a48428885714147ff80328853001c6988d33008e00dc0468f49066a3d5c3aa93cf030d0d26162834906623b548e38f8a87f33dcc7a385630662130219ec047006e4f74319964285cb001c56242d19a060b92148c2911f663efc19a8fb481bb03741fc406f867a0834168806e884b3b9c77083671db5108669793e8883f1a8c197404b91fa012a20dc8fd1f35055e47e8156883323f420c407d91fa01f220bc8fd089103be47e80ee823f23f408f40a991fa02a220ac8fd092503e647e80f8812f23f404b436b91fa0daa200c8fd12190fee47e842087eb23f443543eb91fa1402044c8fd01110f9647e846a87c323f44b843c391fa16321d7c8fd23c50e9647e8d7082b723f40ad439991fa0eba131c8fd04c50e5e47e8884810723f4041439591fa28d209dc8fd02750e4647e83e0870b23f4a69437f91fa2ada1bac8fd083d0dce47e895486bb23f4af1435b91fa2f92190c8fd06410d6647e91d2831b23f40c6435791fa52c21aac8fd1bb10d4e47e879681cf23f4073419791fa065a1a7c8fd11390d1647e9154867723f48db433991fa2222197c8fd0c61009647e802486030f1c1e2862685f7011c33442e5a8761b7216fc38b074a31d216cc85307160e741d18ad885af43c4927909085a70844019c03305a60d241ba42d39f320d547a5408d85a615e404642d39d923b2c1988ec0806700cc76c42c991ae144c60542c7858e2ca41c58b46858f0e741c48b24857309ac13b8dcc855f0a6c6a88d9b067e361214dc29b1626358a14dc3310696364214bc2971d060cfc739429786620d2c73d42939c2a4a6c05842918522413c198904485230d2c19f903a84df079413082b3057e361a128c25104c20ccc1698efa84c30c0472c4251848a0acc15f83331cc9093e78482cb1c51090e12781e4847f07941218333047d089e1138251212a0d048604251844e0d3419990a8849f090c19a908b1d220ac482d4243a0ca39e41589042847f091478142279e823c7c19a8f2a8447400413382c3210908362f09065058639e2100c5ab123507f696a94c2831f515468c40b59a8e35741598d4a80df0b1473240539aea0adc1b981fd1d060cfc72340219fba401419a8fec801f02d411f8053001e093c49c400f847e02d448a823f016a09444c7817b031e274401089a7041a014c1f4800f0c0a05744e44021847e02d4128898f031e27440298221044e2454011893902f6003c4e4859f02ba00844ea91af07fe181419d916c804324540ae8023127205ec20986052c2e01ba007c00f016a08fc48a8053004624e4128898f031e274411082270dfe58bc121829b13a9003e05a823f122a014c011893904a2263c0c789d10c0600840078223044e058c104820f04023b241b38ec284a302d411f818f13a2014c30182210042003c11395cf11d616ac48a81630412008c2f78939041e3e147648ec107be0cc448d420d87fe10448d789d4831f08fc02980b50ee6275498280b500a6083411f82511272063c47583a70442088c113898f098e3e0c1b3820084a308fc05a824f00a5083605a823f00a60834127c0231229083605a823f1272014c3b989d5041a263c8dd866d134d090e8da815325fa0f7c197423f80a61de43bb802912520f8c492423993ca116a100c0b511d6245411c820113a108e605a89150042003c0b188eb127e49444e4405380a6027c11082250579014e02980b5816a001c2328047006e0894110834e816b011c01b822504420aba00bc017010e06c4009c8fd002602d2116c17526e5085e175837c841b1c741ca4207874a30220f9cc9700522d6a0e3c0d52289070e5c48029162104de12781c7013e16e40c1871f0c4a0e141c183c529f206dc91e845d038618042ed8d43042204dc27641c7a84e070e2dc854903061c7c525859b0cc61b720c2cd1528ad00ce0198eca82fb108c1484143808e090a08ec33f1e9503ce2dc81612a39011e0ca83fb0f52011c1fd875f0dfa57f407985bd0033006487240f3808e0fec3af86f908be52a4079820c81a719fcad74071944e00ac5444047808e01664968070808f0fec08e845f07fe4dd4231842901a657f402380590022))) (q (ReplayFast.packedGroup 6 0x3f947f0863b008e027c002839d04ee37440898315020a0442089c69712661fd2002c34705b60a446ba8fe51fc218ec0028fa51fc2044c43d83d522921fe43f683111d4611341798fd8800b3f8434b811310f60f5414f91490ff208741888005071208f2089d0f31fc104460888f48819f133400183471fc2011c04f82cd1aea033c7f1811704ce0f543fc8315020a044c7a481111ba1099e34a8fe50c761aba08bc4591ae9033e00180cf1fca3f7c3948d7504f2011c39a84590e32302a067c3471aea000c7f080471fca027c16684590e4e1b640108117006a220444183d510aa450c3fc877f019e0c6401182771e92513c6e84003800607a41a3826706a20cc41a582cd20d2011c17c8297013e044c7c681111bf90a5e31f826b28121f5c8a18031052d0be631f826b28121f5c8a18031020a0a5e1878029019d000e1a3826706a20b6c14886971aea09ac31f891910f621fc8a4913b21ae000c10e426786620d2c6ba82c5215107a614b82f8824f19146ed40739aae362c1988d94805b07ac0168073008e07a47ff800f088e099a016c0470dfa07a40f5800f024e2664a7e81af046e00b4004943b088e110c1da82fc857300a41ef93e304ca223a093c0470de607ac37f812f03d23ffc0938599034e068c0c090bd1af650ec15c412f83c606640148bf90932301a093c1e91ffe011c0078447088608bc097812704fb293c41c4127808e07a4007844708861bf437f85c503d609f41e08127217a16441d783992a0a0a7417e412f9b12364c1988d54824f011c37f83c103d607a4a1d81a9001e111c221809f04220ed418182fd024e04bc24a41e98ba607a21bfd4fd035e06da1b8d09115a2584a1b6c77706c90c7e6998d3d066234e2185c18b00b50be672283351ca504460d48214821704440858da485730e6c15c884c84eb027c108808c83c72c440628b2883bb0db40ee92931ba507760f181dd04ea3f0a157c9dd055d04767cc811d1f050b8e95991e704590ad6014829588fa3322140c5fd0a0d09ee19d8b8284cf08bc221849c83bb09ec0f141d7818a2d920ccc09f171a03146044121879611aa084c3ab065d03160cc80c50242042401483e30eee2d3a0ccc1d7018b027c062930501a10316a38819904ce04841cf80c50806475c3bb80290501066606283b1260a06640ee81e9801e1c542e295cb07ca4a6c85e8a930c3a1d1c14e86c5056a510414a86e107b645040f44267824200a43bb9305154507ae007815a8243111406283b107f2048404f810906d200a4007854516ee3d1454f89db07ca1d5414e852882430424222809f06d24c140908029013e121a0ccc0c507620dc2090c029013e2df2062c1eb0332482c0ee8199024207ac06287150306099c2b385c5238600a404f85d311c611bc596839d003d031609081eb03060664014800f0eee1de490582e30b8a1c544ed91c304ce031432286610ba61be4471846f16620e741158d511aa61052171c0291701099ead6838283d70664090810903ae027c22283690052003c3bb8b4f235e0f141bf41d7821200a4222809f06d21de45a6419983ae048415f819900521de45ad41d7833200a40e3c77716b90666014809f16b1048604f8121038e0484014877716ba1d0c3bc812102120f8c9818c6c8243042409081d70ef200a40cc920b2c5e2d320ccc09f0331075e0908109088a027c1b4920b033303f40684121824207840148445013e083c54f8b7701620e7c0ac8eca82430424014800f0eee1de40908b4f12462d32090c02902121ddc090920b15460e7c90b84a28243075c5a44109824200a40cc877702122a8c0f58b3103ba084e007839482130e240cc812103ba1ddc08480290ba60a048ec8b5c83d706643bb81210052084c0f58a2884270f7c0cc87770242101c014830d2b9a155c40e88230b9a44b4add886910be557c5ba94d716dd07ae09081dd0212003c20c4199824204241c48029013e0f7c5bf81eb0331057e0af802482430424014809f07c604845be91bb0333174c5ac412187c604240bd80290ef2174c5ad8d1d02421f22084c21306e240741338389063e1ddc1b882130212101c07e81990052003c1ef88a3072a2dbc59886e3060e1e32133c31f06e20b8c13392172b710b8e1b88213203a0c7c3bb80291545099e0cc821301fa0dc20ccc371063e00a40cc421385c6077604f80d082130f7c18f8779071205ec203830b04ce0be42ab881d1046173489688692abe03841d481092b76217c0ee83e3193e442465341dd805240745b6910916e504261d48213063e0c2c0bd83df0712099c3bc800f021207745364109805204221d4c31f0eee00a4514831f080e0c2c17c881d225a557c070882310d20f7c2ab85cd0eee56ec42f83a900522dd21d4c02922122dba109c30b07120784222809f04263dca185c31f0ef20c2c1d4830b00520f8c51343a980521ddc514431f85c60c7c014809f16fd0dc622283f886070d542218302863f1c343b0838902f6101c222809f07f2034418f912d100a46742e3955f06e2175c070823b0eca1ad41aac2ff078e0c0a18fc029013e003c22283f901fa2ddc40e87ad07520c7c5968395153d0afe00781dc83df32540e3c02916b1034e0698344827f0c8c84582bf1ce104f631184d906a903c629e80f1027e036c09e9595027e1e6c3d1413f827e) (q (ReplayFast.packedGroup 6 0x67e78a83351e0d064e09f834d048a3bea0c7c1e50486361c15984f704c106360c68e7b06663a0a0c6c34d068239ca025d1f3009502f600580bd031e0914159818d1d21063e00580bd0646388c0c6c34d03c902f615882cb20b602f478181e5066a410c0a58247009218dc364816b0356472205ec34d209502ce05e80b3100105f619d817b80ca1da2060c0c1224d059e38186fb026e0cba028c39100a1055e04f802928b60f7c01185ef02ae1dcc3a08bc108224bf430287b9226e15cc2bd919d10c60eda0abc02300520f7c379836519a64f0c2d482b90a2e258437087030df614da0a8c09f0052516c1ef81510046102c017822f0ee622dc1b241518052027c1ef8c7319a2445c18e9525102100be0118029178231d401788b6828706341c3413d981200a4596412d8052082208dc51f0a3a2d7c6f28b60820f0b8416f8c0b071e2fba07ec3cb07f10336108803f807e302204cd45f2782123a01cc0390a3e32da015c02b14f501d604f83f90422138ca4b4071805629ec0148a28805f00bc6f08bc1081a31d2017cde1192d00ae02c802b00521ddc512402b80ea233c038802b00b229dc3b08027005e084450f82bb02ba02645338749019a29742098106819b1714ae592a911c6033453a40998056016401782bb143e29dc03a88cf0b3e01c43b080270e82277c0cf93e280eb01c401580590ec2009c07e829914ce29740178a1f23620aea038c02b00b223243b080270a8a00ac506876100b2009c467815900e24bcc39a8a410d120e8c0528075023501c601580590de600bc0158a0d119e01c41ef8a330082287a038c02b141a233c0ac805914ee17b43af86f3025a211c896807114664be48ca8a6680e300ac02c802e8057011c01580710c06004422083e726fa2872038c07100b22892038c02b008e0164220402b80e2027c1fb800700562b1404c402b85ca003c03887610ee600ac0ad8a26805701ac1fb802b10ee05445368437142502665088a2502ce29aa038c09900e2003c2a2409980e252d40238099144a2a24220800707ee29ac3a0806b144a29ac02383f314c248a4a158a3681331d8403894b50b72011c04c877300d6289c1028151088228e41fb817b14da0d240c94071827a4f7c0388773027a233c5128a89008e110400382e507ee29ac613817d14c104f6023814302ae4f7c469813d0881055e0a193df1449050e0238603005622e49be8a1d07ce004409ec39505c9045e1f98046803b007457a8029153900167ea8d4f0009039e01d80430361024621794e08113024404480e68223187409e410f8846050a085c10f021504362d2822c81d7089408840d385aa2662041c743001e0d649d086e90aa901e6007808280eb01d403c40ad9ad63dec74f810d1b9100fe0118b288017045c01f80d30892002c238809f07be10ac37980eb047e08f411d815701ea02b42254157831e0a0c667811916ce2f0415681bf2c3a332a075c0bf0c9a088437483d707fa219c1e2912b0a9202642c0858701d6105201fc0d308e202fc215864d044200fc128821d0dd20ff413f824b065e074c895854902ae02620e9c64d01a610ac238803f04a21ba4110821d017e0ff4125832f04fe0ddc39d857f02af160442b86dc807f045c224800b049e034c11e823b0892002c0f4803f017e027c215864d044203d414182ad15fe0aa40ab81d3031e2d9c2378c7519960464669815d1782104c77b423d8892002c48b80bf22520f1c21183f8847702fc11e827f039907a611d821d03d208f639184490016245c069823d049f0f1c05682a8847b0e841c7809f07be0df407a83f1019e2d1c1568ba51b7a31c210ec0d308e210ac326825107ae0ff41e29147043a0264895421d889202fc01f94aa83d31124005891701a608ec04f83df022e02b415483f7078e0df414182ad031e2d9c6678c75199604640ae8363116e2f020c7c02907122d3208ccb670046333a056c4490016044c00684710d4e2bfc1568099132e0f440568118822f02fc11083c281a7034c224800b08e20794089818f043a045c9be80c30bd5034e224800b08e20794089818f043a045c326822101a617ac353827b0185034e238844900160794089818f043a045c01f8637017e027c11081e904ae17ac35380d32a76009a10ecd171302365a0f4c1e9013e083c078821483d3112401f8471013e10ac0f281b1283607a42c085850b8a16e457f8755000e11a43b5848f01a2517c0ae824f1e5507a6224803f085606c4003842b089200fc0db817f036218dc238809f2a7608420e9c28b039b0bac36e4117822e1124006800b039a0f44056c0ad03a5073623881e48233046404f83f9041e0f44b21411788e2045c0f24119839a0fe208bc3d107f1044632d841e81bf0e841c780ce81ab31cc5a38ba528221ef48bc8a2d18e1033e6398023168d00be53b8023143d004e01483a1073e2a82002c003059a001400980cf01aa04c47a4402184aa0b22009c003002600846e8800505360d1c6ba8277023217847f093af02220fe43a483c707a213947ec8fdb089a00bc06f83168223000c7a48007068d035623f80b7275d004e1a3829b059a001400980030bc1004e0078111026a004c06a84e308024ebc0a485eb02270f4c19b411188fe1f9c67d84e70ce5033e6ba82b7000b0d1c06781e905b60a446ba82cd0006) (ReplayFast.packedGroup 6 0x334420781ee831f003c94d87350e1e0d3a0c2d25907f1051637d8703065d047622e84e881a7051411340bd8016047406980bc82f7027c0eb835e82e303145e74049809220020b4c2cd079626aa0b0c09f0545057e0148b2d163a0c340fc8a24827f090c13781e5031e0cd4165813e828b064c159814481a70f2c069415b8052057414a415784b20314a108b86827717140bf837e81df039c0e38b5081cf03bca3680e681df24440ad8b2700d62d140238195143a0c2419e804704560e2c7e140e780b205a206fc09f023202a41d38755004607bc06f80e71bda3ffc0d980ce81cf027c054802302320e9c3aa800f19a21c247b281030df64e841ae40df87f200e2054ca9900462bda033c64501b600e41fc87551002007c03390df002e02049058e170505020604f80d102320e9c06f85d502cd019e300819b002f00e43aa83f9013e005c2c085930bb61a340338081021202540dc81b7026a22f2040c03907f219f434685db001e0a941ad847680cf02041e58184802f005c40080390eaa0fe400783cb054a063433e835b2aae02c4175953c802f00e43aa83f90c8a003c04f801706e60a94068848f0cfa0d6ca2f815d2aae0bac142809502620fac134401780721d541fc864501b6003c04f801f021202541428661002e01e402181a3035603bc1b980a9054e019a03cc0db02ca0ccc9d788670dd213946068704802f02540079327002e039c03c835311e6052c1ee82f30281042610781de81b71524acb40678d1a019a05cc1a9000501ce03981c504c901ce05c8b18807301cc01c878e80e701cc2e98047013e0344a2d848f038a00e4018815307be1d5c39f874529f2036c6698ccf178217dc2f7841125fa181400187b90aee15ec0bc8211225a20348ce87ab020a079c1df876509f6039206dc04700e600e42e980310eae1d14a7c8005013e034400780db0212517c33985b90c8e14f459d81370449042604f80d128b60424247412b87be4e9a06dc04700e600e42e980310eae1d14a7c80050bca027c068945b091e071400783df09da031c1d985fb28be065c2dc8c4880e7027c023848f0046034408c80391cee174c018800f0eae47bc3a2832129f235d403981970cbe198432e867d0a86081c620839b077a1082039c09f008e123c01180d100721d5c3a2800f23de0c8465d85d3006253e408c8cd10e1219ac32386850a86081c7b2945f0ce6059c210807b1ba6381c19f8df68073174c0188047001e027c1ef875500e6031c16d8043134204ac068848f28b6071401c86010232437c1d9813b28be15842af8a4b06b6036c36c934281b71b8435084e88073027c023812b01a200c403989a100861d542e982a10c8a003c06d802704220c7c86f95ff0bd6135c08888f30bf6081419783eb00721b9c1ba843881b7036c039412b80e61d5416d8645001e1b3c03e4073806201cc2f38149105213ba05dc00f01f101ce01885d30542011c4d5812b0b26164405d85ff0c0250a4221807282571d54322800f025605340ab84cf2b2e17aa0abc09f008e123c06886f30ba600c40a9800f02ae333c0af8151071e0da20afc09f01a2011c007803102a6174c2478157199e1a9c150864502be198433d83d90cfa04dc2108cbb0a86081c1c0816682bf0fac0c180bb81760e0a0a6c6450b16197415381bb072d04ae3aa8645001e05ec2c581bb067503060b0815e80630304018878e82131bdc2d193e2818300c400780c10d0a038e33e81970ead0306018809f008e05c4068945b091e0b3418d800f01c6074c10e80c10256517a071c031013e011c247817101a2516c02d82cd063646d4a2f80c1044210b4361832b001a330c3d140c1813e046401182070f2902ae10a8eca8063191400780310dd21d542298327015617fc8b181092a1d02ae023803110ce191422986e9064e1c144ee832b029a030418d809f07be038c10780d1091e516c0b381551d9609c41d380ab19a5059e2048af681c700c432284530dd20c9c023809f10ce1c144ee832b029a25e4060c00f013e04dc0b38c0d0b7206dc25f81110c02038a018c6450de6011c04f866b1af608f4068848f0eaa114ca2d81c500620304382945f0dce076c13a823f0306518421686c283b7027c0eac3df274e0462018c09f008e123c06894e7047604140468047013e0f7c10780230232334457b8155074e16c477181db0c7e224c44c9137110e07540d0803104da0c3a060c549008e114c0078c0d0b72091430091f302fe03040798a4b036e009404584be848b16e404f823f0306038c09b84bf036d08fe117844304f908f6487823d1356191400787430db21da414e833a847b1d0c007823d15fe1b04202876909ce520a11ec645001e0e1211dc09f042a0232116c00f001200541d28324844b027c221822f042212aa110c09f05a5030686f80c082c7058c0e940c1818226aa002c09f0009074e04f82150065016e166805b0616060c10e401380262d9c1d38a98833f027c01480c5163e1de41af411d844e04741658193833e20d205ec00b03ca02f40c9418d83a635ea08ec18d0c1d00161078003823a00140018f56843b027c1078032841b110c1178510840b027c1088e0083d3089422341d3837a539c3e285e105960ccca6141bd85860b147408331041906c60de8e42800b0d2c19a8004833f067c1a6833320d1)))) (q (q (ReplayFast.packedGroup 6 0x1c4240803f00ea34dc479403f80360fe41e3809f0dc20bc42138211015900ee05b81130036003c2a487030df60fe41e583c707a200ec3c38581132e025c27185fa807702dc12f955701d630f2016ce470c42388200dc03f0076006c1fb800b005a06340358ffe807f006c97982e4807703d417d861d08ae0f1c00d82e7018600541728877050a0a1c9f8811c80370fdc00382e508ca00ec01f8041003601348a0814f0ead013602981b3031901061fb80c305ca001c232803f09de00ec1768113021e0aa43ab81210c3a18a43828561031900fe01d93d905ce0a1422e86e08077030c31b804d09de02dc21f402b87a61d5a014d1af003900162e9802b00720abc73b8029000a00ec16683270c4a1bb437286dd0da2018425e80328077471c05c4005808e00ec00291c7043900ee014802b0072011c01f803b050e01040fb803d00a10106007805b03a60b9c044403f805225040158039008e00fc16681d3064a08b40068809014500fe6978421007a202404e4029805600a40238039051a00fc9138442807f011c083803f238e4e0c117897a807f011c0838039244e0832014c047005600e41468107013e00a48e3832703ba1bb405385428053011c01c809f007e00a4011811902c2429201fc047013e4854247403b805600e4023809f050e00ec02e82148077011c16d809f035202540b482cd04220c9417382e921e100ae023801d235e1d0c1779322803b00ec00cc09f002a006403180a9003a008c1ef80410162229c66480ab0056468c0678175001e086c3a480c707c100ae00783f90831007601f868b187a027c01f868b003a018c5b28015003202a4453802b00da2d7c28f832d2b6901b604f8b650bda16942e09335168e043417187af0daa046a01fc09f00c600544538019015202c401f83a30156027c00c8063007e00745b285ed001e106404f8b65002a02a41fc91a30202228c5a38b6111662d7a031c09f002a018c03680290a5602c400e839f02b2003c00a809f1d9608547848307083101b604f801500c60e7c014801d02b202c476580150d16027c61e821480c700a454f8777154500761f68b768033018c04f803b03d60054058820f003a1d242e9822b003205ec0af88a71d8202fc3ab4019802a02c41ef8019025a3b2a031c03b03d60054058809f07be04f40e181e302be00646038235157900760f58015013e0f7c00e813d0386078c0ab85ef02be578455e401d807607ac00a80b1013e0f7c0318029003204b400e81ef15ce2ec42f78200803b005401d80630052027c1ef801d19a22bdc1af821f1991007600a803b0162027c10781eb1d8e3b546938d2300c600a403983df003217bc0ec87b9226e44b4406886300da007457d8aad04824d743a0843306261eac05786970fda13cc26a406d8bde00a41ef85ab1a563d6c48d802b00f6228c5dd406382f6057c4538a9916d22c641d1849f16a100ee00a88768033006401d404180522bdc1d1838d027a31cc97988e30de616742db8cc900822efc08a821527c646440f7403b8052488401d820f00c600cc379820910ee3b04763826904d6174c097403b805200ea031c20f06850066007806305b21c5403685bd13260062036c0630f3600a40088233041214340368c07157a00fc5c481990be2167c076820f037e24fc0b981331c3e038476383ff27ae01a409c91af005501b601483a30152083c763827904ee3b4c5078db480c7005402c8010807702a41d1803e805b018c00ac5c50426063c036818306fe00ec00a809f0dfe0b9401683cb078a2004465816f287901b601d8015031e084c7ff8ad121220f2c1e2800d2c5a536437f82e50ba6027c06481650356056c0d1403b807600540c7816d03f20dc201dc21305ca063c37f8015027605fc2e2809f0076572c04784310ba60b5c04383cb01660704240806c810f44e40b7880080773ffc84885d3079611b44004015807606542e2800f002a00b40c48357029247ca00ac03b01de00540c782130ba602fc0c786f90dfa084c2e2800f15260b441fa8537054a0d543708129100100560c785c5002a060404381b7078220a428640ef807606540b68461005900ee10982e50075028640093af003e11cc19880b48077028401d85c51526063c109800f013e070423086ff0dfa1be41fa8147078214dc152843504a502862e28a93031e084c00782e507f21d5437e86f907ea14dc14e934280771714549821300760b9401680a1286610ec55240a1842600ec172818f005a04440bf9189035e078437c86fd0dfe0fe415f85c51526003c04f819d0326066c13e82c703da0d7429b80ef0dc100ee0dd818f042606bc050808d034e35ec15f800f013e01c413a91f3086a098c13e803b08a2033418484788143063c10981af0b8a003c0d281a9007a4d2418f80a10e761c3c37e835c828f063c37f8213013e17140e094fd042206e40a393a3005a061c2e9402d831e0fe4016411182fe18040c786ff0b8a003c01e934902d60eb40a48111068906ee10982e48367006c41493408357031410c836483472da45a384131631057e062836c81df1a042e9800f0b8a074410982e507be145c36c82ff051e0a7419783ef0636057c1f6935d10c220341dc80ee82bf027c1ef8b6503de057c11c419b813e00a401180cf19a207bc8d38cc883270b3c0148023019e) (q (ReplayFast.packedGroup 6 0x6e003800508c61b92009c0070026006c0828039000a027c37289ab08c604d414680272bd6037200bc09f07be333c0178016804f001c00980258072489a00dc007002600e49138013000e00e400d828d0026027c0038047003d006e009809f000e011c00d801f8a86001c04f8047007257ac00082108037004c04f8007008e123c0688755003600e4002800f07be024c04589ab00020dd40638211003e3924a2f85b9036a035c060401f800e011c04f85d301a2516c24780391782334c8d8934d18e9006e003801b002600e400289ab0dca14d40ff401b8026006c2ff8007008e008401c809f0eaa08547ca8f971e9634ec01a887f22761f6c25d8dc7014a126c3388f5f00be4fec9fc85850e3a541200dc007008e00e404f8543042a57aa009c007008e003c223801c800f004c00283f9000e077a009c7490eae00a41fb8013002a001404f801f10020324227801b0b1615244d091ad28be05940ae848e80370014400801f0e92004c00780250bce0f340e793af06660594050882900364a8c08f4025800a20043a483f7004a004c0158d4311e645dc013402b8e92001401483dd10020094009800f02de2b44381813706d500a63a48025000a0f141e48757003e200418093af134202841988c3d0c8a02d4013c749001e23cc2fd8414804b0fdc0128027078a1d442a68013002a00143ab801f0602028461e8067085e041a013c751000a0f743748756804b1d4431486250c3e004c00a8005001e177c0e7875706b6007c400801b00f1004e1fb8005003e009404f81090e9218040098d0901620aac26588770101004e002809f0212007c1808165019200a4227801302aa02a2012c0051001008e04f8ccf002a2bda00dc005274601240b54017963e03145b34001802e006c04f800501a2046410a80a9074e00047cb401b802e027c013800f0ba61b7424780d102320854a2d86b5004602a41d381c519a2006c38487411156040c1b4818b004a1d941ff81f10d961b142f4835a804b055404f88a923ca068403b93171975006e00283df27820ecc11484cc802f027c0688017013e0f7ca2f801b0ba6123c08c8d2128b5006e04f801728be009c04f83df091e2b3c08c4017813e180400285b9091e005c22a82ad0e9211ec4004017813e0344247802319a205fc07985b90a92180400785d30dba1b94a2d86b511560da409b8017041603ec0cb835b223a072c0e480252b360924ad181fa802f027c247802301a23344a2d86b511560da40bf80f30b721524300800f002e0a1c146824905ee026c19c837906f60a0200bc00f013e150c13982f70876093419c40058082006c0028015002e266401c81cd04e5006e00b8047013e001400a8543000a005400b8999013e00ac01f802d050e09cc07f8017008e00b44cc803f0056001400d817f00620a1c0fc809f04e603343bc813c80630bc417781f4805b00fc01d861b005a00ac00b8999008209cc0184041807e00ac00b8999050d00fe175801a8077019400d4031800a005400b804707be070c0f180c5037e302c9d38c06805b006c351800f028a1e3a015c017000a00544cc80388037001400a8017133200e436e4005800a485400280170ba62664023809f003a123c06880230152516c668836f06d225e421d894110ce037c33582170db9001600b80050162006c04f8047041e26640078877007257ac2a1828d03ee052c00187030df60d7200dc017001e1d0c3c78703053a05f2002c017008e2664002801d03d20872002c01b000a027c00b8047041e266401895eb260a005c4cc8047013e4d342a14005802e174c4cc8fff0009006e04f8017008e083c4cc808c802f006c1fc809f003600ec015801d0016005c068848f078e088c0169139007e555c03880cb008206f418485e11c8e39442a183610ec644a463b404183620c1201fc2f10d46027c00d803b00560074005801701a2123c1e38223005a44e40a986f3001e0f7c17586cb06fa051405882b50dbe0154516884f0f864bf45e0877306c900ee3368040805b006c1fc866d005a00ec015800b002e006c04f803f08be010402180198032056c2474043803600741e9802b0036003c04f93a10df6123c29b80cb2aae01c2016c0170056002c01d802d007600ac0058017007f01bc0fe403b803603f2015c01b0055005e00d8017005700ac1fc4017807e02dc089804300360fe4007803b07820d4c4d0800b08fe02c400a804b026a04c402684e508ce0f1cb108191020a44e40a986f3018e027caac9557187a0bac0a680172a02034406e80d5020e08ac27a896304ba3fac03f8ea4809b027c2ff85db19fa03a461e868d0a85012e01f803b0162003c05b811300860dd423f91190776012c2ed8c4e8097006c01f83f90086003c01d83c106a602dc23f89a1022623cc025814105e2555a025c0b7007e2684021801b07f2003c01d83c106a6044c47980b106ea11fc00a9119012a06b409386e48083006c1fc403f8016006c04f83f9078e00a4336803f0c8a1b7437282eb08ba096c1448542807f006c005803b07f20f2c1e380290cda1bcc05b8113018e003c38280db0dce00fc082853d0dc20bc417580d90096050c014809f01a2123ca2f815d01aa10940208ef11e1a0d9c783404184560b1418b8f1f1e723a5477c87f706ce015c2d6403f80360fe41e880b70226) (ReplayFast.packedGroup 5 0x2c023800080130014034800b008e027c1ef801306be05ec06280090e4600740118743026658c400c4009813e002c023801306be031466780150012006200ac17b013e0d7c0df812a8013000c0028a0f0011004e0018005141e489c0018005141e1b74368800b008e004c00a819f013e174c039848f0006001450786dd0d6a0f7c0048c3d0726517c03893a7010a2f02009c003000a283c37285170016011c04f8007033e003424781670ba630a4a2d400d800600145079226800b0014003c00b008e0f8c00e4005800a489c00280070013002c36e800305ba003c36586c506b617940cb864f09dd001e0058047000a000c003800181e20002003c00b0026027c02380d10ba6516c003945f0052123a002c00b008e000c324800504fe198459195f90d2200241689305009e004c99b8020800b000c324800b001e006c0028aff0e0a44ac2e986e7070a011c04f80d1091e001ca2d81c5004e0034221822f005637d400b4013808e007c009400d813e011c068945b28be001c2478383031600a400940058036002c023800f004a174c3aa800d0cfa051400285288057027c068840b06d1003604f848f01a21bcc00195f9167e082c006802102ce45040aa94ef02a100963a180030c92003c00d8005010601f200dc0030c92009400d800b008e027c3c780d1091e001ca2f85d328b607140138029838a17c404f83df03b24e9c3dc87bd19a6333c5e0880d22f21d0420883cf21ed009e04f80d128be0754247401b8016006c013878f0027011c0cf800305ba027c1ef848f000e517c00985d30a8e17c45e081f319a6333c28785f925fa1d0420886050f7244dc2bd8179225a20348ce87ab10c6079c1df876509f64d7408580e48037006c013c0030c920096007938d01c608da00dc00b008e006c00fc09f01a2004c08c401b8006192405d4019813e05c46644013800608a404f83df0131002e001800b000a004c00c80bd01a6000c22b861f008a08cc0028195040610f423680910651006600980030c6e00640ca81248033000c0058005027e0fdc0bb40138006002c0c24007813e0062001c01b0006001c0238005013e004c00e854300721b944d58463026a03da009c0130f1d006e0098007004e007c00d8024803f000c0038047013e007400f40278026001c02381d30442005401c8001000e011c00981d3002a009200dc7110525000e0098007000600e400a8687008e003c00e8711052603e410e4003851a006c0038047013e000c10a8211034e024c045800f0dba0a1c17a82f70671000e00d8013000e011c0198003007a052c0b1808b002600cc001814b000e001400780371355))) (q (ReplayFast.packedGroup 2 0x5e36586c50009000e00780030786005a005c123083a01640054001800208c200cc00108e9005e000845a802b00048ca401380024812008c0010eb5003600082bc80170004008800b022e039a005c00100220f9c023400980020b02003c0010021001600083fa80071d7c000c00d000e00240018005141e) (q (ReplayFast.packedGroup 1 0x516a000c00f0006005c34086790012003405b8001001a105c0084001800a0002001c003002f1b7400780168007000c007868b0cf20064002c29d0009) (ReplayFast.packedGroup 0 0x59000200540098007000a03441f48002800b002c24740038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40692 : (runProg 6 (evenMask 217) (s40692,get4 s40692 0) p40692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h87 h88 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R Z7464 u118 118),(R u1 Z3 1)⟩,⟨Z812,(R Z4733 u78 78),Z812,Z812⟩,⟨Z1573,Z5370,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6840 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z165,Z3814,(R (R Z7656 u88 88) u118 118),Z165⟩,⟨Z1025,Z4886,Z1025,Z1025⟩,⟨Z1771,Z5690,Z1771,Z1771⟩,⟨(R u120 Z2665 120),(R (R Z6997 u92 92) u118 118),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4120,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5026,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2020,(R Z5991 u92 92),Z2020,Z2020⟩,⟨Z2986,Z7219,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z547 107),Z4358,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1409 u92 92),(R Z5191 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2227 107),(R Z6460 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3318,(R (R Z7341 u16 16) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7529 u92 92),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4759 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,Z5445,Z1602,Z1602⟩,⟨(R u113 Z2509 113),Z6902,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z3875,Z7710,Z190⟩,⟨Z1077,(R Z4918 u78 78),Z1077,Z1077⟩,⟨Z1841,Z5724,Z1841,Z1841⟩,⟨(R u113 Z2719 113),(R Z7070 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4170 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,(R Z5072 u78 78),Z1293,Z1293⟩,⟨(R u102 Z2076 102),(R Z6108 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z3047,Z7245,Z3047,Z3047⟩⟩,⟨⟨(R Z591 u16 16),Z4504,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1426 26),Z5221,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2244 43),(R Z6616 u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3392,(R Z7386 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,Z7583,(R u65 Z65 65)⟩,⟨(R Z959 u23 23),Z4789,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1618 87),Z5470,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3992,(R (R Z7764 u92 92) u118 118),(R u65 Z237 65)⟩,⟨Z1106,Z4949,Z1106,Z1106⟩,⟨Z1880,Z5768,Z1880,Z1880⟩,⟨(R u120 Z2815 120),(R Z7173 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z404 u88 88),Z4232,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1317 26),(R Z5099 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2093,(R Z6264 u16 16),Z2093,Z2093⟩,⟨(R u45 Z3121 45),(R Z7288 u118 118),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z625 45),Z4552,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1491,Z5274,Z1491,Z1491⟩,⟨(R u107 Z2276 107),(R Z6764 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3456,(R Z7423 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R Z7635 u88 88),(R u65 Z118 65)⟩,⟨Z995,Z4844,Z995,Z995⟩,⟨(R (R Z1674 u92 92) u128 128),Z5507,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6967 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z4062,Z300,Z300⟩,⟨(R (R Z1144 u88 88) u118 118),Z4997,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R u102 Z1970 102),Z5810,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),Z7191,(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z500,Z4322,Z500,Z500⟩,⟨Z1361,(R Z5150 u78 78),Z1361,Z1361⟩,⟨Z2201,Z6340,Z2201,Z2201⟩,⟨Z3211,(R Z7311 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4652,Z724,Z724⟩,⟨(R u26 Z1520 26),Z5318,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2322 109),(R Z6796 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3503,(R Z7440 u118 118),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7484 u118 118),(R u65 Z19 65)⟩,⟨Z823,Z4739,Z823,Z823⟩,⟨Z1579,Z5377,Z1579,Z1579⟩,⟨Z2479,Z6848,Z2479,Z2479⟩⟩,⟨⟨Z173,Z3823,(R Z7680 u88 88),Z173⟩,⟨(R Z1038 u88 88),Z4895,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1781,Z5699,Z1781,Z1781⟩,⟨(R u120 Z2671 120),(R Z7005 u118 118),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z356,(R Z4130 u78 78),Z356,Z356⟩,⟨Z1213,Z5046,Z1213,Z1213⟩,⟨Z2032,Z6008,Z2032,Z2032⟩,⟨(R u43 Z3005 43),(R (R Z7228 u88 88) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4368,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1414 26),Z5198,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2232 107),Z6502,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,(R Z7347 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7534,(R u1 Z36 1)⟩,⟨Z883,(R Z4767 u78 78),Z883,Z883⟩,⟨(R u87 Z1606 87),Z5453,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2515 113),(R Z6907 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3883,(R Z7728 u118 118),Z194⟩,⟨Z1093,Z4925,Z1093,Z1093⟩,⟨Z1852,Z5737,Z1852,Z1852⟩,⟨(R Z2731 u118 118),Z7086,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z383,(R Z4186 u78 78),Z383,Z383⟩,⟨(R Z1304 u90 90),(R Z5078 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2080,Z6176,Z2080,Z2080⟩,⟨Z3067,(R Z7251 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z602,Z4516,Z602,Z602⟩,⟨Z1430,Z5252,Z1430,Z1430⟩,⟨(R u43 Z2248 43),Z6722,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3399,Z7402,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7592 u92 92),(R u65 Z69 65)⟩,⟨Z970,Z4798,Z970,Z970⟩,⟨Z1627,Z5476,Z1627,Z1627⟩,⟨(R u113 Z2552 113),Z6937,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z4010,(R Z7778 u118 118),Z255⟩,⟨Z1110,Z4956,Z1110,Z1110⟩,⟨Z1886,Z5774,Z1886,Z1886⟩,⟨(R u120 Z2819 120),(R Z7177 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4244,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1321 26),(R Z5132 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6302 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7296 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4566,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1495,Z5282,Z1495,Z1495⟩,⟨(R u45 Z2299 45),(R Z6773 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,(R Z7427 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7641 u88 88),Z141⟩,⟨Z999,Z4853,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5657,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6973 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4080,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1186 87),Z5005,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),Z5842,(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R u113 Z2928 113),Z7196,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4330,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1378,(R Z5156 u78 78),Z1378,Z1378⟩,⟨Z2205,(R Z6410 u92 92),Z2205,Z2205⟩,⟨(R Z3258 u128 128),(R Z7325 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4674,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1525 26),Z5324,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u109 Z2327 109),Z6807,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3519,(R Z7445 u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7503 u88 88),(R u65 Z23 65)⟩,⟨(R Z827 u78 78),Z4746,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1588,Z5389,Z1588,Z1588⟩,⟨(R Z2486 u128 128),Z6853,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z179,Z3858,(R Z7691 u92 92),Z179⟩,⟨(R Z1063 u23 23),(R Z4905 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1818 107),Z5710,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2678,(R Z7032 u118 118),Z2678,Z2678⟩⟩,⟨⟨Z363,(R Z4146 u78 78),Z363,Z363⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5057 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2046,Z6044,Z2046,Z2046⟩,⟨(R u107 Z3031 107),(R (R Z7234 u88 88) u118 118),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z565,Z4476,Z565,Z565⟩,⟨Z1418,Z5207,Z1418,Z1418⟩,⟨(R u107 Z2236 107),Z6526,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3357,(R (R Z7354 u16 16) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R (R Z7568 u88 88) u92 92),(R u1 Z41 1)⟩,⟨(R Z930 u90 90),Z4773,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1610,Z5458,Z1610,Z1610⟩,⟨(R u113 Z2521 113),Z6914,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3890,(R Z7739 u92 92),(R u1 Z213 1)⟩,⟨Z1098,Z4932,Z1098,Z1098⟩,⟨Z1859,Z5744,Z1859,Z1859⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R Z7118 u92 92),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z390,Z4206,Z390,Z390⟩,⟨(R u26 Z1309 26),(R Z5087 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u120 Z2085 120),(R Z6234 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3092,Z7258,Z3092,Z3092⟩⟩,⟨⟨(R Z612 u92 92),Z4532,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1466,Z5258,Z1466,Z1466⟩,⟨(R u43 Z2252 43),Z6739,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3434,(R Z7411 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7600,Z88⟩,⟨Z982,Z4804,Z982,Z982⟩,⟨(R u64 Z1634 64),Z5489,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2574 u118 118),Z6943,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z272 u38 38),Z4028,Z7810,(R Z272 u38 38)⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨Z1890,Z5782,Z1890,Z1890⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7182 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z455,Z4256,Z455,Z455⟩,⟨(R u26 Z1325 26),(R Z5138 u78 78),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2155,(R Z6310 u92 92),Z2155,Z2155⟩,⟨(R u109 Z3150 109),(R Z7301 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4578,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1500,Z5300,Z1500,Z1500⟩,⟨(R u45 Z2307 45),Z6782,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3488,(R Z7431 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z152,Z3793,(R (R Z7647 u88 88) u92 92),Z152⟩,⟨Z1003,Z4859,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5666,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2651 u56 56),(R Z6980 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u87 Z334 87),Z4096,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1190 87),Z5011,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),Z5854,(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨Z2942,(R Z7203 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z516 43),Z4336,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1385,(R Z5173 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2213 43),(R Z6434 u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3263,(R (R Z7332 u16 16) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z773,Z4690,Z773,Z773⟩,⟨Z1533,Z5357,Z1533,Z1533⟩,⟨(R u45 Z2336 45),(R Z6820 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3531,(R (R Z7449 u92 92) u118 118),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3612,(R Z7522 u92 92),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4753 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1597 u23 23),Z5411,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u49 Z2505 49),(R Z6870 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3863,(R Z7695 u92 92),Z186⟩,⟨(R u87 Z1070 87),(R Z4911 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1833,Z5716,Z1833,Z1833⟩,⟨(R u49 Z2693 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z372,(R Z4156 u78 78),Z372,Z372⟩,⟨(R Z1227 u56 56),(R Z5063 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2054,(R Z6064 u92 92),Z2054,Z2054⟩,⟨(R u107 Z3041 107),Z7239,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4492,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1422,Z5213,Z1422,Z1422⟩,⟨(R u107 Z2240 107),(R (R Z6556 u92 92) u118 118),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3375,(R (R Z7360 u16 16) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R Z7576 u88 88),(R u1 Z45 1)⟩,⟨(R Z934 u90 90),Z4781,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1614,Z5464,Z1614,Z1614⟩,⟨(R u49 Z2526 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3978 u78 78),(R Z7746 u92 92),(R u65 Z227 65)⟩,⟨Z1102,Z4940,Z1102,Z1102⟩,⟨Z1870,Z5755,Z1870,Z1870⟩,⟨(R (R Z2809 u23 23) u56 56),Z7138,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z400 u88 88),Z4214,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1313 26),(R Z5093 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u120 (R u102 Z2089 102) 120),(R Z6252 u16 16),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R Z3102 u92 92),(R Z7268 u118 118),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z616 u92 92),Z4544,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1487,Z5267,Z1487,Z1487⟩,⟨(R u107 Z2272 107),Z6751,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3451,Z7415,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,Z7625,(R u1 Z101 1)⟩,⟨Z991,Z4812,Z991,Z991⟩,⟨(R u64 Z1643 64),Z5496,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2588 49),Z6960,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4046,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1127,Z4992,Z1127,Z1127⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5802,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u120 Z2872 120),(R Z7186 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u26 Z475 26),Z4280,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1330 26),(R Z5143 u78 78),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2178,Z6324,Z2178,Z2178⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z7307 u16 16),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4600,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1510,Z5311,Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z6787,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3496,Z7436,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z160,Z3800,(R Z7652 u88 88),Z160⟩,⟨Z1007,Z4865,Z1007,Z1007⟩,⟨(R Z1756 u38 38),Z5675,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u120 Z2659 120),(R Z6988 u118 118),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z341,Z4104,Z341,Z341⟩,⟨(R u87 Z1194 87),Z5018,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2008,Z5972,Z2008,Z2008⟩,⟨(R u126 Z2973 126),(R Z7211 u118 118),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4348,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1403,(R Z5180 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2223 43),(R Z6452 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3283 64),(R (R Z7336 u16 16) u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z808,Z4706,Z808,Z808⟩,⟨(R u126 Z1554 126),Z5363,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6831,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3551,Z7454,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,Z7466,(R u1 Z4 1)⟩,⟨Z813,Z4734,Z813,Z813⟩,⟨Z1575,Z5372,Z1575,Z1575⟩,⟨Z2435,(R Z6842 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z166,Z3816,(R Z7657 u88 88),Z166⟩,⟨Z1031,Z4889,Z1031,Z1031⟩,⟨Z1772,Z5693,Z1772,Z1772⟩,⟨(R u120 Z2666 120),(R Z6999 u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z348,(R Z4122 u78 78),Z348,Z348⟩,⟨(R (R u87 Z1199 87) u88 88),Z5028,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2021,(R Z5992 u92 92),Z2021,Z2021⟩,⟨(R u126 Z2989 126),(R Z7223 u118 118),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4359,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1410 u92 92),Z5193,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2228 107),(R Z6462 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3320,(R (R Z7343 u16 16) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7531,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4762 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1603 87),Z5448,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2511 113),Z6904,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3880,(R Z7723 u118 118),Z191⟩,⟨(R u87 Z1082 87),(R Z4920 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1847,Z5732,Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z7071,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4172 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1296,(R Z5073 u78 78),Z1296,Z1296⟩,⟨(R u102 Z2077 102),(R Z6169 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z3052,Z7246,Z3052,Z3052⟩⟩,⟨⟨Z592,Z4510,Z592,Z592⟩,⟨(R u26 Z1427 26),Z5247,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2245 43),Z6716,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3393,(R Z7399 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7584 u118 118),(R u65 Z66 65)⟩,⟨(R u87 Z967 87),Z4793,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1621,Z5472,Z1621,Z1621⟩,⟨(R u49 Z2532 49),(R Z6934 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4004,(R Z7766 u92 92),(R u65 Z239 65)⟩,⟨Z1107,Z4951,Z1107,Z1107⟩,⟨Z1882,Z5769,Z1882,Z1882⟩,⟨(R u120 Z2816 120),(R Z7174 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z405 u88 88),Z4234,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1318 26),(R Z5101 u78 78),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u120 Z2094 120),(R (R Z6280 u16 16) u118 118),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7293 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u45 Z627 45),Z4556,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1492,Z5276,Z1492,Z1492⟩,⟨(R u107 Z2277 107),(R Z6766 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3458,(R (R Z7424 u88 88) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7638 u88 88),(R u65 Z126 65)⟩,⟨Z996,Z4846,Z996,Z996⟩,⟨(R (R Z1675 u88 88) u128 128),Z5653,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2613 113),Z6969,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z309,Z4064,Z309,Z309⟩,⟨(R (R Z1145 u88 88) u118 118),Z4999,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R u102 Z1973 102),Z5815,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7192 u92 92),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4324,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1365,(R Z5151 u78 78),Z1365,Z1365⟩,⟨(R Z2202 u110 110),Z6342,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u64 Z3220 64),(R Z7315 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4656,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1521,Z5320,Z1521,Z1521⟩,⟨(R u109 Z2323 109),Z6797,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3505,Z7441,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7486,(R u65 Z20 65)⟩,⟨(R Z824 u78 78),Z4740,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1582,Z5379,Z1582,Z1582⟩,⟨(R (R Z2482 u110 110) u128 128),Z6849,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z175,Z3825,(R (R Z7683 u88 88) u118 118),Z175⟩,⟨(R (R Z1040 u88 88) u92 92),Z4897,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1784,Z5701,Z1784,Z1784⟩,⟨(R u120 Z2672 120),(R Z7012 u118 118),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z357,(R Z4132 u78 78),Z357,Z357⟩,⟨Z1215,Z5048,Z1215,Z1215⟩,⟨Z2041,Z6034,Z2041,Z2041⟩,⟨(R u43 Z3009 43),(R Z7229 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4470,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1415 26),Z5202,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2233 107),Z6504,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3327,(R (R Z7349 u16 16) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7535 u118 118),(R u1 Z37 1)⟩,⟨(R u26 Z894 26),Z4768,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1607 87),Z5454,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2516 113),Z6908,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,Z7730,(R u1 Z195 1)⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z7087,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z384,(R Z4188 u78 78),Z384,Z384⟩,⟨(R Z1305 u90 90),(R Z5082 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u120 Z2081 120),Z6182,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u64 Z3070 64),(R (R Z7253 u92 92) u118 118),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z604,Z4520,Z604,Z604⟩,⟨Z1431,Z5253,Z1431,Z1431⟩,⟨(R u43 Z2249 43),Z6725,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3401,Z7405,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R (R Z7593 u92 92) u118 118),(R u65 Z70 65)⟩,⟨Z971,Z4801,Z971,Z971⟩,⟨(R u64 Z1629 64),Z5478,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2556 113),Z6938,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z4012,Z7779,Z261⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨Z1887,Z5776,Z1887,Z1887⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z7178 u16 16) u92 92),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4250,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1322 26),(R Z5133 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6304 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7297 u16 16) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4568,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1497,Z5284,Z1497,Z1497⟩,⟨(R u45 Z2300 45),(R Z6774 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3464,(R Z7428 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R (R Z7643 u88 88) u92 92),Z146⟩,⟨Z1000,Z4854,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5658,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,(R Z6974 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z331,Z4082,Z331,Z331⟩,⟨(R u87 Z1187 87),Z5006,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R u102 Z1991 102) u110 110),Z5844,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u113 Z2930 113),(R Z7198 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4331,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1381,(R Z5159 u78 78),Z1381,Z1381⟩,⟨(R Z2206 u110 110),Z6414,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3260 u128 128),(R Z7327 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z750,Z4676,Z750,Z750⟩,⟨Z1527,Z5326,Z1527,Z1527⟩,⟨(R (R u109 Z2328 109) u110 110),Z6809,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3521,(R Z7446 u92 92),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7506 u88 88),(R u65 Z24 65)⟩,⟨Z828,Z4748,Z828,Z828⟩,⟨Z1591,Z5403,Z1591,Z1591⟩,⟨(R u49 Z2490 49),Z6857,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z181,Z3859,(R Z7692 u92 92),Z181⟩,⟨(R Z1064 u23 23),(R Z4906 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1819 107),Z5711,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,Z7040,Z2681,Z2681⟩⟩,⟨⟨Z365,(R Z4148 u78 78),Z365,Z365⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5058 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨(R u107 Z3033 107),(R Z7235 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z573,Z4480,Z573,Z573⟩,⟨Z1419,Z5210,Z1419,Z1419⟩,⟨(R u107 Z2237 107),(R Z6538 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3359,(R (R Z7356 u16 16) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R Z7569 u88 88),(R u1 Z42 1)⟩,⟨(R Z931 u90 90),Z4774,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1611,Z5459,Z1611,Z1611⟩,⟨Z2522,Z6915,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3892,(R Z7741 u92 92),(R u65 Z221 65)⟩,⟨Z1099,Z4934,Z1099,Z1099⟩,⟨Z1862,Z5746,Z1862,Z1862⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R Z7128 u92 92),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z392,Z4208,Z392,Z392⟩,⟨(R u26 Z1310 26),(R Z5090 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u102 Z2086 102),(R Z6236 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z3099 u128 128),(R Z7261 u118 118),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z613,Z4534,Z613,Z613⟩,⟨Z1471,Z5262,Z1471,Z1471⟩,⟨(R u107 Z2269 107),Z6742,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3436,Z7412,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z7601 u118 118),(R u1 Z89 1)⟩,⟨Z986,Z4807,Z986,Z986⟩,⟨Z1636,Z5491,Z1636,Z1636⟩,⟨Z2575,Z6944,Z2575,Z2575⟩⟩,⟨⟨(R Z273 u38 38),Z4030,(R Z7813 u118 118),(R Z273 u38 38)⟩,⟨Z1115,Z4963,Z1115,Z1115⟩,⟨(R u45 Z1904 45),Z5787,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u87 Z2828 87),(R Z7183 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z459,Z4268,Z459,Z459⟩,⟨(R u26 Z1326 26),(R Z5139 u78 78),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2175,(R Z6312 u92 92),Z2175,Z2175⟩,⟨(R u109 Z3151 109),(R Z7302 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4580,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1501,Z5302,Z1501,Z1501⟩,⟨(R u45 Z2308 45),(R Z6783 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3489,(R Z7432 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z156,Z3794,(R (R (R Z7648 u88 88) u92 92) u118 118),Z156⟩,⟨Z1004,Z4861,Z1004,Z1004⟩,⟨Z1731,Z5667,Z1731,Z1731⟩,⟨Z2652,(R Z6982 u92 92),Z2652,Z2652⟩⟩,⟨⟨Z335,Z4098,Z335,Z335⟩,⟨(R u87 Z1191 87),Z5012,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2000,Z5856,Z2000,Z2000⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z519 43),Z4342,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1397,(R Z5175 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2214 43),(R Z6436 u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3270 64),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z774,Z4692,Z774,Z774⟩,⟨(R u26 Z1536 26),Z5358,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6823 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3545,(R Z7450 u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7525 u92 92),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z5416,Z1599,Z1599⟩,⟨(R u113 Z2506 113),Z6872,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z3864,Z7698,Z187⟩,⟨(R u87 Z1071 87),(R Z4914 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1837,Z5719,Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R Z7059 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4164 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1254,(R Z5067 u78 78),Z1254,Z1254⟩,⟨Z2056,Z6070,Z2056,Z2056⟩,⟨(R u107 Z3042 107),Z7240,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4494,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1423,Z5216,Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R Z6562 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,(R Z7362 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3660,(R Z7578 u92 92),(R u65 Z62 65)⟩,⟨Z936,Z4783,Z936,Z936⟩,⟨(R u87 Z1615 87),Z5466,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2527 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3980 u78 78),(R Z7760 u92 92),(R u65 Z231 65)⟩,⟨Z1103,Z4941,Z1103,Z1103⟩,⟨Z1873,Z5756,Z1873,Z1873⟩,⟨(R (R Z2810 u23 23) u56 56),Z7140,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z401,Z4216,Z401,Z401⟩,⟨(R u26 Z1314 26),(R Z5095 u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u102 Z2090 102),(R (R Z6254 u16 16) u92 92),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7270,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),Z4549,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1488,Z5268,Z1488,Z1488⟩,⟨(R u107 Z2273 107),(R Z6754 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3452,(R Z7419 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R Z7628 u118 118),(R u65 Z115 65)⟩,⟨Z992,Z4838,Z992,Z992⟩,⟨(R Z1646 u16 16),Z5498,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2602 113),(R Z6961 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4048,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1129,Z4993,Z1129,Z1129⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5804,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),Z7188,(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u26 Z476 26),Z4294,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1332 26),(R Z5145 u78 78),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨Z2179,(R Z6334 u118 118),Z2179,Z2179⟩,⟨(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R Z7308 u16 16) u88 88),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4604,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1516,Z5315,Z1516,Z1516⟩,⟨(R u109 Z2319 109),Z6788,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3810,(R Z7653 u88 88),Z161⟩,⟨Z1008,Z4867,Z1008,Z1008⟩,⟨(R u102 Z1768 102),Z5677,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u120 Z2660 120),Z6990,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u87 Z342 87),Z4110,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5020,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2012,Z5978,Z2012,Z2012⟩,⟨(R u126 Z2978 126),(R Z7215 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4350,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1404,(R Z5182 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R (R Z6454 u88 88) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R (R Z7337 u16 16) u88 88),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z809,Z4708,Z809,Z809⟩,⟨(R u126 Z1560 126),Z5364,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6833,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3563,(R Z7457 u118 118),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7477,(R u1 Z8 1)⟩,⟨Z820,Z4735,Z820,Z820⟩,⟨Z1576,Z5373,Z1576,Z1576⟩,⟨(R u64 Z2452 64),(R Z6845 u92 92),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z167,Z3817,(R (R Z7663 u88 88) u118 118),Z167⟩,⟨(R (R Z1036 u88 88) u92 92),Z4891,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u102 Z1774 102),Z5695,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u120 Z2667 120),Z7003,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z353,(R Z4124 u78 78),Z353,Z353⟩,⟨(R u87 Z1200 87),Z5042,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2022,Z5994,Z2022,Z2022⟩,⟨(R Z2996 u90 90),Z7225,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4360,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1411 u92 92),Z5196,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2229 107),(R Z6494 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3321,(R Z7344 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7532,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z5449,Z1604,Z1604⟩,⟨(R u113 Z2512 113),(R Z6905 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3881,Z7725,Z192⟩,⟨(R u87 Z1083 87),Z4921,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1849,Z5733,Z1849,Z1849⟩,⟨(R u113 Z2725 113),(R Z7072 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z380,(R Z4178 u78 78),Z380,Z380⟩,⟨(R Z1301 u90 90),(R Z5076 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u120 (R u102 Z2078 102) 120),(R Z6170 u16 16),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨(R u64 Z3063 64),(R Z7248 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z593,Z4512,Z593,Z593⟩,⟨(R u26 Z1428 26),Z5248,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2246 43),(R Z6719 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3394,Z7400,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,Z7586,(R u65 Z67 65)⟩,⟨(R u87 Z968 87),Z4794,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1625,Z5474,Z1625,Z1625⟩,⟨(R u113 Z2550 113),Z6935,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z4006,(R Z7772 u118 118),Z244⟩,⟨Z1108,Z4954,Z1108,Z1108⟩,⟨Z1884,Z5771,Z1884,Z1884⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7175 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z429,Z4236,Z429,Z429⟩,⟨(R u26 Z1319 26),(R Z5127 u78 78),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u120 Z2095 120),Z6298,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7294 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4562,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1493,Z5279,Z1493,Z1493⟩,⟨(R u107 Z2278 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3460,(R Z7425 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R (R Z7639 u88 88) u118 118),(R u65 Z127 65)⟩,⟨Z997,Z4848,Z997,Z997⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5654,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2614 113),(R Z6971 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4076,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1147 u88 88) u118 118),Z5001,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R u102 Z1976 102),Z5838,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),Z7193,(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4326,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1367,(R Z5152 u78 78),Z1367,Z1367⟩,⟨(R Z2203 u110 110),(R Z6402 u88 88),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3237,(R (R Z7320 u16 16) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z747 u16 16),Z4664,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1522,Z5321,Z1522,Z1522⟩,⟨(R u109 Z2325 109),Z6800,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3506,Z7442,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7492,(R u65 Z21 65)⟩,⟨(R Z825 u78 78),Z4741,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1584,Z5381,Z1584,Z1584⟩,⟨(R (R Z2484 u110 110) u128 128),Z6850,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z176,Z3830,(R Z7688 u92 92),Z176⟩,⟨(R (R Z1041 u88 88) u92 92),Z4902,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u43 Z1789 43),Z5706,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2673 120),Z7014,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z359,(R Z4142 u78 78),Z359,Z359⟩,⟨Z1218,Z5050,Z1218,Z1218⟩,⟨Z2043,Z6036,Z2043,Z2043⟩,⟨(R u43 Z3018 43),(R Z7230 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4472,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1416 26),Z5203,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2234 107),(R Z6518 u118 118),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3328,(R Z7351 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7536,(R u1 Z38 1)⟩,⟨Z906,Z4769,Z906,Z906⟩,⟨Z1608,Z5455,Z1608,Z1608⟩,⟨(R u113 Z2517 113),Z6909,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7733 u92 92),(R u1 Z200 1)⟩,⟨Z1096,Z4927,Z1096,Z1096⟩,⟨Z1856,Z5740,Z1856,Z1856⟩,⟨(R (R Z2756 u56 56) u62 62),Z7098,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z386,Z4194,Z386,Z386⟩,⟨Z1306,(R Z5083 u78 78),Z1306,Z1306⟩,⟨(R u120 Z2083 120),(R Z6188 u88 88),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3076,(R Z7254 u92 92),Z3076,Z3076⟩⟩,⟨⟨Z606,Z4528,Z606,Z606⟩,⟨Z1432,Z5255,Z1432,Z1432⟩,⟨(R u43 Z2250 43),(R Z6727 u118 118),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3432,Z7406,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R Z7594 u92 92),(R u65 Z71 65)⟩,⟨(R u87 Z979 87),Z4802,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1630,Z5480,Z1630,Z1630⟩,⟨(R u113 Z2557 113),Z6940,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4016,(R Z7787 u118 118),(R Z270 u38 38)⟩,⟨Z1112,Z4959,Z1112,Z1112⟩,⟨Z1888,Z5778,Z1888,Z1888⟩,⟨(R u120 Z2821 120),(R Z7179 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1323 26),(R Z5135 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6306,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7298 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4570,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1498,Z5295,Z1498,Z1498⟩,⟨(R u45 Z2301 45),Z6779,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3465,(R Z7429 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z149,Z3764,(R (R Z7644 u88 88) u92 92),Z149⟩,⟨Z1001,Z4856,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5660,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R Z6976 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u87 Z332 87),Z4084,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1188 87),Z5007,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),Z5846,(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨(R u113 Z2934 113),Z7199,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4332,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1382,(R Z5162 u78 78),Z1382,Z1382⟩,⟨(R u43 Z2211 43),Z6422,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3261 u128 128),(R (R Z7328 u16 16) u118 118),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z758,Z4682,Z758,Z758⟩,⟨(R u26 Z1530 26),Z5352,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2330 45),Z6812,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3524,(R Z7447 u92 92),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7507 u88 88),(R u65 Z25 65)⟩,⟨(R Z829 u78 78),Z4750,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1594 u23 23),Z5407,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u49 Z2491 49),Z6863,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z184,Z3860,(R (R Z7693 u92 92) u118 118),Z184⟩,⟨(R Z1065 u23 23),(R Z4909 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1827 107),Z5712,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R Z7049 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,(R Z4150 u78 78),Z366,Z366⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5061 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨(R u107 Z3035 107),(R Z7236 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z579,Z4488,Z579,Z579⟩,⟨Z1420,Z5211,Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R Z6540 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3372,(R (R Z7357 u16 16) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,(R Z7570 u88 88),(R u1 Z43 1)⟩,⟨Z932,Z4778,Z932,Z932⟩,⟨(R u87 Z1612 87),Z5461,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2523 49),(R Z6917 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3935,(R Z7743 u92 92),(R u65 Z225 65)⟩,⟨Z1100,Z4936,Z1100,Z1100⟩,⟨Z1863,Z5751,Z1863,Z1863⟩,⟨Z2787,(R Z7129 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z394,Z4210,Z394,Z394⟩,⟨(R u26 Z1311 26),(R Z5091 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u120 (R u102 Z2087 102) 120),(R Z6242 u16 16),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7263,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),Z4536,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1477,Z5263,Z1477,Z1477⟩,⟨(R u107 Z2270 107),(R Z6748 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3437,(R Z7413 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R Z7608 u118 118),(R u1 Z91 1)⟩,⟨Z989,Z4808,Z989,Z989⟩,⟨(R u64 Z1638 64),Z5493,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2576 49),Z6950,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4032,(R Z7844 u118 118),(R u102 Z277 102)⟩,⟨Z1116,Z4965,Z1116,Z1116⟩,⟨(R Z1913 u38 38),Z5796,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u87 Z2831 87),(R (R Z7184 u16 16) u118 118),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u26 Z471 26),Z4272,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1327 26),(R Z5141 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2176,Z6318,Z2176,Z2176⟩,⟨(R u126 Z3191 126),(R (R Z7303 u16 16) u118 118),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R Z692 u16 16),Z4586,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1503,Z5304,Z1503,Z1503⟩,⟨(R u45 Z2310 45),Z6784,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3491,(R Z7434 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3795,(R (R Z7649 u88 88) u92 92),Z158⟩,⟨Z1005,Z4862,Z1005,Z1005⟩,⟨(R Z1754 u38 38),Z5669,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2653 u56 56),Z6984,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u87 Z336 87),Z4100,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1192 87),Z5015,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2003,Z5861,Z2003,Z2003⟩,⟨(R u26 Z2956 26),(R Z7205 u92 92),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u43 Z522 43),Z4344,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1400,(R Z5177 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2216 43),Z6442,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3271 64),(R (R Z7334 u16 16) u88 88),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z775,Z4698,Z775,Z775⟩,⟨Z1547,Z5360,Z1547,Z1547⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6824 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3546,(R Z7451 u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7526 u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1600 87),Z5443,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2507 113),Z6892,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3866,Z7703,Z188⟩,⟨(R u87 Z1072 87),(R Z4915 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1838,Z5720,Z1838,Z1838⟩,⟨(R u49 Z2700 49),(R Z7060 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4166 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1255 26),(R Z5068 u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2058,Z6072,Z2058,Z2058⟩,⟨(R u107 Z3044 107),Z7242,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z589,Z4496,Z589,Z589⟩,⟨(R u26 Z1424 26),Z5217,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2242,(R Z6585 u118 118),Z2242,Z2242⟩,⟨Z3382,(R (R Z7366 u16 16) u118 118),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,Z7580,(R u65 Z63 65)⟩,⟨(R Z957 u23 23),Z4784,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1616 87),Z5467,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2528 49),(R Z6924 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3984,(R Z7761 u92 92),(R u65 Z232 65)⟩,⟨Z1104,Z4942,Z1104,Z1104⟩,⟨Z1875,Z5758,Z1875,Z1875⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7141 u118 118),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4220,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1315 26),(R Z5096 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u120 (R u102 Z2091 102) 120),(R (R Z6256 u16 16) u92 92),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7278,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨Z1489,Z5271,Z1489,Z1489⟩,⟨(R u107 Z2274 107),Z6755,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3454,Z7420,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R (R Z7633 u88 88) u92 92),(R u65 Z116 65)⟩,⟨Z993,Z4839,Z993,Z993⟩,⟨Z1654,Z5500,Z1654,Z1654⟩,⟨(R u113 Z2603 113),Z6962,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4052 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1138,Z4995,Z1138,Z1138⟩,⟨(R u109 Z1930 109),Z5806,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),Z7189,(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u26 Z478 26),Z4296,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1333 26),(R Z5147 u78 78),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2180,(R Z6336 u118 118),Z2180,Z2180⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),(R Z7309 u16 16),(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩,⟨⟨Z696,Z4612,Z696,Z696⟩,⟨Z1518,Z5316,Z1518,Z1518⟩,⟨(R u109 Z2320 109),(R Z6789 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,Z7438,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z162,Z3811,(R Z7654 u88 88),Z162⟩,⟨Z1018,Z4870,Z1018,Z1018⟩,⟨(R u102 Z1769 102),Z5679,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u120 Z2661 120),(R Z6992 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4112,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5023,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2017,(R Z5984 u88 88),Z2017,Z2017⟩,⟨(R u126 Z2983 126),Z7216,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4352,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1407 u92 92),(R Z5184 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2225 43),(R (R Z6456 u88 88) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),(R (R Z7338 u16 16) u88 88),(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩,⟨⟨Z810,Z4726,Z810,Z810⟩,⟨(R (R Z1566 u78 78) u90 90),Z5367,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6837,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3564,Z7458,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7483 u118 118),(R u1 Z18 1)⟩,⟨Z822,Z4736,Z822,Z822⟩,⟨Z1578,Z5376,Z1578,Z1578⟩,⟨(R Z2457 u16 16),(R Z6846 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z172,Z3821,(R Z7665 u88 88),Z172⟩,⟨(R (R Z1037 u88 88) u92 92),Z4893,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u102 Z1775 102),Z5697,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2669,Z7004,Z2669,Z2669⟩⟩,⟨⟨Z354,(R Z4128 u78 78),Z354,Z354⟩,⟨Z1212,Z5044,Z1212,Z1212⟩,⟨Z2028,Z6006,Z2028,Z2028⟩,⟨Z2999,(R Z7227 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),Z4366,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,Z5197,Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R Z6496 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,(R Z7345 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7533,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4765 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1605,Z5451,Z1605,Z1605⟩,⟨(R u113 Z2513 113),Z6906,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3882,(R Z7727 u118 118),Z193⟩,⟨(R u87 Z1084 87),Z4922,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1850,Z5735,Z1850,Z1850⟩,⟨(R u113 Z2726 113),Z7073,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z381,(R Z4180 u78 78),Z381,Z381⟩,⟨(R Z1302 u90 90),(R Z5077 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u102 Z2079 102),(R Z6171 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u64 Z3065 64),(R Z7249 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z596,Z4514,Z596,Z596⟩,⟨(R u26 Z1429 26),Z5249,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2247 43),(R Z6721 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3395,(R Z7401 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R Z7589 u92 92),(R u65 Z68 65)⟩,⟨(R u87 Z969 87),Z4796,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1626,Z5475,Z1626,Z1626⟩,⟨(R u113 Z2551 113),(R Z6936 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z4008,Z7773,Z247⟩,⟨Z1109,Z4955,Z1109,Z1109⟩,⟨Z1885,Z5773,Z1885,Z1885⟩,⟨(R u120 Z2818 120),(R (R Z7176 u16 16) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4242,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1320 26),(R Z5128 u78 78),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6300,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7295 u16 16) u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4564,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1494,Z5280,Z1494,Z1494⟩,⟨(R u45 Z2297 45),(R (R Z6769 u16 16) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3462,(R Z7426 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R Z7640 u88 88),(R u65 Z130 65)⟩,⟨Z998,Z4849,Z998,Z998⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5656,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2616 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z4078,Z328,Z328⟩,⟨(R u87 Z1185 87),Z5002,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z1982 102),Z5840,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2921 113),Z7194,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4329,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1371,(R Z5154 u78 78),Z1371,Z1371⟩,⟨(R Z2204 u110 110),Z6406,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3255,(R (R Z7322 u16 16) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R Z748 u16 16),Z4672,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1524 26),Z5322,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2326 109),Z6801,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3517,(R Z7444 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7502 u88 88) u92 92),(R u65 Z22 65)⟩,⟨(R Z826 u78 78),Z4745,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1585,Z5384,Z1585,Z1585⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z6852 u118 118),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z178,Z3854,(R Z7689 u92 92),Z178⟩,⟨Z1042,(R Z4904 u78 78),Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z5708,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2674,(R Z7023 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z360,(R Z4144 u78 78),Z360,Z360⟩,⟨(R Z1222 u23 23),Z5055,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2044,Z6042,Z2044,Z2044⟩,⟨(R u107 Z3028 107),(R Z7232 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z559,Z4474,Z559,Z559⟩,⟨(R u26 Z1417 26),Z5205,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2235 107),(R Z6520 u118 118),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3339,(R (R Z7353 u16 16) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7567 u88 88),(R u1 Z39 1)⟩,⟨Z922,Z4772,Z922,Z922⟩,⟨(R u87 Z1609 87),Z5457,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2518 113),(R Z6913 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3888,(R Z7738 u92 92),(R u1 Z206 1)⟩,⟨Z1097,Z4931,Z1097,Z1097⟩,⟨Z1858,Z5742,Z1858,Z1858⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7109 u88 88),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z388,Z4196,Z388,Z388⟩,⟨(R u26 Z1308 26),(R Z5085 u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2084,Z6200,Z2084,Z2084⟩,⟨Z3080,(R Z7255 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z609,Z4530,Z609,Z609⟩,⟨Z1433,Z5257,Z1433,Z1433⟩,⟨(R u43 Z2251 43),(R Z6732 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3433,(R Z7407 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3715,(R Z7595 u92 92),Z87⟩,⟨(R u87 Z980 87),Z4803,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1632 64),Z5488,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2558 113),(R Z6942 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4026,(R Z7791 u118 118),(R Z271 u38 38)⟩,⟨Z1113,Z4960,Z1113,Z1113⟩,⟨Z1889,Z5780,Z1889,Z1889⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7180 u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4254,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1324 26),(R Z5137 u78 78),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6308,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3147 109),(R Z7299 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4572,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1499,Z5298,Z1499,Z1499⟩,⟨(R u45 Z2306 45),(R Z6781 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3467,(R (R Z7430 u88 88) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z150,Z3765,(R (R Z7646 u88 88) u92 92),Z150⟩,⟨Z1002,Z4858,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5662,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2650 u56 56),(R (R Z6978 u88 88) u118 118),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,⟨(R u87 Z1189 87),Z5009,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),Z5851,(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨(R u113 Z2937 113),Z7200,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨Z1383,(R Z5164 u78 78),Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z6430,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3262 u128 128),(R Z7330 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z772,Z4684,Z772,Z772⟩,⟨(R u26 Z1531 26),Z5353,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 Z2333 45),(R (R Z6819 u88 88) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3525,(R Z7448 u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R Z7512 u92 92),(R u65 Z26 65)⟩,⟨Z830,(R Z4751 u78 78),Z830,Z830⟩,⟨(R Z1596 u23 23),Z5409,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u49 Z2495 49),Z6869,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z185,Z3861,(R Z7694 u92 92),Z185⟩,⟨Z1067,(R Z4910 u78 78),Z1067,Z1067⟩,⟨(R u107 Z1828 107),Z5714,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),(R Z7055 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z369,(R Z4152 u78 78),Z369,Z369⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5062 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2049,(R Z6062 u92 92),Z2049,Z2049⟩,⟨(R u107 Z3037 107),(R Z7238 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4490,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,Z5212,Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R (R Z6554 u92 92) u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3373,(R (R (R Z7358 u16 16) u92 92) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R (R Z7574 u88 88) u118 118),(R u1 Z44 1)⟩,⟨(R Z933 u90 90),Z4779,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1613 87),Z5463,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2525 49),(R Z6919 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3976,(R (R Z7744 u92 92) u118 118),(R u65 Z226 65)⟩,⟨Z1101,Z4937,Z1101,Z1101⟩,⟨Z1869,Z5754,Z1869,Z1869⟩,⟨Z2801,(R Z7131 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z397,Z4212,Z397,Z397⟩,⟨(R u26 Z1312 26),(R Z5092 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u102 Z2088 102),(R (R Z6248 u16 16) u88 88),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7266,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4542,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1481,Z5265,Z1481,Z1481⟩,⟨(R u107 Z2271 107),Z6749,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3439,Z7414,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,Z7610,(R u1 Z100 1)⟩,⟨Z990,Z4810,Z990,Z990⟩,⟨(R u64 Z1640 64),Z5494,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2579 49),(R Z6959 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4040,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1126,Z4991,Z1126,Z1126⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5801,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u87 Z2833 87),(R Z7185 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z472,Z4276,Z472,Z472⟩,⟨(R u26 Z1328 26),(R Z5142 u78 78),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2177,Z6320,Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R Z7305 u16 16),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4588,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1509,Z5306,Z1509,Z1509⟩,⟨(R u45 Z2311 45),Z6785,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3495,Z7435,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3799,(R (R Z7650 u88 88) u92 92),Z159⟩,⟨Z1006,Z4863,Z1006,Z1006⟩,⟨Z1755,Z5671,Z1755,Z1755⟩,⟨(R Z2654 u56 56),Z6987,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u87 Z340 87),Z4102,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),Z5016,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2006,Z5867,Z2006,Z2006⟩,⟨(R u26 Z2962 26),Z7207,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u43 Z525 43),Z4346,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1401,(R Z5178 u78 78),Z1401,Z1401⟩,⟨(R u43 Z2218 43),(R Z6450 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3274 64),(R (R Z7335 u16 16) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨(R u126 Z1549 126),Z5362,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6829 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3547,Z7453,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R (R Z7527 u92 92) u118 118),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,Z5444,Z1601,Z1601⟩,⟨(R u113 Z2508 113),(R Z6901 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3868,(R Z7708 u118 118),Z189⟩,⟨Z1076,(R Z4916 u78 78),Z1076,Z1076⟩,⟨Z1840,Z5722,Z1840,Z1840⟩,⟨(R u113 Z2718 113),(R Z7062 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4168 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,(R Z5070 u78 78),Z1292,Z1292⟩,⟨Z2067,(R Z6088 u118 118),Z2067,Z2067⟩,⟨(R u107 Z3045 107),(R Z7244 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4502,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1425 26),Z5219,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2243 43),(R Z6587 u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3388,(R Z7375 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,Z7581,(R u65 Z64 65)⟩,⟨(R Z958 u23 23),Z4788,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1617,Z5468,Z1617,Z1617⟩,⟨(R u49 Z2529 49),(R (R Z6928 u16 16) u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3990,(R (R Z7763 u92 92) u118 118),(R u65 Z233 65)⟩,⟨Z1105,Z4947,Z1105,Z1105⟩,⟨Z1879,Z5760,Z1879,Z1879⟩,⟨(R (R Z2812 u23 23) u56 56),Z7142,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z403 u88 88),Z4228,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1316 26),(R Z5097 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u120 Z2092 120),(R Z6261 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3105,(R Z7279 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z622 45),Z4551,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1490,Z5272,Z1490,Z1490⟩,⟨(R u107 Z2275 107),Z6758,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3455,Z7421,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R Z7634 u88 88),(R u65 Z117 65)⟩,⟨Z994,Z4843,Z994,Z994⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5502,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2604 113),Z6963,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4056,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1143 u88 88) u118 118),Z4996,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨(R u109 Z1931 109),Z5808,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R (R Z2889 u88 88) u118 118) 120),(R Z7190 u88 88),(R u120 (R (R Z2889 u88 88) u118 118) 120),(R u120 (R (R Z2889 u88 88) u118 118) 120)⟩⟩,⟨⟨Z489,Z4312,Z489,Z489⟩,⟨Z1360,(R Z5148 u78 78),Z1360,Z1360⟩,⟨Z2197,Z6338,Z2197,Z2197⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z7310 u16 16) u92 92),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z697 u16 16),Z4620,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1519,Z5317,Z1519,Z1519⟩,⟨(R u109 Z2321 109),(R Z6794 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,Z7439,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z163,Z3813,(R Z7655 u88 88),Z163⟩,⟨Z1019,Z4873,Z1019,Z1019⟩,⟨(R u102 Z1770 102),Z5688,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2663,(R Z6993 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u87 Z345 87),Z4118,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5024,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2018,(R Z5989 u92 92),Z2018,Z2018⟩,⟨(R u126 Z2984 126),(R Z7217 u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4357,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1408 u92 92),(R Z5186 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2226 107),(R Z6458 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R (R Z7339 u16 16) u88 88) u118 118),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z811,Z4728,Z811,Z811⟩,⟨Z1572,Z5368,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6839 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3566,Z7459,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40692 ok40692)
